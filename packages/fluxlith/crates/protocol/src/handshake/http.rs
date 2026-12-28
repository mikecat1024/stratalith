use alloc::{borrow::Cow, vec::Vec};
use core::str;

use super::OpeningHandshakeError;

struct Field<'a> {
    name: &'a [u8],
    value: Cow<'a, [u8]>,
}

pub(super) struct Head<'a> {
    start_line: &'a [u8],
    fields: Vec<Field<'a>>,
}

impl<'a> Head<'a> {
    // RFC 6455 §§4.1–4.3. Cap the search at the header limit, even when
    // the caller has already received frames following the opening handshake.
    pub(super) fn read(
        input: &mut &'a [u8],
        limit: usize,
    ) -> Result<Option<Self>, OpeningHandshakeError> {
        let prefix = &input[..input.len().min(limit)];
        let Some(end) = head_length(prefix)? else {
            return if prefix.len() == limit {
                Err(OpeningHandshakeError::HeaderTooLarge)
            } else {
                Ok(None)
            };
        };
        let mut lines = prefix[..end - 2]
            .split_inclusive(|&c| c == b'\n')
            .map(|line| &line[..line.len() - 2]);
        let start_line = lines.next().ok_or(OpeningHandshakeError::InvalidHttp)?;
        let mut fields: Vec<Field<'a>> = Vec::new();
        for line in lines {
            // Unfold HTTP linear whitespace before interpreting field values (§4.3).
            if line.starts_with(b" ") || line.starts_with(b"\t") {
                let previous = fields
                    .last_mut()
                    .ok_or(OpeningHandshakeError::InvalidHttp)?
                    .value
                    .to_mut();
                previous.push(b' ');
                previous.extend_from_slice(line.trim_ascii());
                continue;
            }
            let colon = line
                .iter()
                .position(|&c| c == b':')
                .ok_or(OpeningHandshakeError::InvalidHttp)?;
            let name = &line[..colon];
            if !is_token(name) {
                return Err(OpeningHandshakeError::InvalidHttp);
            }
            fields.push(Field {
                name,
                value: Cow::Borrowed(line[colon + 1..].trim_ascii()),
            });
        }
        *input = &input[end..];
        Ok(Some(Self { start_line, fields }))
    }

    pub(super) fn values(&self, name: &'static str) -> impl Iterator<Item = &[u8]> {
        self.fields
            .iter()
            .filter(move |f| f.name.eq_ignore_ascii_case(name.as_bytes()))
            .map(|f| f.value.trim_ascii())
    }

    // RFC 6455 §11.3: Key, Accept, response Protocol, and request Version
    // are singletons. List-valued request fields can span several lines.
    pub(super) fn single(
        &self,
        name: &'static str,
    ) -> Result<Option<&[u8]>, OpeningHandshakeError> {
        let mut values = self.values(name);
        let first = values.next();
        match values.next() {
            Some(_) => Err(OpeningHandshakeError::InvalidField(name)),
            None => Ok(first),
        }
    }

    pub(super) fn required(&self, name: &'static str) -> Result<&[u8], OpeningHandshakeError> {
        self.single(name)?
            .ok_or(OpeningHandshakeError::InvalidField(name))
    }

    // The 1#element lists in RFC 6455 §4.3 use RFC 2616 §2.1: empty list
    // members do not count, and a present field needs at least one element.
    pub(super) fn list(
        &self,
        name: &'static str,
    ) -> Result<impl Iterator<Item = &[u8]>, OpeningHandshakeError> {
        let mut elements = self
            .values(name)
            .flat_map(|v| v.split(|&c| c == b','))
            .map(<[u8]>::trim_ascii)
            .filter(|v| !v.is_empty())
            .peekable();
        if elements.peek().is_none() && self.values(name).next().is_some() {
            return Err(OpeningHandshakeError::InvalidField(name));
        }
        Ok(elements)
    }

    // RFC 6455 §4.2.1. Accept a bodyless GET. HTTP content must never be
    // delivered to the frame reader as bytes following the upgrade (RFC 9110 §7.8).
    pub(super) fn request_target(&self) -> Result<&str, OpeningHandshakeError> {
        let mut line = self.start_line.split(|&b| b == b' ');
        if line.next() != Some(b"GET") {
            return Err(OpeningHandshakeError::InvalidHttp);
        }
        let target = line
            .next()
            .and_then(|v| str::from_utf8(v).ok())
            .ok_or(OpeningHandshakeError::InvalidResourceName)?;
        if !line.next().is_some_and(http_1_1_or_higher) || line.next().is_some() {
            return Err(OpeningHandshakeError::InvalidHttp);
        }
        if self.values("Transfer-Encoding").next().is_some() {
            return Err(OpeningHandshakeError::InvalidField("Transfer-Encoding"));
        }
        if self
            .single("Content-Length")?
            .is_some_and(|v| v.is_empty() || v.iter().any(|&b| b != b'0'))
        {
            return Err(OpeningHandshakeError::InvalidField("Content-Length"));
        }
        Ok(target)
    }

    pub(super) fn response_status(&self) -> Result<u16, OpeningHandshakeError> {
        let mut line = self.start_line.splitn(3, |&b| b == b' ');
        if !line.next().is_some_and(http_1_1_or_higher) {
            return Err(OpeningHandshakeError::InvalidHttp);
        }
        let code = line
            .next()
            .filter(|code| code.len() == 3)
            .and_then(|v| str::from_utf8(v).ok()?.parse().ok())
            .filter(|code| (100..=599).contains(code))
            .ok_or(OpeningHandshakeError::InvalidHttp)?;
        if line.next().is_none() {
            return Err(OpeningHandshakeError::InvalidHttp);
        }
        // RFC 9110 §8.6 and RFC 9112 §6.1 forbid these fields on 1xx responses.
        if code < 200 {
            for name in ["Content-Length", "Transfer-Encoding"] {
                if self.values(name).next().is_some() {
                    return Err(OpeningHandshakeError::InvalidField(name));
                }
            }
        }
        Ok(code)
    }

    pub(super) fn check_connection_upgrade(&self) -> Result<(), OpeningHandshakeError> {
        let mut found = false;
        for value in self.list("Connection")? {
            if !is_token(value) {
                return Err(OpeningHandshakeError::InvalidField("Connection"));
            }
            found |= value.eq_ignore_ascii_case(b"Upgrade");
        }
        found
            .then_some(())
            .ok_or(OpeningHandshakeError::InvalidField("Connection"))
    }

    // RFC 6455 §4.2.1 permits other advertised upgrade protocols in a request.
    pub(super) fn check_request_upgrade(&self) -> Result<(), OpeningHandshakeError> {
        let mut found = false;
        for value in self.list("Upgrade")? {
            let mut parts = value.split(|&b| b == b'/');
            if !parts.next().is_some_and(is_token)
                || parts.next().is_some_and(|v| !is_token(v))
                || parts.next().is_some()
            {
                return Err(OpeningHandshakeError::InvalidField("Upgrade"));
            }
            found |= value.eq_ignore_ascii_case(b"websocket");
        }
        found
            .then_some(())
            .ok_or(OpeningHandshakeError::InvalidField("Upgrade"))
    }
}

// RFC 6455 §§4.1–4.2.1. A trailing CR can be completed by the next input.
// Reject malformed line endings and control bytes without waiting for a blank
// line. Stop inspecting bytes at that line, before any binary frames.
fn head_length(prefix: &[u8]) -> Result<Option<usize>, OpeningHandshakeError> {
    let mut used = 0;
    for line in prefix.split_inclusive(|&b| b == b'\n') {
        let Some(content) = line.strip_suffix(b"\r\n") else {
            let partial = line.strip_suffix(b"\r").unwrap_or(line);
            return if valid_field_value(partial) {
                Ok(None)
            } else {
                Err(OpeningHandshakeError::InvalidHttp)
            };
        };
        if !valid_field_value(content) {
            return Err(OpeningHandshakeError::InvalidHttp);
        }
        used += line.len();
        if content.is_empty() {
            return Ok(Some(used));
        }
    }
    Ok(None)
}

fn valid_field_value(value: &[u8]) -> bool {
    value
        .iter()
        .all(|&c| c == b'\t' || (c >= b' ' && c != 0x7f))
}

pub(super) fn token_char(c: u8) -> bool {
    c.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&c)
}

pub(super) fn is_token(value: &[u8]) -> bool {
    !value.is_empty() && value.iter().copied().all(token_char)
}

fn http_1_1_or_higher(version: &[u8]) -> bool {
    matches!(version.strip_prefix(b"HTTP/"), Some([major @ b'1'..=b'9', b'.', minor @ b'0'..=b'9'])
        if *major > b'1' || *minor >= b'1')
}
