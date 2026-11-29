use core::net::Ipv6Addr;

use super::OpeningHandshakeError;
use super::http::token_char;

// RFC 6455 §3 refers to RFC 3986 for host, path-abempty, and query.
fn uri_chars(value: &str, extra: &[u8]) -> bool {
    let mut bytes = value.bytes();
    while let Some(c) = bytes.next() {
        if c == b'%' {
            if !(bytes.next().is_some_and(|b| b.is_ascii_hexdigit())
                && bytes.next().is_some_and(|b| b.is_ascii_hexdigit()))
            {
                return false;
            }
        } else if !(c.is_ascii_alphanumeric()
            || b"-._~!$&'()*+,;=".contains(&c)
            || extra.contains(&c))
        {
            return false;
        }
    }
    true
}

pub(super) fn valid_host(authority: &str) -> bool {
    if let Some(literal) = authority.strip_prefix('[') {
        let Some((literal, suffix)) = literal.split_once(']') else {
            return false;
        };
        let ipv_future = literal
            .strip_prefix(['v', 'V'])
            .and_then(|v| v.split_once('.'))
            .is_some_and(|(version, address)| {
                !version.is_empty()
                    && version.bytes().all(|b| b.is_ascii_hexdigit())
                    && !address.is_empty()
                    && !address.contains('%')
                    && uri_chars(address, b":")
            });
        return (literal.parse::<Ipv6Addr>().is_ok() || ipv_future)
            && (suffix.is_empty() || suffix.strip_prefix(':').is_some_and(valid_port));
    }
    let (name, port) = authority.split_once(':').unwrap_or((authority, ""));
    !name.is_empty() && uri_chars(name, b"") && valid_port(port)
}

fn valid_port(port: &str) -> bool {
    port.bytes().all(|b| b.is_ascii_digit())
}

pub(super) fn valid_resource_name(name: &str) -> bool {
    name.starts_with('/') && uri_chars(name, b"/?:@")
}

// RFC 6455 §§4.2.2, 4.3. A syntactically valid version other than 13
// elicits version negotiation. Malformed versions are bad requests.
pub(super) fn check_version(value: &[u8]) -> Result<(), OpeningHandshakeError> {
    if value == b"13" {
        return Ok(());
    }
    let valid = matches!(value, [b'0'..=b'9'] | [b'1'..=b'9', b'0'..=b'9'])
        || (matches!(value, [b'1'..=b'2', b'0'..=b'9', b'0'..=b'9']) && value <= b"255");
    Err(if valid {
        OpeningHandshakeError::UnsupportedVersion
    } else {
        OpeningHandshakeError::InvalidField("Sec-WebSocket-Version")
    })
}

// RFC 6455 §4.1, RFC 6454 §7. A browser can supply its serialized origin.
pub(super) fn valid_origin(origin: &str) -> bool {
    origin == "null"
        || origin.split(' ').all(|part| {
            part.split_once("://").is_some_and(|(scheme, authority)| {
                scheme
                    .as_bytes()
                    .first()
                    .is_some_and(u8::is_ascii_alphabetic)
                    && scheme
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b"+-.".contains(&b))
                    && valid_host(authority)
            })
        })
}

// RFC 6455 §§4.3, 9.1: a server can decline every extension, but an offer
// must still match extension-list. Quoted parameter values unescape to token,
// so a comma can only occur as the separator between valid extensions.
pub(super) fn valid_extension(mut value: &[u8]) -> bool {
    if !take_token(&mut value) {
        return false;
    }
    while take(&mut value, b';') {
        if !take_token(&mut value) {
            return false;
        }
        if take(&mut value, b'=') && !parameter_value(&mut value) {
            return false;
        }
    }
    value.is_empty()
}

fn take(value: &mut &[u8], byte: u8) -> bool {
    let Some(rest) = value.strip_prefix(&[byte]) else {
        return false;
    };
    *value = rest.trim_ascii_start();
    true
}

fn take_token(value: &mut &[u8]) -> bool {
    let len = value.iter().take_while(|&&c| token_char(c)).count();
    *value = value[len..].trim_ascii_start();
    len > 0
}

fn parameter_value(value: &mut &[u8]) -> bool {
    let Some(mut rest) = value.strip_prefix(b"\"") else {
        return take_token(value);
    };
    let mut nonempty = false;
    while let Some((&byte, tail)) = rest.split_first() {
        if byte == b'"' {
            *value = tail.trim_ascii_start();
            return nonempty;
        }
        let (byte, tail) = match byte {
            b'\\' => match tail.split_first() {
                Some((&escaped, rest)) => (escaped, rest),
                None => return false,
            },
            _ => (byte, tail),
        };
        if !token_char(byte) {
            return false;
        }
        nonempty = true;
        rest = tail;
    }
    false
}
