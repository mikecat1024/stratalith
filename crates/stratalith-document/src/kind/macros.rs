macro_rules! node_kinds {
    ($(#[$meta:meta])* $vis:vis enum $subset:ident<$doc:lifetime> of $full:ident { $($member:ident),+ $(,)? }) => {
        $(#[$meta])*
        $vis enum $subset<$doc> {
            $($member(&$doc $member)),+
        }

        impl<$doc> TryFrom<&$doc $full> for $subset<$doc> {
            type Error = &$doc $full;

            fn try_from(value: &$doc $full) -> Result<Self, Self::Error> {
                classify_cursor(value)
            }
        }

        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures r == match value {
                $($full::$member(node) => Ok($subset::$member(node)),)+
                other => Err(other),
            },
        ))]
        pub(crate) fn classify_cursor<$doc>(value: &$doc $full) -> Result<$subset<$doc>, &$doc $full> {
            match value {
                $($full::$member(node) => Ok($subset::$member(node)),)+
                other => Err(other),
            }
        }
    };

    ($(#[$meta:meta])* $vis:vis enum $name:ident { $($member:ident),+ $(,)? }) => {
        $(#[$meta])*
        $vis enum $name {
            $($member($member)),+
        }

        $(impl From<$member> for $name {
            fn from(value: $member) -> Self {
                Self::$member(value)
            }
        })+
    };

    ($(#[$meta:meta])* $vis:vis enum $subset:ident of $full:ident { $($member:ident),+ $(,)? }) => {
        node_kinds! { $(#[$meta])* $vis enum $subset { $($member),+ } }

        impl From<$subset> for $full {
            fn from(value: $subset) -> Self {
                match value {
                    $($subset::$member(node) => Self::$member(node)),+
                }
            }
        }

        impl TryFrom<$full> for $subset {
            type Error = $full;

            fn try_from(value: $full) -> Result<Self, Self::Error> {
                match value {
                    $($full::$member(node) => Ok(Self::$member(node)),)+
                    other => Err(other),
                }
            }
        }

        impl $subset {
            pub(crate) fn contains_node(kind: &$crate::NodeKind) -> bool {
                matches!(kind, $($crate::NodeKind::$member(_))|+)
            }
        }
    };
}
