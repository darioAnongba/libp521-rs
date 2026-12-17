use std::convert::TryInto;

// Byte rearrangements only. Callers validate field elements and curve membership.
pub(crate) fn compressed(packed: &[u8; 66]) -> Option<[u8; 67]> {
    if packed[0] & 0x7e != 0 {
        return None;
    }
    let mut sec = [0; 67];
    sec[0] = 2 | (packed[0] >> 7);
    sec[1..].copy_from_slice(packed);
    sec[1] &= 1;
    Some(sec)
}

pub(crate) fn packed(sec: &[u8; 67]) -> Option<[u8; 66]> {
    if !matches!(sec[0], 2 | 3) || sec[1] > 1 {
        return None;
    }
    let mut out = [0; 66];
    out.copy_from_slice(&sec[1..]);
    out[0] |= (sec[0] & 1) << 7;
    Some(out)
}

/// Header fields after checking the draft, profile, key kind and root metadata.
#[derive(Clone, Copy, Default, Debug, Eq, PartialEq)]
pub(crate) struct Origin {
    pub depth: u8,
    pub parent: [u8; 4],
    pub index: u32,
}

impl Origin {
    pub fn next(self, parent: [u8; 4], index: u32) -> Option<Self> {
        Some(Self {
            depth: self.depth.checked_add(1)?,
            parent,
            index,
        })
    }

    pub fn encode(self, public: bool) -> [u8; 16] {
        let mut out = [0; 16];
        out[..6].copy_from_slice(b"P521\x04\x01");
        out[6] = u8::from(public);
        out[7] = self.depth;
        out[8..12].copy_from_slice(&self.parent);
        out[12..].copy_from_slice(&self.index.to_be_bytes());
        out
    }

    pub fn decode(raw: &[u8; 16], public: bool) -> Option<Self> {
        if &raw[..6] != b"P521\x04\x01" || raw[6] != u8::from(public) {
            return None;
        }
        let depth = raw[7];
        let parent = raw[8..12].try_into().unwrap();
        let index = u32::from_be_bytes(raw[12..].try_into().unwrap());
        if depth == 0 && (parent != [0; 4] || index != 0) {
            return None;
        }
        Some(Self {
            depth,
            parent,
            index,
        })
    }
}

// Optional local transport, outside the libp521 transcript. Bit 1 of
// the commitment header carries the single high bit of the response.
pub(crate) fn squeeze(sig: &[u8; 132]) -> Option<[u8; 131]> {
    if sig[0] & 0x7e != 0 || sig[66] > 1 {
        return None;
    }
    let mut raw = [0; 131];
    raw[..66].copy_from_slice(&sig[..66]);
    raw[0] |= sig[66] << 1;
    raw[66..].copy_from_slice(&sig[67..]);
    Some(raw)
}

pub(crate) fn restore(raw: &[u8; 131]) -> Option<[u8; 132]> {
    if raw[0] & 0x7c != 0 {
        return None;
    }
    let mut sig = [0; 132];
    sig[..66].copy_from_slice(&raw[..66]);
    sig[0] &= 0x81;
    sig[66] = (raw[0] >> 1) & 1;
    sig[67..].copy_from_slice(&raw[66..]);
    Some(sig)
}
