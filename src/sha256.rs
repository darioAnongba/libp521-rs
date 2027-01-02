//! Pure, zero-dependency FIPS 180-4 SHA-256 and `bip-schnorr-secp521r1`
//! tagged challenge hashing.

pub(crate) const SHA256_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Precomputed tagged SHA-256 midstate after absorbing `SHA256(tag) || SHA256(tag)` (64 bytes).
pub(crate) const fn tagged_midstate(tag: &[u8]) -> [u32; 8] {
    let mut h = Sha256::new();
    h.update_const(tag);
    let digest = h.finalize();
    let mut block = [0u8; 64];
    let mut i = 0;
    while i < 32 {
        block[i] = digest[i];
        block[32 + i] = digest[i];
        i += 1;
    }
    let mut state = SHA256_IV;
    compress_block(&mut state, &block);
    state
}

pub(crate) const MIDSTATE_AUX: [u32; 8] = tagged_midstate(b"secp521r1-schnorr/aux");
pub(crate) const MIDSTATE_NONCE: [u32; 8] = tagged_midstate(b"secp521r1-schnorr/nonce");
pub(crate) const MIDSTATE_CHALLENGE: [u32; 8] = tagged_midstate(b"secp521r1-schnorr/challenge");

pub(crate) const fn compress_block(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    let mut i = 0;
    while i < 16 {
        let j = 4 * i;
        w[i] = u32::from_be_bytes([block[j], block[j + 1], block[j + 2], block[j + 3]]);
        i += 1;
    }
    while i < 64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
        i += 1;
    }

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];
    let mut r = 0;
    while r < 64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let temp1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(SHA256_K[r])
            .wrapping_add(w[r]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let temp2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(temp1);
        d = c;
        c = b;
        b = a;
        a = temp1.wrapping_add(temp2);
        r += 1;
    }

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

#[derive(Clone)]
pub(crate) struct Sha256 {
    pub(crate) state: [u32; 8],
    pub(crate) buf: [u8; 64],
    pub(crate) buf_len: usize,
    pub(crate) total_len: u64,
}

impl Sha256 {
    pub const fn new() -> Self {
        Self {
            state: SHA256_IV,
            buf: [0; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    pub(crate) const fn from_midstate(state: [u32; 8]) -> Self {
        Self {
            state,
            buf: [0; 64],
            buf_len: 0,
            total_len: 64,
        }
    }

    const fn update_const(&mut self, data: &[u8]) {
        let mut off = 0;
        while off < data.len() {
            self.buf[self.buf_len] = data[off];
            self.buf_len += 1;
            self.total_len = self.total_len.wrapping_add(1);
            if self.buf_len == 64 {
                compress_block(&mut self.state, &self.buf);
                self.buf_len = 0;
            }
            off += 1;
        }
    }

    pub fn update(&mut self, data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);
        let mut off = 0usize;
        if self.buf_len > 0 {
            let rem = 64 - self.buf_len;
            let take = if data.len() < rem { data.len() } else { rem };
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[0..take]);
            self.buf_len += take;
            off = take;
            if self.buf_len == 64 {
                compress_block(&mut self.state, &self.buf);
                self.buf_len = 0;
            }
        }
        while data.len() - off >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[off..off + 64]);
            compress_block(&mut self.state, &block);
            off += 64;
        }
        let tail = data.len() - off;
        if tail > 0 {
            self.buf[0..tail].copy_from_slice(&data[off..data.len()]);
            self.buf_len = tail;
        }
    }

    pub const fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_len.wrapping_mul(8);
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            while self.buf_len < 64 {
                self.buf[self.buf_len] = 0;
                self.buf_len += 1;
            }
            compress_block(&mut self.state, &self.buf);
            self.buf_len = 0;
        }
        while self.buf_len < 56 {
            self.buf[self.buf_len] = 0;
            self.buf_len += 1;
        }
        let len_bytes = bit_len.to_be_bytes();
        let mut i = 0;
        while i < 8 {
            self.buf[56 + i] = len_bytes[i];
            i += 1;
        }
        compress_block(&mut self.state, &self.buf);
        let mut out = [0u8; 32];
        let mut j = 0;
        while j < 8 {
            let word = self.state[j].to_be_bytes();
            out[4 * j] = word[0];
            out[4 * j + 1] = word[1];
            out[4 * j + 2] = word[2];
            out[4 * j + 3] = word[3];
            j += 1;
        }
        out
    }
}

/// `bip-schnorr-secp521r1` challenge hash:
/// `SHA256(SHA256(tag) || SHA256(tag) || point_to_bytes(R) || point_to_bytes(P) || m)`
/// with tag `"secp521r1-schnorr/challenge"`.
pub(crate) fn challenge(r_bytes: &[u8; 66], pk_bytes: &[u8; 66], msg: &[u8]) -> [u8; 32] {
    let mut h = Sha256::from_midstate(MIDSTATE_CHALLENGE);
    h.update(r_bytes);
    h.update(pk_bytes);
    h.update(msg);
    h.finalize()
}
