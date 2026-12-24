// Only for synthetic fixture consumers. A second request always fails.
use hashstone_fastp::rand_core::{TryCryptoRng, TryRng};

pub struct Fixture(pub Option<[u8; 32]>);

impl TryCryptoRng for Fixture {}
impl TryRng for Fixture {
    type Error = core::fmt::Error;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        Err(core::fmt::Error)
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        Err(core::fmt::Error)
    }
    fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), Self::Error> {
        if out.len() != 32 {
            return Err(core::fmt::Error);
        }
        out.copy_from_slice(&self.0.take().ok_or(core::fmt::Error)?);
        Ok(())
    }
}

pub fn number<const N: usize>(x: u8) -> [u8; N] {
    let mut b = [0; N];
    b[N - 1] = x;
    b
}

pub fn fresh(x: u8) -> Fixture {
    Fixture(Some(number(x)))
}
