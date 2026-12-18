// Test-only FFI. The C functions change shadow bits, never Rust data.
unsafe extern "C" {
    fn mark_secret(ptr: *mut u8, len: usize);
    fn mark_public(ptr: *mut u8, len: usize);
    fn read_vbits(ptr: *const u8, out: *mut u8, len: usize) -> u32;
}

pub fn secret<const N: usize>(value: &mut [u8; N]) {
    // SAFETY: exclusive, live array for exactly N bytes, no retained pointer.
    unsafe { mark_secret(value.as_mut_ptr(), N) }
}

pub fn public<T: Copy>(mut value: T) -> T {
    // SAFETY: the C shim annotates only the shadow of this live stack copy.
    unsafe { mark_public((&raw mut value).cast(), size_of::<T>()) }
    value
}

// Read shadow metadata only. No secret bytes are printed or declassified.
pub fn marked<const N: usize>(value: &[u8; N]) -> [u8; N] {
    let mut bits = [0; N];
    // SAFETY: both arrays are live for N bytes, with disjoint storage.
    let status = unsafe { read_vbits(value.as_ptr(), bits.as_mut_ptr(), N) };
    assert_eq!(status, 1, "Memcheck shadow data unavailable");
    bits
}
