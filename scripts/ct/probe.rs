// Test-only FFI. The C functions change shadow bits, never Rust data.
unsafe extern "C" {
    fn mark_secret(ptr: *mut u8, len: usize);
    fn mark_public(ptr: *mut u8, len: usize);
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
