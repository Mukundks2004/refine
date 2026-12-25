#![no_std]

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    loop {}
}

#[no_mangle]
pub extern "C" fn add(a: u64, b: u64) -> u64 {
    a.wrapping_add(b)
}
