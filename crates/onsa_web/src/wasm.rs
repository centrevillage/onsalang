//! One synchronous exchange. Slot zero holds the request, then the JSON.
//! The other slots hold the blobs until JavaScript has copied them.
use std::cell::RefCell;

thread_local! {
    static SLOTS: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

#[unsafe(no_mangle)]
pub extern "C" fn input(len: usize) -> *mut u8 {
    SLOTS.with_borrow_mut(|slots| {
        slots.push(vec![0; len]);
        slots[0].as_mut_ptr()
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn request() {
    SLOTS.with_borrow_mut(|slots| {
        let answer = super::answer(std::str::from_utf8(&slots[0]).expect("TextEncoder"));
        slots[0] = answer.json.into_bytes();
        slots.extend(answer.blobs);
    });
}

#[unsafe(no_mangle)]
pub extern "C" fn pointer(i: usize) -> *const u8 {
    SLOTS.with_borrow(|slots| slots[i].as_ptr())
}

#[unsafe(no_mangle)]
pub extern "C" fn length(i: usize) -> usize {
    SLOTS.with_borrow(|slots| slots[i].len())
}

#[unsafe(no_mangle)]
pub extern "C" fn release() {
    SLOTS.with_borrow_mut(Vec::clear);
}

// A trap can leave SLOTS borrowed. Read only what the driver already saved.
#[unsafe(no_mangle)]
pub extern "C" fn panic_pointer(location: bool) -> *const u8 {
    onsa_driver::internal::caught_text(location).0
}

#[unsafe(no_mangle)]
pub extern "C" fn panic_length(location: bool) -> usize {
    onsa_driver::internal::caught_text(location).1
}
