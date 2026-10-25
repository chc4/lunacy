use crate::MiMalloc;
use core::alloc::Layout;
use core::ffi::c_void;

/// A mimalloc heap of its own, whose blocks are on pages no other heap allocates from. Only the
/// thread that made it may allocate from it, and its blocks may be freed from any thread. When it
/// is dropped, the blocks still allocated from it go to the thread's default heap.
pub struct Heap(*mut ffi::mi_heap_t);

impl Heap {
    pub fn new() -> Self {
        Heap(unsafe { ffi::mi_heap_new() })
    }

    /// A block for `layout` that starts at the address returned, or null if there is no memory for
    /// one. An aligned allocation's address may be inside its block, and `visit` reports a block by
    /// its start. So `layout` must be one mimalloc's plain allocation aligns.
    ///
    /// # Safety
    /// The calling thread must be the one that made the heap, and `layout` must have a nonzero size.
    #[inline]
    pub unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        assert!(crate::plain(layout.size(), layout.align()), "a layout mimalloc's plain allocation aligns");
        ffi::mi_heap_malloc(self.0, layout.size()) as *mut u8
    }

    /// Call `found` with the start of every block allocated from the heap. `found` must not free a
    /// block of the heap, since mimalloc checks that the blocks it visits are each page's used ones.
    pub fn visit<F: FnMut(*mut u8)>(&self, mut found: F) {
        unsafe extern "C" fn each<F: FnMut(*mut u8)>(_: *const ffi::mi_heap_t, _: *const ffi::mi_heap_area_t, block: *mut c_void, _: usize, found: *mut c_void) -> bool {
            if !block.is_null() {
                unsafe { (*found.cast::<F>())(block.cast()) };
            }
            true
        }
        unsafe { ffi::mi_heap_visit_blocks(self.0, true, Some(each::<F>), (&raw mut found).cast()) };
    }

    /// Free a block of any heap.
    ///
    /// # Safety
    /// `ptr` must be a live block of a mimalloc heap.
    #[inline]
    pub unsafe fn free(ptr: *mut u8) {
        ffi::mi_free(ptr as *mut c_void);
    }
}

impl Drop for Heap {
    fn drop(&mut self) {
        unsafe { ffi::mi_heap_delete(self.0) }
    }
}
#[cfg(not(feature = "v2"))]
use core::ffi::{c_char, CStr};

/// `mi_option_purge_delay` in mimalloc.h's `mi_option_e`, which libmimalloc-sys doesn't bind.
const PURGE_DELAY: ffi::mi_option_t = 15;

impl MiMalloc {
    /// Never return freed memory to the OS. Deciding whether a purge is due reads the clock each
    /// time a page goes back to an arena, which this stops too.
    pub fn disable_purging(&self) {
        unsafe { ffi::mi_option_set(PURGE_DELAY, -1) }
    }

    /// Get the mimalloc version.
    ///
    /// For mimalloc version 1.8.6, this will return 186.
    pub fn version(&self) -> u32 {
        unsafe { ffi::mi_version() as u32 }
    }

    /// Return the amount of available bytes in a memory block.
    ///
    /// # Safety
    /// `ptr` must point to a memory block allocated by mimalloc, or be null.
    #[inline]
    pub unsafe fn usable_size(&self, ptr: *const u8) -> usize {
        ffi::mi_usable_size(ptr as *const c_void)
    }

    /// Extract a string containing the JSON statistics for the whole process
    ///
    /// Allocates (using mimalloc itself) to store the JSON structure.
    #[cfg(not(feature = "v2"))]
    pub fn stats_json() -> Result<StatsJson, &'static str> {
        unsafe {
            let buf = ffi::mi_stats_get_json(0, core::ptr::null::<c_char>() as *mut _);
            if let Some(inner) = core::ptr::NonNull::new(buf) {
                Ok(StatsJson { inner })
            } else {
                Err("failed to call mi_stats_get_json")
            }
        }
    }
}

#[cfg(not(feature = "v2"))]
/// Wrapper around the output of `MiMalloc::stats_json()`
///
/// Derefs to a CStr
pub struct StatsJson {
    inner: core::ptr::NonNull<c_char>,
}

#[cfg(not(feature = "v2"))]
impl core::ops::Deref for StatsJson {
    type Target = CStr;

    fn deref(&self) -> &Self::Target {
        unsafe {
            let cstr = CStr::from_ptr(self.inner.as_ptr());
            &cstr
        }
    }
}

#[cfg(not(feature = "v2"))]
impl Drop for StatsJson {
    fn drop(&mut self) {
        unsafe { ffi::mi_free(self.inner.as_ptr() as _) }
    }
}

#[cfg(test)]
mod test {
    use super::*;
    use core::alloc::GlobalAlloc;
    use core::alloc::Layout;

    #[test]
    fn it_gets_version() {
        let version = MiMalloc.version();
        assert!(version != 0);
    }

    #[test]
    fn it_checks_usable_size() {
        unsafe {
            let layout = Layout::from_size_align(8, 8).unwrap();
            let alloc = MiMalloc;

            let ptr = alloc.alloc(layout);
            let usable_size = alloc.usable_size(ptr);
            alloc.dealloc(ptr, layout);
            assert!(usable_size >= 8);
        }
    }

    #[test]
    #[cfg(not(feature = "v2"))]
    fn test_stats_json() {
        let stats = MiMalloc::stats_json().expect("should get stats");
        let slice = stats.to_str().expect("should be valid UTF-8");
        assert_eq!(slice.chars().next(), Some('{'));
        assert!(stats.count_bytes() > 1);
    }
}
