//! Whether a mimalloc heap of its own could stand in for the collector's list of every cell: visiting
//! it block by block finds exactly the blocks still allocated from it, so a sweep can find the dead
//! ones in a visit and free them after it. A visitor can't free the block it visits: mimalloc's own
//! check that a page's visited blocks are its used ones fails when it does.

use libmimalloc_sys as mi;
use std::collections::HashMap;
use std::ffi::c_void;

/// Sizes like the collector's cells, some a power of two and some not, and some past a small page.
const SIZES: [usize; 9] = [16, 24, 40, 112, 128, 200, 1000, 5000, 70000];

/// Each allocated block a visit finds, by address, with its size.
fn blocks(heap: *mut mi::mi_heap_t) -> HashMap<usize, usize> {
    unsafe extern "C" fn found(_: *const mi::mi_heap_t, _: *const mi::mi_heap_area_t, block: *mut c_void, size: usize, arg: *mut c_void) -> bool {
        if !block.is_null() {
            let blocks = unsafe { &mut *arg.cast::<Vec<(usize, usize)>>() };
            blocks.push((block as usize, size));
        }
        true
    }
    let mut list: Vec<(usize, usize)> = Vec::new();
    assert!(unsafe { mi::mi_heap_visit_blocks(heap, true, Some(found), (&raw mut list).cast()) });
    let map: HashMap<usize, usize> = list.iter().copied().collect();
    assert_eq!(map.len(), list.len(), "each block is visited once");
    map
}

/// `count` blocks from `heap`, cycling through `SIZES`, by address with the size asked for.
fn allocate(heap: *mut mi::mi_heap_t, count: usize) -> HashMap<usize, usize> {
    (0..count).map(|i| {
        let size = SIZES[i % SIZES.len()];
        let block = unsafe { mi::mi_heap_malloc(heap, size) } as usize;
        assert_ne!(block, 0);
        (block, size)
    }).collect()
}

#[test]
fn a_visit_finds_exactly_the_heaps_live_blocks() {
    unsafe {
        let heap = mi::mi_heap_new();
        let mut live = allocate(heap, 3000);
        let freed: Vec<usize> = live.keys().copied().step_by(3).collect();
        for block in &freed {
            live.remove(block);
            mi::mi_free(*block as *mut c_void);
        }
        let elsewhere: Vec<usize> = (0..100).map(|_| mi::mi_malloc(112) as usize).collect();

        let found = blocks(heap);
        assert_eq!(found.len(), live.len(), "every live block and no freed one");
        for (block, size) in &live {
            let at = found.get(block).unwrap_or_else(|| panic!("live block {block:#x} not visited"));
            assert!(at >= size, "a block of {size} bytes visited as {at}");
        }
        assert!(elsewhere.iter().all(|block| !found.contains_key(block)), "no other heap's block");

        for block in elsewhere {
            mi::mi_free(block as *mut c_void);
        }
        for block in live.keys() {
            mi::mi_free(*block as *mut c_void);
        }
        assert!(blocks(heap).is_empty(), "nothing left once all are freed");
        mi::mi_heap_delete(heap);
    }
}

#[test]
fn a_sweep_frees_the_dead_blocks_a_visit_found() {
    /// A sweep: every other block is dead, found as it is visited and freed after.
    struct Sweep {
        visited: usize,
        dead: Vec<usize>,
        kept: Vec<usize>,
    }
    unsafe extern "C" fn sweep(_: *const mi::mi_heap_t, _: *const mi::mi_heap_area_t, block: *mut c_void, _: usize, arg: *mut c_void) -> bool {
        if !block.is_null() {
            let sweep = unsafe { &mut *arg.cast::<Sweep>() };
            sweep.visited += 1;
            let found = if sweep.visited % 2 == 0 { &mut sweep.dead } else { &mut sweep.kept };
            found.push(block as usize);
        }
        true
    }
    unsafe {
        let heap = mi::mi_heap_new();
        let allocated = allocate(heap, 3000);
        let mut swept = Sweep { visited: 0, dead: Vec::new(), kept: Vec::new() };
        assert!(mi::mi_heap_visit_blocks(heap, true, Some(sweep), (&raw mut swept).cast()));
        assert_eq!(swept.visited, allocated.len(), "every block is visited");
        for block in &swept.dead {
            mi::mi_free(*block as *mut c_void);
        }

        let left = blocks(heap);
        assert_eq!(left.len(), swept.kept.len(), "the freed blocks are gone");
        assert!(swept.kept.iter().all(|block| left.contains_key(block)), "the kept blocks are left");
        for block in swept.kept {
            mi::mi_free(block as *mut c_void);
        }
        mi::mi_heap_delete(heap);
    }
}
