//! A set of small indices, as bits.

use smallvec::SmallVec;

/// A set of small indices, as bits. The first 64 are inline, so a small set never allocates. Sets
/// with the same members are equal, however many words they have.
#[derive(Debug, Clone, Default)]
pub struct BitSet(SmallVec<[u64; 1]>);

impl BitSet {
    /// The words up to the last one with a member in it.
    fn words(&self) -> &[u64] {
        let len = self.0.iter().rposition(|&word| word != 0).map_or(0, |last| last + 1);
        &self.0[..len]
    }

    pub fn contains(&self, i: usize) -> bool {
        self.0.get(i / 64).is_some_and(|word| word & 1 << (i % 64) != 0)
    }

    pub fn insert(&mut self, i: usize) {
        if self.0.len() <= i / 64 {
            self.0.resize(i / 64 + 1, 0);
        }
        self.0[i / 64] |= 1 << (i % 64);
    }

    /// Make `i` a member if `member`, else not.
    pub fn set(&mut self, i: usize, member: bool) {
        if member {
            self.insert(i);
        } else {
            self.remove(i);
        }
    }

    pub fn remove(&mut self, i: usize) {
        if let Some(word) = self.0.get_mut(i / 64) {
            *word &= !(1 << (i % 64));
        }
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    /// Keep only the members `other` has too.
    pub fn intersect_with(&mut self, other: &BitSet) {
        for (i, word) in self.0.iter_mut().enumerate() {
            *word &= other.0.get(i).copied().unwrap_or(0);
        }
    }

    /// Whether `other` has every member this has.
    pub fn is_subset(&self, other: &BitSet) -> bool {
        self.0.iter().enumerate().all(|(i, &word)| word & !other.0.get(i).copied().unwrap_or(0) == 0)
    }

    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(i, &word)| (0..64).filter(move |bit| word & 1 << bit != 0).map(move |bit| i * 64 + bit))
    }
}

impl FromIterator<usize> for BitSet {
    fn from_iter<I: IntoIterator<Item = usize>>(members: I) -> Self {
        let mut set = BitSet::default();
        for i in members {
            set.insert(i);
        }
        set
    }
}

impl PartialEq for BitSet {
    fn eq(&self, other: &Self) -> bool {
        self.words() == other.words()
    }
}

impl Eq for BitSet {}

impl std::hash::Hash for BitSet {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.words().hash(state)
    }
}

#[cfg(test)]
mod tests {
    use super::BitSet;
    use std::hash::{BuildHasher, Hash};

    fn hash(set: &BitSet) -> u64 {
        rustc_hash::FxBuildHasher.hash_one(set)
    }

    #[test]
    fn a_bit_set_is_its_members() {
        let mut far: BitSet = [3, 70, 130].into_iter().collect();
        assert!(far.contains(3) && far.contains(70) && far.contains(130) && !far.contains(4) && !far.contains(200));
        assert_eq!(far.iter().collect::<Vec<_>>(), vec![3, 70, 130]);
        far.remove(70);
        far.remove(130);
        let near: BitSet = [3].into_iter().collect();
        assert_eq!(far, near, "emptied words count for nothing");
        assert_eq!(hash(&far), hash(&near));
        assert!(near.is_subset(&far) && BitSet::default().is_subset(&near) && !near.is_subset(&BitSet::default()));
        let mut both: BitSet = [3, 9, 100].into_iter().collect();
        both.intersect_with(&[9, 100, 101].into_iter().collect());
        assert_eq!(both, [9, 100].into_iter().collect());
        both.clear();
        assert_eq!(both, BitSet::default());
    }
}
