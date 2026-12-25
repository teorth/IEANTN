/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Nodes.ZetaZeroLocations.v9.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v12.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v13.Conclusions

/-!
# Bridge: `ZetaZeroLocations.v9` (`8000 < Im s ≤ 9000`) from the halves `v12` and `v13`

Concatenates the two 500-height zero-location nodes `ZetaZeroLocations.v12` (`8000 < Im s ≤ 8500`,
572 zeros) and `ZetaZeroLocations.v13` (`8500 < Im s ≤ 9000`, 576 zeros) into the three conclusions
of `ZetaZeroLocations.v9` (`8000 < Im s ≤ 9000`, 1148 zeros), so that `v9` is established in the
core build without running Comparator on the full 1000-height range:

* `ordinates_8000_9000 = ordinates_8000_8500 ++ ordinates_8500_9000` holds definitionally (`rfl`);
* `Set.Ioc (8000 : ℝ) 9000 = Set.Ioc 8000 8500 ∪ Set.Ioc 8500 9000` splits `located_8000_9000` into
  the two halves;
* `List.mem_append` splits `unique_8000_9000` across the two ordinate lists;
* `Set.ncard_union_eq` on the disjoint finite zero sets yields `572 + 576 = 1148`.
-/

namespace IEANTN.Bridges.ZetaZeroLocations

open IEANTN

set_option maxRecDepth 4096 in
theorem ordinates_8000_9000_eq_append :
    _root_.ZetaZeroLocations.v9.ordinates_8000_9000 =
      _root_.ZetaZeroLocations.v12.ordinates_8000_8500 ++
        _root_.ZetaZeroLocations.v13.ordinates_8500_9000 := by
  rfl

private theorem zetaZeroesIn_8000_9000_split :
    zetaZeroesIn Set.univ (Set.Ioc 8000 9000) =
      zetaZeroesIn Set.univ (Set.Ioc 8000 8500) ∪ zetaZeroesIn Set.univ (Set.Ioc 8500 9000) := by
  ext s
  constructor
  · rintro ⟨hr, ⟨h1, h2⟩, hz⟩
    rcases le_or_gt s.im 8500 with h | h
    · exact Or.inl ⟨hr, ⟨h1, h⟩, hz⟩
    · exact Or.inr ⟨hr, ⟨h, h2⟩, hz⟩
  · rintro (⟨hr, ⟨h1, h2⟩, hz⟩ | ⟨hr, ⟨h1, h2⟩, hz⟩)
    · exact ⟨hr, ⟨h1, h2.trans (by norm_num)⟩, hz⟩
    · exact ⟨hr, ⟨lt_of_le_of_lt (by norm_num) h1, h2⟩, hz⟩

private theorem zetaZeroesIn_8000_9000_disjoint :
    Disjoint
      (zetaZeroesIn Set.univ (Set.Ioc 8000 8500))
      (zetaZeroesIn Set.univ (Set.Ioc 8500 9000)) := by
  rw [Set.disjoint_left]
  rintro s ⟨-, ⟨-, h1⟩, -⟩ ⟨-, ⟨h2, -⟩, -⟩
  linarith

/-- `ZetaZeroLocations.v12.located_8000_8500` and `ZetaZeroLocations.v13.located_8500_9000`
together imply `ZetaZeroLocations.v9.located_8000_9000`. -/
theorem located_8000_9000_of_halves
    (h12 : _root_.ZetaZeroLocations.v12.located_8000_8500)
    (h13 : _root_.ZetaZeroLocations.v13.located_8500_9000) :
    _root_.ZetaZeroLocations.v9.located_8000_9000 := by
  intro s hs
  rw [zetaZeroesIn_8000_9000_split] at hs
  rcases hs with hs12 | hs13
  · obtain ⟨hre, hord, m, hm, hclose⟩ := h12 s hs12
    exact ⟨hre, hord, m, ordinates_8000_9000_eq_append ▸ List.mem_append_left _ hm, hclose⟩
  · obtain ⟨hre, hord, m, hm, hclose⟩ := h13 s hs13
    exact ⟨hre, hord, m, ordinates_8000_9000_eq_append ▸ List.mem_append_right _ hm, hclose⟩

/-- `ZetaZeroLocations.v12.unique_8000_8500` and `ZetaZeroLocations.v13.unique_8500_9000`
together imply `ZetaZeroLocations.v9.unique_8000_9000`. -/
theorem unique_8000_9000_of_halves
    (h12 : _root_.ZetaZeroLocations.v12.unique_8000_8500)
    (h13 : _root_.ZetaZeroLocations.v13.unique_8500_9000) :
    _root_.ZetaZeroLocations.v9.unique_8000_9000 := by
  intro m hm
  rw [ordinates_8000_9000_eq_append, List.mem_append] at hm
  rcases hm with hm12 | hm13
  · exact h12 m hm12
  · exact h13 m hm13

/-- `ZetaZeroLocations.v12.count_8000_8500` and `ZetaZeroLocations.v13.count_8500_9000`
together imply `ZetaZeroLocations.v9.count_8000_9000`. -/
theorem count_8000_9000_of_halves
    (h12 : _root_.ZetaZeroLocations.v12.count_8000_8500)
    (h13 : _root_.ZetaZeroLocations.v13.count_8500_9000) :
    _root_.ZetaZeroLocations.v9.count_8000_9000 := by
  unfold _root_.ZetaZeroLocations.v12.count_8000_8500 at h12
  unfold _root_.ZetaZeroLocations.v13.count_8500_9000 at h13
  unfold _root_.ZetaZeroLocations.v9.count_8000_9000
  have hf12 : (zetaZeroesIn Set.univ (Set.Ioc 8000 8500)).Finite :=
    Set.finite_of_ncard_pos (by omega)
  have hf13 : (zetaZeroesIn Set.univ (Set.Ioc 8500 9000)).Finite :=
    Set.finite_of_ncard_pos (by omega)
  rw [zetaZeroesIn_8000_9000_split,
    Set.ncard_union_eq zetaZeroesIn_8000_9000_disjoint hf12 hf13, h12, h13]

end IEANTN.Bridges.ZetaZeroLocations
