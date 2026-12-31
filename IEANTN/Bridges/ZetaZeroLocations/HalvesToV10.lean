/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Nodes.ZetaZeroLocations.v10.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v14.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v15.Conclusions

/-!
# Bridge: `ZetaZeroLocations.v10` (`9000 < Im s ≤ 10000`) from the halves `v14` and `v15`

Concatenates the two 500-height zero-location nodes `ZetaZeroLocations.v14` (`9000 < Im s ≤ 9500`,
580 zeros) and `ZetaZeroLocations.v15` (`9500 < Im s ≤ 10000`, 584 zeros) into the three conclusions
of `ZetaZeroLocations.v10` (`9000 < Im s ≤ 10000`, 1164 zeros), so that `v10` is established in the
core build without running Comparator on the full 1000-height range:

* `ordinates_9000_10000 = ordinates_9000_9500 ++ ordinates_9500_10000` holds definitionally (`rfl`);
* `Set.Ioc (9000 : ℝ) 10000 = Set.Ioc 9000 9500 ∪ Set.Ioc 9500 10000` splits `located_9000_10000` into
  the two halves;
* `List.mem_append` splits `unique_9000_10000` across the two ordinate lists;
* `Set.ncard_union_eq` on the disjoint finite zero sets yields `580 + 584 = 1164`.
-/

namespace IEANTN.Bridges.ZetaZeroLocations

open IEANTN

set_option maxRecDepth 4096 in
theorem ordinates_9000_10000_eq_append :
    _root_.ZetaZeroLocations.v10.ordinates_9000_10000 =
      _root_.ZetaZeroLocations.v14.ordinates_9000_9500 ++
        _root_.ZetaZeroLocations.v15.ordinates_9500_10000 := by
  rfl

private theorem zetaZeroesIn_9000_10000_split :
    zetaZeroesIn Set.univ (Set.Ioc 9000 10000) =
      zetaZeroesIn Set.univ (Set.Ioc 9000 9500) ∪ zetaZeroesIn Set.univ (Set.Ioc 9500 10000) := by
  ext s
  constructor
  · rintro ⟨hr, ⟨h1, h2⟩, hz⟩
    rcases le_or_gt s.im 9500 with h | h
    · exact Or.inl ⟨hr, ⟨h1, h⟩, hz⟩
    · exact Or.inr ⟨hr, ⟨h, h2⟩, hz⟩
  · rintro (⟨hr, ⟨h1, h2⟩, hz⟩ | ⟨hr, ⟨h1, h2⟩, hz⟩)
    · exact ⟨hr, ⟨h1, h2.trans (by norm_num)⟩, hz⟩
    · exact ⟨hr, ⟨lt_of_le_of_lt (by norm_num) h1, h2⟩, hz⟩

private theorem zetaZeroesIn_9000_10000_disjoint :
    Disjoint
      (zetaZeroesIn Set.univ (Set.Ioc 9000 9500))
      (zetaZeroesIn Set.univ (Set.Ioc 9500 10000)) := by
  rw [Set.disjoint_left]
  rintro s ⟨-, ⟨-, h1⟩, -⟩ ⟨-, ⟨h2, -⟩, -⟩
  linarith

/-- `ZetaZeroLocations.v14.located_9000_9500` and `ZetaZeroLocations.v15.located_9500_10000`
together imply `ZetaZeroLocations.v10.located_9000_10000`. -/
theorem located_9000_10000_of_halves
    (h14 : _root_.ZetaZeroLocations.v14.located_9000_9500)
    (h15 : _root_.ZetaZeroLocations.v15.located_9500_10000) :
    _root_.ZetaZeroLocations.v10.located_9000_10000 := by
  intro s hs
  rw [zetaZeroesIn_9000_10000_split] at hs
  rcases hs with hs14 | hs15
  · obtain ⟨hre, hord, m, hm, hclose⟩ := h14 s hs14
    exact ⟨hre, hord, m, ordinates_9000_10000_eq_append ▸ List.mem_append_left _ hm, hclose⟩
  · obtain ⟨hre, hord, m, hm, hclose⟩ := h15 s hs15
    exact ⟨hre, hord, m, ordinates_9000_10000_eq_append ▸ List.mem_append_right _ hm, hclose⟩

/-- `ZetaZeroLocations.v14.unique_9000_9500` and `ZetaZeroLocations.v15.unique_9500_10000`
together imply `ZetaZeroLocations.v10.unique_9000_10000`. -/
theorem unique_9000_10000_of_halves
    (h14 : _root_.ZetaZeroLocations.v14.unique_9000_9500)
    (h15 : _root_.ZetaZeroLocations.v15.unique_9500_10000) :
    _root_.ZetaZeroLocations.v10.unique_9000_10000 := by
  intro m hm
  rw [ordinates_9000_10000_eq_append, List.mem_append] at hm
  rcases hm with hm14 | hm15
  · exact h14 m hm14
  · exact h15 m hm15

/-- `ZetaZeroLocations.v14.count_9000_9500` and `ZetaZeroLocations.v15.count_9500_10000`
together imply `ZetaZeroLocations.v10.count_9000_10000`. -/
theorem count_9000_10000_of_halves
    (h14 : _root_.ZetaZeroLocations.v14.count_9000_9500)
    (h15 : _root_.ZetaZeroLocations.v15.count_9500_10000) :
    _root_.ZetaZeroLocations.v10.count_9000_10000 := by
  unfold _root_.ZetaZeroLocations.v14.count_9000_9500 at h14
  unfold _root_.ZetaZeroLocations.v15.count_9500_10000 at h15
  unfold _root_.ZetaZeroLocations.v10.count_9000_10000
  have hf14 : (zetaZeroesIn Set.univ (Set.Ioc 9000 9500)).Finite :=
    Set.finite_of_ncard_pos (by omega)
  have hf15 : (zetaZeroesIn Set.univ (Set.Ioc 9500 10000)).Finite :=
    Set.finite_of_ncard_pos (by omega)
  rw [zetaZeroesIn_9000_10000_split,
    Set.ncard_union_eq zetaZeroesIn_9000_10000_disjoint hf14 hf15, h14, h15]

end IEANTN.Bridges.ZetaZeroLocations
