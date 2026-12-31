/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.PrimeGapRecords.v1.Conclusions
import GapData

/-! # Checking the 75 consecutive prime pairs in Table 8 -/

open PrimeGapRecords OliveiraESilva2014.v1

private theorem table_eq : table8 = rows.map Row.pair := by decide +kernel

theorem PrimeGapRecords.v1.challenge_consecutive : PrimeGapRecords.v1.consecutive := by
  intro p g h
  rw [table_eq] at h
  obtain ⟨r, hr, he⟩ := List.mem_map.mp h
  have hs := r.sound (all_valid _ hr)
  rw [he] at hs
  exact hs
