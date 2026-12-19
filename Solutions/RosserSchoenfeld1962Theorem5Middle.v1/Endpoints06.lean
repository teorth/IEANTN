/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Blocks10
import MiddleAnalysis
open Real Finset
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962Theorem5Finite.v1 (upperMain)
namespace RSMiddle
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

lemma endpoint_42702_44380 : lowerMain 44380+2617/10000 < primeReciprocalSum 42702 ∧
    primeReciprocalSum 44380 < upperMain 42702+2612/10000 := by
  have hs := floor_lower 10000000000 42702 (by norm_num)
  rw [prefix_42702] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 44380 (by norm_num)
  rw [prefix_44380] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 44380 15 7 0 (10700545/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10700545/1000000) 3 7 0 (2370295/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 42702 15 7 (10662001/1000000) (10662002/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10662001/1000000) 3 7 (2366686/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 42702 44380 (26287993131/10000000000) (10700545/1000000) (2370295/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 42702 44380 (26322722128/10000000000) (10662001/1000000) (10662002/1000000) (2366686/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_44380_46180 : lowerMain 46180+2617/10000 < primeReciprocalSum 44380 ∧
    primeReciprocalSum 46180 < upperMain 44380+2612/10000 := by
  have hs := floor_lower 10000000000 44380 (by norm_num)
  rw [prefix_44380] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 46180 (by norm_num)
  rw [prefix_46180] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 46180 15 7 0 (10740303/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10740303/1000000) 3 7 0 (2374004/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 44380 15 7 (10700544/1000000) (10700545/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10700544/1000000) 3 7 (2370294/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 44380 46180 (26322677747/10000000000) (10740303/1000000) (2374004/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 44380 46180 (26358300677/10000000000) (10700544/1000000) (10700545/1000000) (2370294/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_46180_48072 : lowerMain 48072+2617/10000 < primeReciprocalSum 46180 ∧
    primeReciprocalSum 48072 < upperMain 46180+2612/10000 := by
  have hs := floor_lower 10000000000 46180 (by norm_num)
  rw [prefix_46180] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 48072 (by norm_num)
  rw [prefix_48072] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 48072 15 7 0 (10780456/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10780456/1000000) 3 7 0 (2377735/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 46180 15 7 (10740302/1000000) (10740303/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10740302/1000000) 3 7 (2374003/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 46180 48072 (26358254496/10000000000) (10780456/1000000) (2377735/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 46180 48072 (26395232676/10000000000) (10740302/1000000) (10740303/1000000) (2374003/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_48072_49992 : lowerMain 49992+2617/10000 < primeReciprocalSum 48072 ∧
    primeReciprocalSum 49992 < upperMain 48072+2612/10000 := by
  have hs := floor_lower 10000000000 48072 (by norm_num)
  rw [prefix_48072] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 49992 (by norm_num)
  rw [prefix_49992] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 49992 15 7 0 (10819619/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10819619/1000000) 3 7 0 (2381362/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 48072 15 7 (10780455/1000000) (10780456/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10780455/1000000) 3 7 (2377734/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 48072 49992 (26395184603/10000000000) (10819619/1000000) (2381362/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 48072 49992 (26432150586/10000000000) (10780455/1000000) (10780456/1000000) (2377734/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_49992_51948 : lowerMain 51948+2617/10000 < primeReciprocalSum 49992 ∧
    primeReciprocalSum 51948 < upperMain 49992+2612/10000 := by
  have hs := floor_lower 10000000000 49992 (by norm_num)
  rw [prefix_49992] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 51948 (by norm_num)
  rw [prefix_51948] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 51948 15 7 0 (10857999/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10857999/1000000) 3 7 0 (2384903/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 49992 15 7 (10819618/1000000) (10819619/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10819618/1000000) 3 7 (2381360/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 49992 51948 (26432100593/10000000000) (10857999/1000000) (2384903/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 49992 51948 (26468051739/10000000000) (10819618/1000000) (10819619/1000000) (2381360/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_51948_54000 : lowerMain 54000+2617/10000 < primeReciprocalSum 51948 ∧
    primeReciprocalSum 54000 < upperMain 51948+2612/10000 := by
  have hs := floor_lower 10000000000 51948 (by norm_num)
  rw [prefix_51948] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 54000 (by norm_num)
  rw [prefix_54000] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 54000 15 7 0 (10896740/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10896740/1000000) 3 7 0 (2388464/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 51948 15 7 (10857998/1000000) (10857999/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10857998/1000000) 3 7 (2384901/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 51948 54000 (26467999790/10000000000) (10896740/1000000) (2388464/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 51948 54000 (26503160121/10000000000) (10857998/1000000) (10857999/1000000) (2384901/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_54000_56130 : lowerMain 56130+2617/10000 < primeReciprocalSum 54000 ∧
    primeReciprocalSum 56130 < upperMain 54000+2612/10000 := by
  have hs := floor_lower 10000000000 54000 (by norm_num)
  rw [prefix_54000] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 56130 (by norm_num)
  rw [prefix_56130] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 56130 15 7 0 (10935426/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10935426/1000000) 3 7 0 (2392008/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 54000 15 7 (10896739/1000000) (10896740/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10896739/1000000) 3 7 (2388463/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 54000 56130 (26503106120/10000000000) (10935426/1000000) (2392008/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 54000 56130 (26538567466/10000000000) (10896739/1000000) (10896740/1000000) (2388463/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_56130_58216 : lowerMain 58216+2617/10000 < primeReciprocalSum 56130 ∧
    primeReciprocalSum 58216 < upperMain 56130+2612/10000 := by
  have hs := floor_lower 10000000000 56130 (by norm_num)
  rw [prefix_56130] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 58216 (by norm_num)
  rw [prefix_58216] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 58216 15 7 0 (10971916/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10971916/1000000) 3 7 0 (2395339/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 56130 15 7 (10935425/1000000) (10935426/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10935425/1000000) 3 7 (2392007/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 56130 58216 (26538511335/10000000000) (10971916/1000000) (2395339/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 56130 58216 (26573726492/10000000000) (10935425/1000000) (10935426/1000000) (2392007/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_58216_60396 : lowerMain 60396+2617/10000 < primeReciprocalSum 58216 ∧
    primeReciprocalSum 60396 < upperMain 58216+2612/10000 := by
  have hs := floor_lower 10000000000 58216 (by norm_num)
  rw [prefix_58216] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 60396 (by norm_num)
  rw [prefix_60396] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 60396 15 7 0 (11008679/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11008679/1000000) 3 7 0 (2398684/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 58216 15 7 (10971915/1000000) (10971916/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10971915/1000000) 3 7 (2395338/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 58216 60396 (26573668275/10000000000) (11008679/1000000) (2398684/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 58216 60396 (26606786103/10000000000) (10971915/1000000) (10971916/1000000) (2395338/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_60396_62742 : lowerMain 62742+2617/10000 < primeReciprocalSum 60396 ∧
    primeReciprocalSum 62742 < upperMain 60396+2612/10000 := by
  have hs := floor_lower 10000000000 60396 (by norm_num)
  rw [prefix_60396] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 62742 (by norm_num)
  rw [prefix_62742] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 62742 15 7 0 (11046787/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11046787/1000000) 3 7 0 (2402140/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 60396 15 7 (11008678/1000000) (11008679/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11008678/1000000) 3 7 (2398683/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 60396 62742 (26606725706/10000000000) (11046787/1000000) (2402140/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 60396 62742 (26639926135/10000000000) (11008678/1000000) (11008679/1000000) (2398683/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_62742_65202 : lowerMain 65202+2617/10000 < primeReciprocalSum 62742 ∧
    primeReciprocalSum 65202 < upperMain 62742+2612/10000 := by
  have hs := floor_lower 10000000000 62742 (by norm_num)
  rw [prefix_62742] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 65202 (by norm_num)
  rw [prefix_65202] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 65202 15 7 0 (11085246/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11085246/1000000) 3 7 0 (2405616/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 62742 15 7 (11046786/1000000) (11046787/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11046786/1000000) 3 7 (2402139/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 62742 65202 (26639863392/10000000000) (11085246/1000000) (2405616/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 62742 65202 (26674171064/10000000000) (11046786/1000000) (11046787/1000000) (2402139/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_65202_67732 : lowerMain 67732+2617/10000 < primeReciprocalSum 65202 ∧
    primeReciprocalSum 67732 < upperMain 65202+2612/10000 := by
  have hs := floor_lower 10000000000 65202 (by norm_num)
  rw [prefix_65202] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 67732 (by norm_num)
  rw [prefix_67732] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 67732 16 7 0 (11123315/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11123315/1000000) 3 7 0 (2409044/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 65202 15 7 (11085245/1000000) (11085246/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11085245/1000000) 3 7 (2405614/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 65202 67732 (26674105861/10000000000) (11123315/1000000) (2409044/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 65202 67732 (26708629557/10000000000) (11085245/1000000) (11085246/1000000) (2405614/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_67732_70450 : lowerMain 70450+2617/10000 < primeReciprocalSum 67732 ∧
    primeReciprocalSum 70450 < upperMain 67732+2612/10000 := by
  have hs := floor_lower 10000000000 67732 (by norm_num)
  rw [prefix_67732] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 70450 (by norm_num)
  rw [prefix_70450] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 70450 16 7 0 (11162659/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11162659/1000000) 3 7 0 (2412575/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 67732 16 7 (11123314/1000000) (11123315/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11123314/1000000) 3 7 (2409043/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 67732 70450 (26708561824/10000000000) (11162659/1000000) (2412575/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 67732 70450 (26742653247/10000000000) (11123314/1000000) (11123315/1000000) (2409043/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_70450_73140 : lowerMain 73140+2617/10000 < primeReciprocalSum 70450 ∧
    primeReciprocalSum 73140 < upperMain 70450+2612/10000 := by
  have hs := floor_lower 10000000000 70450 (by norm_num)
  rw [prefix_70450] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 73140 (by norm_num)
  rw [prefix_73140] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 73140 16 7 0 (11200131/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11200131/1000000) 3 7 0 (2415926/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 70450 16 7 (11162658/1000000) (11162659/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11162658/1000000) 3 7 (2412574/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 70450 73140 (26742582796/10000000000) (11200131/1000000) (2415926/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 70450 73140 (26777764153/10000000000) (11162658/1000000) (11162659/1000000) (2412574/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_73140_75966 : lowerMain 75966+2617/10000 < primeReciprocalSum 73140 ∧
    primeReciprocalSum 75966 < upperMain 73140+2612/10000 := by
  have hs := floor_lower 10000000000 73140 (by norm_num)
  rw [prefix_73140] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 75966 (by norm_num)
  rw [prefix_75966] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 75966 16 7 0 (11238042/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11238042/1000000) 3 7 0 (2419305/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 73140 16 7 (11200130/1000000) (11200131/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11200130/1000000) 3 7 (2415925/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 73140 75966 (26777691012/10000000000) (11238042/1000000) (2419305/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 73140 75966 (26810892554/10000000000) (11200130/1000000) (11200131/1000000) (2415925/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_75966_78892 : lowerMain 78892+2617/10000 < primeReciprocalSum 75966 ∧
    primeReciprocalSum 78892 < upperMain 75966+2612/10000 := by
  have hs := floor_lower 10000000000 75966 (by norm_num)
  rw [prefix_75966] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 78892 (by norm_num)
  rw [prefix_78892] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 78892 16 7 0 (11275836/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11275836/1000000) 3 7 0 (2422663/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 75966 16 7 (11238041/1000000) (11238042/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11238041/1000000) 3 7 (2419304/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 75966 78892 (26810816587/10000000000) (11275836/1000000) (2422663/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 75966 78892 (26844480192/10000000000) (11238041/1000000) (11238042/1000000) (2419304/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_78892_81898 : lowerMain 81898+2617/10000 < primeReciprocalSum 78892 ∧
    primeReciprocalSum 81898 < upperMain 78892+2612/10000 := by
  have hs := floor_lower 10000000000 78892 (by norm_num)
  rw [prefix_78892] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 81898 (by norm_num)
  rw [prefix_81898] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 81898 16 7 0 (11313230/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11313230/1000000) 3 7 0 (2425973/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 78892 16 7 (11275835/1000000) (11275836/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11275835/1000000) 3 7 (2422661/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 78892 81898 (26844401299/10000000000) (11313230/1000000) (2425973/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 78892 81898 (26877817621/10000000000) (11275835/1000000) (11275836/1000000) (2422661/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_81898_85036 : lowerMain 85036+2617/10000 < primeReciprocalSum 81898 ∧
    primeReciprocalSum 85036 < upperMain 81898+2612/10000 := by
  have hs := floor_lower 10000000000 81898 (by norm_num)
  rw [prefix_81898] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 85036 (by norm_num)
  rw [prefix_85036] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 85036 16 7 0 (11350830/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11350830/1000000) 3 7 0 (2429291/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 81898 16 7 (11313229/1000000) (11313230/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11313229/1000000) 3 7 (2425972/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 81898 85036 (26877735722/10000000000) (11350830/1000000) (2429291/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 81898 85036 (26910667865/10000000000) (11313229/1000000) (11313230/1000000) (2425972/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_85036_88336 : lowerMain 88336+2617/10000 < primeReciprocalSum 85036 ∧
    primeReciprocalSum 88336 < upperMain 85036+2612/10000 := by
  have hs := floor_lower 10000000000 85036 (by norm_num)
  rw [prefix_85036] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 88336 (by norm_num)
  rw [prefix_88336] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 88336 16 7 0 (11388904/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11388904/1000000) 3 7 0 (2432640/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 85036 16 7 (11350829/1000000) (11350830/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11350829/1000000) 3 7 (2429290/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 85036 88336 (26910582828/10000000000) (11388904/1000000) (2432640/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 85036 88336 (26943561767/10000000000) (11350829/1000000) (11350830/1000000) (2429290/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_88336_91752 : lowerMain 91752+2617/10000 < primeReciprocalSum 88336 ∧
    primeReciprocalSum 91752 < upperMain 88336+2612/10000 := by
  have hs := floor_lower 10000000000 88336 (by norm_num)
  rw [prefix_88336] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 91752 (by norm_num)
  rw [prefix_91752] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 91752 16 7 0 (11426845/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11426845/1000000) 3 7 0 (2435966/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 88336 16 7 (11388903/1000000) (11388904/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11388903/1000000) 3 7 (2432639/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 88336 91752 (26943473430/10000000000) (11426845/1000000) (2435966/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 88336 91752 (26976781835/10000000000) (11388903/1000000) (11388904/1000000) (2432639/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩
end RSMiddle
