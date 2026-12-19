/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Blocks01
import MiddleAnalysis
open Real Finset
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962Theorem5Finite.v1 (upperMain)
namespace RSMiddle
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

lemma endpoint_3490_3636 : lowerMain 3636+2617/10000 < primeReciprocalSum 3490 ∧
    primeReciprocalSum 3636 < upperMain 3490+2612/10000 := by
  have hs := floor_lower 10000000000 3490 (by norm_num)
  rw [prefix_3490] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 3636 (by norm_num)
  rw [prefix_3636] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 3636 11 7 0 (8198640/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8198640/1000000) 3 7 0 (2103969/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 3490 11 7 (8157657/1000000) (8157658/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8157657/1000000) 3 7 (2098956/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 3490 3636 (23616490574/10000000000) (8198640/1000000) (2103969/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 3490 3636 (23675483818/10000000000) (8157657/1000000) (8157658/1000000) (2098956/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_3636_3792 : lowerMain 3792+2617/10000 < primeReciprocalSum 3636 ∧
    primeReciprocalSum 3792 < upperMain 3636+2612/10000 := by
  have hs := floor_lower 10000000000 3636 (by norm_num)
  rw [prefix_3636] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 3792 (by norm_num)
  rw [prefix_3792] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 3792 11 7 0 (8240649/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8240649/1000000) 3 7 0 (2109080/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 3636 11 7 (8198639/1000000) (8198640/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8198639/1000000) 3 7 (2103968/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 3636 3792 (23675480181/10000000000) (8240649/1000000) (2109080/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 3636 3792 (23724028265/10000000000) (8198639/1000000) (8198640/1000000) (2103968/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_3792_3942 : lowerMain 3942+2617/10000 < primeReciprocalSum 3792 ∧
    primeReciprocalSum 3942 < upperMain 3792+2612/10000 := by
  have hs := floor_lower 10000000000 3792 (by norm_num)
  rw [prefix_3792] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 3942 (by norm_num)
  rw [prefix_3942] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 3942 11 7 0 (8279444/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8279444/1000000) 3 7 0 (2113776/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 3792 11 7 (8240648/1000000) (8240649/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8240648/1000000) 3 7 (2109078/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 3792 3942 (23724024472/10000000000) (8279444/1000000) (2113776/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 3792 3942 (23775736483/10000000000) (8240648/1000000) (8240649/1000000) (2109078/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_3942_4098 : lowerMain 4098+2617/10000 < primeReciprocalSum 3942 ∧
    primeReciprocalSum 4098 < upperMain 3942+2612/10000 := by
  have hs := floor_lower 10000000000 3942 (by norm_num)
  rw [prefix_3942] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 4098 (by norm_num)
  rw [prefix_4098] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 4098 12 7 0 (8318255/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8318255/1000000) 3 7 0 (2118453/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 3942 11 7 (8279443/1000000) (8279444/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8279443/1000000) 3 7 (2113775/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 3942 4098 (23775732540/10000000000) (8318255/1000000) (2118453/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 3942 4098 (23820474936/10000000000) (8279443/1000000) (8279444/1000000) (2113775/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_4098_4260 : lowerMain 4260+2617/10000 < primeReciprocalSum 4098 ∧
    primeReciprocalSum 4260 < upperMain 4098+2612/10000 := by
  have hs := floor_lower 10000000000 4098 (by norm_num)
  rw [prefix_4098] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 4260 (by norm_num)
  rw [prefix_4260] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 4260 12 7 0 (8357025/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8357025/1000000) 3 7 0 (2123103/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 4098 12 7 (8318254/1000000) (8318255/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8318254/1000000) 3 7 (2118452/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 4098 4260 (23820470837/10000000000) (8357025/1000000) (2123103/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 4098 4260 (23868278568/10000000000) (8318254/1000000) (8318255/1000000) (2118452/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_4260_4450 : lowerMain 4450+2617/10000 < primeReciprocalSum 4260 ∧
    primeReciprocalSum 4450 < upperMain 4260+2612/10000 := by
  have hs := floor_lower 10000000000 4260 (by norm_num)
  rw [prefix_4260] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 4450 (by norm_num)
  rw [prefix_4450] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 4450 12 7 0 (8400660/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8400660/1000000) 3 7 0 (2128311/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 4260 12 7 (8357024/1000000) (8357025/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8357024/1000000) 3 7 (2123102/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 4260 4450 (23868274307/10000000000) (8400660/1000000) (2128311/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 4260 4450 (23914238658/10000000000) (8357024/1000000) (8357025/1000000) (2123102/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_4450_4648 : lowerMain 4648+2617/10000 < primeReciprocalSum 4450 ∧
    primeReciprocalSum 4648 < upperMain 4450+2612/10000 := by
  have hs := floor_lower 10000000000 4450 (by norm_num)
  rw [prefix_4450] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 4648 (by norm_num)
  rw [prefix_4648] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 4648 12 7 0 (8444193/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8444193/1000000) 3 7 0 (2133479/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 4450 12 7 (8400659/1000000) (8400660/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8400659/1000000) 3 7 (2128310/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 4450 4648 (23914234207/10000000000) (8444193/1000000) (2133479/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 4450 4648 (23964847722/10000000000) (8400659/1000000) (8400660/1000000) (2128310/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_4648_4870 : lowerMain 4870+2617/10000 < primeReciprocalSum 4648 ∧
    primeReciprocalSum 4870 < upperMain 4648+2612/10000 := by
  have hs := floor_lower 10000000000 4648 (by norm_num)
  rw [prefix_4648] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 4870 (by norm_num)
  rw [prefix_4870] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 4870 12 7 0 (8490850/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8490850/1000000) 3 7 0 (2138990/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 4648 12 7 (8444192/1000000) (8444193/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8444192/1000000) 3 7 (2133478/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 4648 4870 (23964843073/10000000000) (8490850/1000000) (2138990/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 4648 4870 (24015446825/10000000000) (8444192/1000000) (8444193/1000000) (2133478/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_4870_5080 : lowerMain 5080+2617/10000 < primeReciprocalSum 4870 ∧
    primeReciprocalSum 5080 < upperMain 4870+2612/10000 := by
  have hs := floor_lower 10000000000 4870 (by norm_num)
  rw [prefix_4870] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 5080 (by norm_num)
  rw [prefix_5080] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 5080 12 7 0 (8533067/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8533067/1000000) 3 7 0 (2143949/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 4870 12 7 (8490849/1000000) (8490850/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8490849/1000000) 3 7 (2138988/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 4870 5080 (24015441954/10000000000) (8533067/1000000) (2143949/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 4870 5080 (24069775294/10000000000) (8490849/1000000) (8490850/1000000) (2138988/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_5080_5322 : lowerMain 5322+2617/10000 < primeReciprocalSum 5080 ∧
    primeReciprocalSum 5322 < upperMain 5080+2612/10000 := by
  have hs := floor_lower 10000000000 5080 (by norm_num)
  rw [prefix_5080] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 5322 (by norm_num)
  rw [prefix_5322] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 5322 12 7 0 (8579605/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8579605/1000000) 3 7 0 (2149388/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 5080 12 7 (8533066/1000000) (8533067/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8533066/1000000) 3 7 (2143948/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 5080 5322 (24069770213/10000000000) (8579605/1000000) (2149388/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 5080 5322 (24119840649/10000000000) (8533066/1000000) (8533067/1000000) (2143948/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_5322_5562 : lowerMain 5562+2617/10000 < primeReciprocalSum 5322 ∧
    primeReciprocalSum 5562 < upperMain 5322+2612/10000 := by
  have hs := floor_lower 10000000000 5322 (by norm_num)
  rw [prefix_5322] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 5562 (by norm_num)
  rw [prefix_5562] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 5562 12 7 0 (8623714/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8623714/1000000) 3 7 0 (2154516/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 5322 12 7 (8579604/1000000) (8579605/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8579604/1000000) 3 7 (2149387/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 5322 5562 (24119835326/10000000000) (8623714/1000000) (2154516/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 5322 5562 (24173127450/10000000000) (8579604/1000000) (8579605/1000000) (2149387/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_5562_5812 : lowerMain 5812+2617/10000 < primeReciprocalSum 5562 ∧
    primeReciprocalSum 5812 < upperMain 5562+2612/10000 := by
  have hs := floor_lower 10000000000 5562 (by norm_num)
  rw [prefix_5562] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 5812 (by norm_num)
  rw [prefix_5812] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 5812 12 7 0 (8667681/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8667681/1000000) 3 7 0 (2159602/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 5562 12 7 (8623713/1000000) (8623714/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8623713/1000000) 3 7 (2154515/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 5562 5812 (24173121887/10000000000) (8667681/1000000) (2159602/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 5562 5812 (24224154558/10000000000) (8623713/1000000) (8623714/1000000) (2154515/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_5812_6072 : lowerMain 6072+2617/10000 < primeReciprocalSum 5812 ∧
    primeReciprocalSum 6072 < upperMain 5812+2612/10000 := by
  have hs := floor_lower 10000000000 5812 (by norm_num)
  rw [prefix_5812] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 6072 (by norm_num)
  rw [prefix_6072] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 6072 12 7 0 (8711444/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8711444/1000000) 3 7 0 (2164638/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 5812 12 7 (8667680/1000000) (8667681/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8667680/1000000) 3 7 (2159601/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 5812 6072 (24224148745/10000000000) (8711444/1000000) (2164638/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 5812 6072 (24273098770/10000000000) (8667680/1000000) (8667681/1000000) (2159601/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_6072_6322 : lowerMain 6322+2617/10000 < primeReciprocalSum 6072 ∧
    primeReciprocalSum 6322 < upperMain 6072+2612/10000 := by
  have hs := floor_lower 10000000000 6072 (by norm_num)
  rw [prefix_6072] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 6322 (by norm_num)
  rw [prefix_6322] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 6322 12 7 0 (8751791/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8751791/1000000) 3 7 0 (2169259/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 6072 12 7 (8711443/1000000) (8711444/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8711443/1000000) 3 7 (2164637/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 6072 6322 (24273092697/10000000000) (8751791/1000000) (2169259/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 6072 6322 (24323122796/10000000000) (8711443/1000000) (8711444/1000000) (2164637/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_6322_6598 : lowerMain 6598+2617/10000 < primeReciprocalSum 6322 ∧
    primeReciprocalSum 6598 < upperMain 6322+2612/10000 := by
  have hs := floor_lower 10000000000 6322 (by norm_num)
  rw [prefix_6322] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 6598 (by norm_num)
  rw [prefix_6598] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 6598 12 7 0 (8794522/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8794522/1000000) 3 7 0 (2174130/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 6322 12 7 (8751790/1000000) (8751791/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8751790/1000000) 3 7 (2169258/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 6322 6598 (24323116473/10000000000) (8794522/1000000) (2174130/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 6322 6598 (24369634931/10000000000) (8751790/1000000) (8751791/1000000) (2169258/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_6598_6870 : lowerMain 6870+2617/10000 < primeReciprocalSum 6598 ∧
    primeReciprocalSum 6870 < upperMain 6598+2612/10000 := by
  have hs := floor_lower 10000000000 6598 (by norm_num)
  rw [prefix_6598] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 6870 (by norm_num)
  rw [prefix_6870] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 6870 12 7 0 (8834920/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8834920/1000000) 3 7 0 (2178713/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 6598 12 7 (8794521/1000000) (8794522/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8794521/1000000) 3 7 (2174128/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 6598 6870 (24369628332/10000000000) (8834920/1000000) (2178713/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 6598 6870 (24417119061/10000000000) (8794521/1000000) (8794522/1000000) (2174128/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_6870_7176 : lowerMain 7176+2617/10000 < primeReciprocalSum 6870 ∧
    primeReciprocalSum 7176 < upperMain 6870+2612/10000 := by
  have hs := floor_lower 10000000000 6870 (by norm_num)
  rw [prefix_6870] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 7176 (by norm_num)
  rw [prefix_7176] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 7176 12 7 0 (8878498/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8878498/1000000) 3 7 0 (2183633/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 6870 12 7 (8834919/1000000) (8834920/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8834919/1000000) 3 7 (2178711/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 6870 7176 (24417112190/10000000000) (8878498/1000000) (2183633/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 6870 7176 (24462771217/10000000000) (8834919/1000000) (8834920/1000000) (2178711/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_7176_7516 : lowerMain 7516+2617/10000 < primeReciprocalSum 7176 ∧
    primeReciprocalSum 7516 < upperMain 7176+2612/10000 := by
  have hs := floor_lower 10000000000 7176 (by norm_num)
  rw [prefix_7176] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 7516 (by norm_num)
  rw [prefix_7516] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 7516 12 7 0 (8924790/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8924790/1000000) 3 7 0 (2188833/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 7176 12 7 (8878497/1000000) (8878498/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8878497/1000000) 3 7 (2183632/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 7176 7516 (24462764040/10000000000) (8924790/1000000) (2188833/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 7176 7516 (24510478926/10000000000) (8878497/1000000) (8878498/1000000) (2183632/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_7516_7852 : lowerMain 7852+2617/10000 < primeReciprocalSum 7516 ∧
    primeReciprocalSum 7852 < upperMain 7516+2612/10000 := by
  have hs := floor_lower 10000000000 7516 (by norm_num)
  rw [prefix_7516] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 7852 (by norm_num)
  rw [prefix_7852] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 7852 12 7 0 (8968524/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8968524/1000000) 3 7 0 (2193722/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 7516 12 7 (8924789/1000000) (8924790/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8924789/1000000) 3 7 (2188832/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 7516 7852 (24510471409/10000000000) (8968524/1000000) (2193722/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 7516 7852 (24562705023/10000000000) (8924789/1000000) (8924790/1000000) (2188832/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_7852_8218 : lowerMain 8218+2617/10000 < primeReciprocalSum 7852 ∧
    primeReciprocalSum 8218 < upperMain 7852+2612/10000 := by
  have hs := floor_lower 10000000000 7852 (by norm_num)
  rw [prefix_7852] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 8218 (by norm_num)
  rw [prefix_8218] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 8218 13 7 0 (9014083/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9014083/1000000) 3 7 0 (2198789/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 7852 12 7 (8968523/1000000) (8968524/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8968523/1000000) 3 7 (2193721/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 7852 8218 (24562697170/10000000000) (9014083/1000000) (2198789/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 7852 8218 (24610074202/10000000000) (8968523/1000000) (8968524/1000000) (2193721/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩
end RSMiddle
