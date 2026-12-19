/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Blocks02
import MiddleAnalysis
open Real Finset
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962Theorem5Finite.v1 (upperMain)
namespace RSMiddle
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

lemma endpoint_8218_8622 : lowerMain 8622+2617/10000 < primeReciprocalSum 8218 ∧
    primeReciprocalSum 8622 < upperMain 8218+2612/10000 := by
  have hs := floor_lower 10000000000 8218 (by norm_num)
  rw [prefix_8218] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 8622 (by norm_num)
  rw [prefix_8622] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 8622 13 7 0 (9062073/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9062073/1000000) 3 7 0 (2204098/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 8218 13 7 (9014082/1000000) (9014083/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9014082/1000000) 3 7 (2198788/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 8218 8622 (24610065983/10000000000) (9062073/1000000) (2204098/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 8218 8622 (24661265129/10000000000) (9014082/1000000) (9014083/1000000) (2198788/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_8622_9006 : lowerMain 9006+2617/10000 < primeReciprocalSum 8622 ∧
    primeReciprocalSum 9006 < upperMain 8622+2612/10000 := by
  have hs := floor_lower 10000000000 8622 (by norm_num)
  rw [prefix_8622] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 9006 (by norm_num)
  rw [prefix_9006] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 9006 13 7 0 (9105647/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9105647/1000000) 3 7 0 (2208895/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 8622 13 7 (9062072/1000000) (9062073/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9062072/1000000) 3 7 (2204097/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 8622 9006 (24661256506/10000000000) (9105647/1000000) (2208895/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 8622 9006 (24713563917/10000000000) (9062072/1000000) (9062073/1000000) (2204097/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_9006_9396 : lowerMain 9396+2617/10000 < primeReciprocalSum 9006 ∧
    primeReciprocalSum 9396 < upperMain 9006+2612/10000 := by
  have hs := floor_lower 10000000000 9006 (by norm_num)
  rw [prefix_9006] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 9396 (by norm_num)
  rw [prefix_9396] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 9396 13 7 0 (9148040/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9148040/1000000) 3 7 0 (2213540/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 9006 13 7 (9105646/1000000) (9105647/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9105646/1000000) 3 7 (2208894/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 9006 9396 (24713554910/10000000000) (9148040/1000000) (2213540/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 9006 9396 (24760331688/10000000000) (9105646/1000000) (9105647/1000000) (2208894/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_9396_9780 : lowerMain 9780+2617/10000 < primeReciprocalSum 9396 ∧
    primeReciprocalSum 9780 < upperMain 9396+2612/10000 := by
  have hs := floor_lower 10000000000 9396 (by norm_num)
  rw [prefix_9396] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 9780 (by norm_num)
  rw [prefix_9780] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 9780 13 7 0 (9188095/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9188095/1000000) 3 7 0 (2217909/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 9396 13 7 (9148039/1000000) (9148040/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9148039/1000000) 3 7 (2213539/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 9396 9780 (24760322291/10000000000) (9188095/1000000) (2217909/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 9396 9780 (24806295824/10000000000) (9148039/1000000) (9148040/1000000) (2213539/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_9780_10168 : lowerMain 10168+2617/10000 < primeReciprocalSum 9780 ∧
    primeReciprocalSum 10168 < upperMain 9780+2612/10000 := by
  have hs := floor_lower 10000000000 9780 (by norm_num)
  rw [prefix_9780] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 10168 (by norm_num)
  rw [prefix_10168] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 10168 13 7 0 (9227001/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9227001/1000000) 3 7 0 (2222135/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 9780 13 7 (9188094/1000000) (9188095/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9188094/1000000) 3 7 (2217908/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 9780 10168 (24806286043/10000000000) (9227001/1000000) (2222135/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 9780 10168 (24849435940/10000000000) (9188094/1000000) (9188095/1000000) (2217908/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_10168_10600 : lowerMain 10600+2617/10000 < primeReciprocalSum 10168 ∧
    primeReciprocalSum 10600 < upperMain 10168+2612/10000 := by
  have hs := floor_lower 10000000000 10168 (by norm_num)
  rw [prefix_10168] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 10600 (by norm_num)
  rw [prefix_10600] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 10600 13 7 0 (9268610/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9268610/1000000) 3 7 0 (2226634/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 10168 13 7 (9227000/1000000) (9227001/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9227000/1000000) 3 7 (2222133/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 10168 10600 (24849425771/10000000000) (9268610/1000000) (2226634/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 10168 10600 (24891868190/10000000000) (9227000/1000000) (9227001/1000000) (2222133/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_10600_11068 : lowerMain 11068+2617/10000 < primeReciprocalSum 10600 ∧
    primeReciprocalSum 11068 < upperMain 10600+2612/10000 := by
  have hs := floor_lower 10000000000 10600 (by norm_num)
  rw [prefix_10600] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 11068 (by norm_num)
  rw [prefix_11068] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 11068 13 7 0 (9311814/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9311814/1000000) 3 7 0 (2231284/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 10600 13 7 (9268609/1000000) (9268610/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9268609/1000000) 3 7 (2226633/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 10600 11068 (24891857589/10000000000) (9311814/1000000) (2231284/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 10600 11068 (24936242409/10000000000) (9268609/1000000) (9268610/1000000) (2226633/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_11068_11578 : lowerMain 11578+2617/10000 < primeReciprocalSum 11068 ∧
    primeReciprocalSum 11578 < upperMain 11068+2612/10000 := by
  have hs := floor_lower 10000000000 11068 (by norm_num)
  rw [prefix_11068] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 11578 (by norm_num)
  rw [prefix_11578] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 11578 13 7 0 (9356863/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9356863/1000000) 3 7 0 (2236111/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 11068 13 7 (9311813/1000000) (9311814/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9311813/1000000) 3 7 (2231283/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 11068 11578 (24936231340/10000000000) (9356863/1000000) (2236111/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 11068 11578 (24982244282/10000000000) (9311813/1000000) (9311814/1000000) (2231283/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_11578_12106 : lowerMain 12106+2617/10000 < primeReciprocalSum 11578 ∧
    primeReciprocalSum 12106 < upperMain 11578+2612/10000 := by
  have hs := floor_lower 10000000000 11578 (by norm_num)
  rw [prefix_11578] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 12106 (by norm_num)
  rw [prefix_12106] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 12106 13 7 0 (9401457/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9401457/1000000) 3 7 0 (2240865/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 11578 13 7 (9356862/1000000) (9356863/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9356862/1000000) 3 7 (2236109/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 11578 12106 (24982232703/10000000000) (9401457/1000000) (2240865/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 11578 12106 (25029532392/10000000000) (9356862/1000000) (9356863/1000000) (2236109/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_12106_12612 : lowerMain 12612+2617/10000 < primeReciprocalSum 12106 ∧
    primeReciprocalSum 12612 < upperMain 12106+2612/10000 := by
  have hs := floor_lower 10000000000 12106 (by norm_num)
  rw [prefix_12106] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 12612 (by norm_num)
  rw [prefix_12612] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 12612 13 7 0 (9442405/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9442405/1000000) 3 7 0 (2245211/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 12106 13 7 (9401456/1000000) (9401457/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9401456/1000000) 3 7 (2240864/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 12106 12612 (25029520285/10000000000) (9442405/1000000) (2245211/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 12106 12612 (25076444300/10000000000) (9401456/1000000) (9401457/1000000) (2240864/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_12612_13146 : lowerMain 13146+2617/10000 < primeReciprocalSum 12612 ∧
    primeReciprocalSum 13146 < upperMain 12612+2612/10000 := by
  have hs := floor_lower 10000000000 12612 (by norm_num)
  rw [prefix_12612] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 13146 (by norm_num)
  rw [prefix_13146] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 13146 13 7 0 (9483873/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9483873/1000000) 3 7 0 (2249593/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 12612 13 7 (9442404/1000000) (9442405/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9442404/1000000) 3 7 (2245210/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 12612 13146 (25076431687/10000000000) (9483873/1000000) (2249593/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 12612 13146 (25119950697/10000000000) (9442404/1000000) (9442405/1000000) (2245210/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_13146_13708 : lowerMain 13708+2617/10000 < primeReciprocalSum 13146 ∧
    primeReciprocalSum 13708 < upperMain 13146+2612/10000 := by
  have hs := floor_lower 10000000000 13146 (by norm_num)
  rw [prefix_13146] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 13708 (by norm_num)
  rw [prefix_13708] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 13708 13 7 0 (9525735/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9525735/1000000) 3 7 0 (2253998/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 13146 13 7 (9483872/1000000) (9483873/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9483872/1000000) 3 7 (2249592/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 13146 13708 (25119937550/10000000000) (9525735/1000000) (2253998/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 13146 13708 (25163169873/10000000000) (9483872/1000000) (9483873/1000000) (2249592/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_13708_14340 : lowerMain 14340+2617/10000 < primeReciprocalSum 13708 ∧
    primeReciprocalSum 14340 < upperMain 13708+2612/10000 := by
  have hs := floor_lower 10000000000 13708 (by norm_num)
  rw [prefix_13708] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 14340 (by norm_num)
  rw [prefix_14340] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 14340 13 7 0 (9570809/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9570809/1000000) 3 7 0 (2258718/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 13708 13 7 (9525734/1000000) (9525735/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9525734/1000000) 3 7 (2253996/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 13708 14340 (25163156164/10000000000) (9570809/1000000) (2258718/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 13708 14340 (25206760010/10000000000) (9525734/1000000) (9525735/1000000) (2253996/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_14340_14946 : lowerMain 14946+2617/10000 < primeReciprocalSum 14340 ∧
    primeReciprocalSum 14946 < upperMain 14340+2612/10000 := by
  have hs := floor_lower 10000000000 14340 (by norm_num)
  rw [prefix_14340] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 14946 (by norm_num)
  rw [prefix_14946] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 14946 13 7 0 (9612200/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9612200/1000000) 3 7 0 (2263034/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 14340 13 7 (9570808/1000000) (9570809/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9570808/1000000) 3 7 (2258717/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 14340 14946 (25206745669/10000000000) (9612200/1000000) (2263034/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 14340 14946 (25253202801/10000000000) (9570808/1000000) (9570809/1000000) (2258717/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_14946_15558 : lowerMain 15558+2617/10000 < primeReciprocalSum 14946 ∧
    primeReciprocalSum 15558 < upperMain 14946+2612/10000 := by
  have hs := floor_lower 10000000000 14946 (by norm_num)
  rw [prefix_14946] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 15558 (by norm_num)
  rw [prefix_15558] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 15558 13 7 0 (9652331/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9652331/1000000) 3 7 0 (2267200/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 14946 13 7 (9612198/1000000) (9612200/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9612198/1000000) 3 7 (2263032/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 14946 15558 (25253187854/10000000000) (9652331/1000000) (2267200/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 14946 15558 (25295819695/10000000000) (9612198/1000000) (9612200/1000000) (2263032/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_15558_16186 : lowerMain 16186+2617/10000 < primeReciprocalSum 15558 ∧
    primeReciprocalSum 16186 < upperMain 15558+2612/10000 := by
  have hs := floor_lower 10000000000 15558 (by norm_num)
  rw [prefix_15558] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 16186 (by norm_num)
  rw [prefix_16186] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 16186 13 7 0 (9691903/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9691903/1000000) 3 7 0 (2271291/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 15558 13 7 (9652330/1000000) (9652331/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9652330/1000000) 3 7 (2267199/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 15558 16186 (25295804136/10000000000) (9691903/1000000) (2271291/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 15558 16186 (25337456751/10000000000) (9652330/1000000) (9652331/1000000) (2267199/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_16186_16888 : lowerMain 16888+2617/10000 < primeReciprocalSum 16186 ∧
    primeReciprocalSum 16888 < upperMain 16186+2612/10000 := by
  have hs := floor_lower 10000000000 16186 (by norm_num)
  rw [prefix_16186] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 16888 (by norm_num)
  rw [prefix_16888] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 16888 14 7 0 (9734359/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9734359/1000000) 3 7 0 (2275662/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 16186 13 7 (9691901/1000000) (9691903/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9691901/1000000) 3 7 (2271290/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 16186 16888 (25337440564/10000000000) (9734359/1000000) (2275662/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 16186 16888 (25378002144/10000000000) (9691901/1000000) (9691903/1000000) (2271290/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_16888_17580 : lowerMain 17580+2617/10000 < primeReciprocalSum 16888 ∧
    primeReciprocalSum 17580 < upperMain 16888+2612/10000 := by
  have hs := floor_lower 10000000000 16888 (by norm_num)
  rw [prefix_16888] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 17580 (by norm_num)
  rw [prefix_17580] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 17580 14 7 0 (9774518/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9774518/1000000) 3 7 0 (2279779/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 16888 14 7 (9734358/1000000) (9734359/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9734358/1000000) 3 7 (2275661/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 16888 17580 (25377985255/10000000000) (9774518/1000000) (2279779/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 16888 17580 (25420943116/10000000000) (9734358/1000000) (9734359/1000000) (2275661/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_17580_18286 : lowerMain 18286+2617/10000 < primeReciprocalSum 17580 ∧
    primeReciprocalSum 18286 < upperMain 17580+2612/10000 := by
  have hs := floor_lower 10000000000 17580 (by norm_num)
  rw [prefix_17580] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 18286 (by norm_num)
  rw [prefix_18286] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 18286 14 7 0 (9813892/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9813892/1000000) 3 7 0 (2283799/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 17580 14 7 (9774517/1000000) (9774518/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9774517/1000000) 3 7 (2279778/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 17580 18286 (25420925535/10000000000) (9813892/1000000) (2283799/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 17580 18286 (25461630587/10000000000) (9774517/1000000) (9774518/1000000) (2279778/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_18286_19086 : lowerMain 19086+2617/10000 < primeReciprocalSum 18286 ∧
    primeReciprocalSum 19086 < upperMain 18286+2612/10000 := by
  have hs := floor_lower 10000000000 18286 (by norm_num)
  rw [prefix_18286] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 19086 (by norm_num)
  rw [prefix_19086] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 19086 14 7 0 (9856711/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9856711/1000000) 3 7 0 (2288153/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 18286 14 7 (9813891/1000000) (9813892/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9813891/1000000) 3 7 (2283798/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 18286 19086 (25461612300/10000000000) (9856711/1000000) (2288153/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 18286 19086 (25501286209/10000000000) (9813891/1000000) (9813892/1000000) (2283798/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩
end RSMiddle
