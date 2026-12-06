/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Blocks05
import MiddleAnalysis
open Real Finset
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962Theorem5Finite.v1 (upperMain)
namespace RSMiddle
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

lemma endpoint_19086_19936 : lowerMain 19936+2617/10000 < primeReciprocalSum 19086 ∧
    primeReciprocalSum 19936 < upperMain 19086+2612/10000 := by
  have hs := floor_lower 10000000000 19086 (by norm_num)
  rw [prefix_19086] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 19936 (by norm_num)
  rw [prefix_19936] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 19936 14 7 0 (9900283/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9900283/1000000) 3 7 0 (2292564/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 19086 14 7 (9856710/1000000) (9856711/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9856710/1000000) 3 7 (2288152/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 19086 19936 (25501267122/10000000000) (9900283/1000000) (2292564/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 19086 19936 (25544854703/10000000000) (9856710/1000000) (9856711/1000000) (2288152/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_19936_20788 : lowerMain 20788+2617/10000 < primeReciprocalSum 19936 ∧
    primeReciprocalSum 20788 < upperMain 19936+2612/10000 := by
  have hs := floor_lower 10000000000 19936 (by norm_num)
  rw [prefix_19936] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 20788 (by norm_num)
  rw [prefix_20788] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 20788 14 7 0 (9942132/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9942132/1000000) 3 7 0 (2296782/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 19936 14 7 (9900282/1000000) (9900283/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9900282/1000000) 3 7 (2292563/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 19936 20788 (25544834766/10000000000) (9942132/1000000) (2296782/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 19936 20788 (25588118192/10000000000) (9900282/1000000) (9900283/1000000) (2292563/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_20788_21648 : lowerMain 21648+2617/10000 < primeReciprocalSum 20788 ∧
    primeReciprocalSum 21648 < upperMain 20788+2612/10000 := by
  have hs := floor_lower 10000000000 20788 (by norm_num)
  rw [prefix_20788] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 21648 (by norm_num)
  rw [prefix_21648] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 21648 14 7 0 (9982669/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (9982669/1000000) 3 7 0 (2300851/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 20788 14 7 (9942131/1000000) (9942132/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9942131/1000000) 3 7 (2296781/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 20788 21648 (25588097403/10000000000) (9982669/1000000) (2300851/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 20788 21648 (25630036070/10000000000) (9942131/1000000) (9942132/1000000) (2296781/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_21648_22542 : lowerMain 22542+2617/10000 < primeReciprocalSum 21648 ∧
    primeReciprocalSum 22542 < upperMain 21648+2612/10000 := by
  have hs := floor_lower 10000000000 21648 (by norm_num)
  rw [prefix_21648] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 22542 (by norm_num)
  rw [prefix_22542] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 22542 14 7 0 (10023136/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10023136/1000000) 3 7 0 (2304897/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 21648 14 7 (9982668/1000000) (9982669/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (9982668/1000000) 3 7 (2300850/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 21648 22542 (25630014421/10000000000) (10023136/1000000) (2304897/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 21648 22542 (25670339043/10000000000) (9982668/1000000) (9982669/1000000) (2300850/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_22542_23472 : lowerMain 23472+2617/10000 < primeReciprocalSum 22542 ∧
    primeReciprocalSum 23472 < upperMain 22542+2612/10000 := by
  have hs := floor_lower 10000000000 22542 (by norm_num)
  rw [prefix_22542] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 23472 (by norm_num)
  rw [prefix_23472] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 23472 14 7 0 (10063564/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10063564/1000000) 3 7 0 (2308922/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 22542 14 7 (10023135/1000000) (10023136/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10023135/1000000) 3 7 (2304895/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 22542 23472 (25670316500/10000000000) (10063564/1000000) (2308922/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 22542 23472 (25710371961/10000000000) (10023135/1000000) (10023136/1000000) (2304895/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_23472_24378 : lowerMain 24378+2617/10000 < primeReciprocalSum 23472 ∧
    primeReciprocalSum 24378 < upperMain 23472+2612/10000 := by
  have hs := floor_lower 10000000000 23472 (by norm_num)
  rw [prefix_23472] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 24378 (by norm_num)
  rw [prefix_24378] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 24378 14 7 0 (10101437/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10101437/1000000) 3 7 0 (2312678/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 23472 14 7 (10063563/1000000) (10063564/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10063563/1000000) 3 7 (2308921/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 23472 24378 (25710348488/10000000000) (10101437/1000000) (2312678/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 23472 24378 (25750117899/10000000000) (10063563/1000000) (10063564/1000000) (2308921/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_24378_25390 : lowerMain 25390+2617/10000 < primeReciprocalSum 24378 ∧
    primeReciprocalSum 25390 < upperMain 24378+2612/10000 := by
  have hs := floor_lower 10000000000 24378 (by norm_num)
  rw [prefix_24378] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 25390 (by norm_num)
  rw [prefix_25390] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 25390 14 7 0 (10142111/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10142111/1000000) 3 7 0 (2316697/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 24378 14 7 (10101436/1000000) (10101437/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10101436/1000000) 3 7 (2312677/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 24378 25390 (25750093520/10000000000) (10142111/1000000) (2316697/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 24378 25390 (25787480083/10000000000) (10101436/1000000) (10101437/1000000) (2312677/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_25390_26422 : lowerMain 26422+2617/10000 < primeReciprocalSum 25390 ∧
    primeReciprocalSum 26422 < upperMain 25390+2612/10000 := by
  have hs := floor_lower 10000000000 25390 (by norm_num)
  rw [prefix_25390] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 26422 (by norm_num)
  rw [prefix_26422] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 26422 14 7 0 (10181953/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10181953/1000000) 3 7 0 (2320617/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 25390 14 7 (10142110/1000000) (10142111/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10142110/1000000) 3 7 (2316696/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 25390 26422 (25787454692/10000000000) (10181953/1000000) (2320617/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 25390 26422 (25827237937/10000000000) (10142110/1000000) (10142111/1000000) (2316696/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_26422_27538 : lowerMain 27538+2617/10000 < primeReciprocalSum 26422 ∧
    primeReciprocalSum 27538 < upperMain 26422+2612/10000 := by
  have hs := floor_lower 10000000000 26422 (by norm_num)
  rw [prefix_26422] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 27538 (by norm_num)
  rw [prefix_27538] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 27538 14 7 0 (10223323/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10223323/1000000) 3 7 0 (2324672/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 26422 14 7 (10181952/1000000) (10181953/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10181952/1000000) 3 7 (2320616/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 26422 27538 (25827211514/10000000000) (10223323/1000000) (2324672/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 26422 27538 (25866192200/10000000000) (10181952/1000000) (10181953/1000000) (2320616/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_27538_28656 : lowerMain 28656+2617/10000 < primeReciprocalSum 27538 ∧
    primeReciprocalSum 28656 < upperMain 27538+2612/10000 := by
  have hs := floor_lower 10000000000 27538 (by norm_num)
  rw [prefix_27538] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 28656 (by norm_num)
  rw [prefix_28656] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 28656 14 7 0 (10263119/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10263119/1000000) 3 7 0 (2328557/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 27538 14 7 (10223322/1000000) (10223323/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10223322/1000000) 3 7 (2324671/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 27538 28656 (25866164661/10000000000) (10263119/1000000) (2328557/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 27538 28656 (25906400755/10000000000) (10223322/1000000) (10223323/1000000) (2324671/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_28656_29850 : lowerMain 29850+2617/10000 < primeReciprocalSum 28656 ∧
    primeReciprocalSum 29850 < upperMain 28656+2612/10000 := by
  have hs := floor_lower 10000000000 28656 (by norm_num)
  rw [prefix_28656] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 29850 (by norm_num)
  rw [prefix_29850] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 29850 14 7 0 (10303941/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10303941/1000000) 3 7 0 (2332527/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 28656 14 7 (10263118/1000000) (10263119/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10263118/1000000) 3 7 (2328556/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 28656 29850 (25906372098/10000000000) (10303941/1000000) (2332527/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 28656 29850 (25944731573/10000000000) (10263118/1000000) (10263119/1000000) (2328556/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_29850_31138 : lowerMain 31138+2617/10000 < primeReciprocalSum 29850 ∧
    primeReciprocalSum 31138 < upperMain 29850+2612/10000 := by
  have hs := floor_lower 10000000000 29850 (by norm_num)
  rw [prefix_29850] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 31138 (by norm_num)
  rw [prefix_31138] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 31138 14 7 0 (10346185/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10346185/1000000) 3 7 0 (2336618/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 29850 14 7 (10303940/1000000) (10303941/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10303940/1000000) 3 7 (2332526/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 29850 31138 (25944701722/10000000000) (10346185/1000000) (2336618/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 29850 31138 (25984096112/10000000000) (10303940/1000000) (10303941/1000000) (2332526/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_31138_32440 : lowerMain 32440+2617/10000 < primeReciprocalSum 31138 ∧
    primeReciprocalSum 32440 < upperMain 31138+2612/10000 := by
  have hs := floor_lower 10000000000 31138 (by norm_num)
  rw [prefix_31138] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 32440 (by norm_num)
  rw [prefix_32440] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 32440 14 7 0 (10387148/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10387148/1000000) 3 7 0 (2340570/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 31138 14 7 (10346184/1000000) (10346185/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10346184/1000000) 3 7 (2336617/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 31138 32440 (25984064973/10000000000) (10387148/1000000) (2340570/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 31138 32440 (26024684096/10000000000) (10346184/1000000) (10346185/1000000) (2336617/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_32440_33720 : lowerMain 33720+2617/10000 < primeReciprocalSum 32440 ∧
    primeReciprocalSum 33720 < upperMain 32440+2612/10000 := by
  have hs := floor_lower 10000000000 32440 (by norm_num)
  rw [prefix_32440] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 33720 (by norm_num)
  rw [prefix_33720] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 33720 15 7 0 (10425847/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10425847/1000000) 3 7 0 (2344289/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 32440 14 7 (10387147/1000000) (10387148/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10387147/1000000) 3 7 (2340569/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 32440 33720 (26024651655/10000000000) (10425847/1000000) (2344289/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 32440 33720 (26063682111/10000000000) (10387147/1000000) (10387148/1000000) (2340569/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_33720_35068 : lowerMain 35068+2617/10000 < primeReciprocalSum 33720 ∧
    primeReciprocalSum 35068 < upperMain 33720+2612/10000 := by
  have hs := floor_lower 10000000000 33720 (by norm_num)
  rw [prefix_33720] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 35068 (by norm_num)
  rw [prefix_35068] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 35068 15 7 0 (10465045/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10465045/1000000) 3 7 0 (2348041/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 33720 15 7 (10425846/1000000) (10425847/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10425846/1000000) 3 7 (2344287/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 33720 35068 (26063648390/10000000000) (10465045/1000000) (2348041/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 33720 35068 (26100630499/10000000000) (10425846/1000000) (10425847/1000000) (2344287/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_35068_36522 : lowerMain 36522+2617/10000 < primeReciprocalSum 35068 ∧
    primeReciprocalSum 36522 < upperMain 35068+2612/10000 := by
  have hs := floor_lower 10000000000 35068 (by norm_num)
  rw [prefix_35068] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 36522 (by norm_num)
  rw [prefix_36522] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 36522 15 7 0 (10505671/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10505671/1000000) 3 7 0 (2351916/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 35068 15 7 (10465044/1000000) (10465045/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10465044/1000000) 3 7 (2348040/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 35068 36522 (26100595430/10000000000) (10505671/1000000) (2351916/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 35068 36522 (26137812381/10000000000) (10465044/1000000) (10465045/1000000) (2348040/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_36522_37986 : lowerMain 37986+2617/10000 < primeReciprocalSum 36522 ∧
    primeReciprocalSum 37986 < upperMain 36522+2612/10000 := by
  have hs := floor_lower 10000000000 36522 (by norm_num)
  rw [prefix_36522] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 37986 (by norm_num)
  rw [prefix_37986] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 37986 15 7 0 (10544973/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10544973/1000000) 3 7 0 (2355650/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 36522 15 7 (10505670/1000000) (10505671/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10505670/1000000) 3 7 (2351915/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 36522 37986 (26137775858/10000000000) (10544973/1000000) (2355650/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 36522 37986 (26176249549/10000000000) (10505670/1000000) (10505671/1000000) (2351915/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_37986_39508 : lowerMain 39508+2617/10000 < primeReciprocalSum 37986 ∧
    primeReciprocalSum 39508 < upperMain 37986+2612/10000 := by
  have hs := floor_lower 10000000000 37986 (by norm_num)
  rw [prefix_37986] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 39508 (by norm_num)
  rw [prefix_39508] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 39508 15 7 0 (10584259/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10584259/1000000) 3 7 0 (2359368/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 37986 15 7 (10544972/1000000) (10544973/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10544972/1000000) 3 7 (2355649/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 37986 39508 (26176211562/10000000000) (10584259/1000000) (2359368/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 37986 39508 (26213150794/10000000000) (10544972/1000000) (10544973/1000000) (2355649/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_39508_41148 : lowerMain 41148+2617/10000 < primeReciprocalSum 39508 ∧
    primeReciprocalSum 41148 < upperMain 39508+2612/10000 := by
  have hs := floor_lower 10000000000 39508 (by norm_num)
  rw [prefix_39508] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 41148 (by norm_num)
  rw [prefix_41148] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 41148 15 7 0 (10624931/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10624931/1000000) 3 7 0 (2363204/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 39508 15 7 (10584258/1000000) (10584259/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10584258/1000000) 3 7 (2359367/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 39508 41148 (26213111285/10000000000) (10624931/1000000) (2363204/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 39508 41148 (26250108478/10000000000) (10584258/1000000) (10584259/1000000) (2359367/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_41148_42702 : lowerMain 42702+2617/10000 < primeReciprocalSum 41148 ∧
    primeReciprocalSum 42702 < upperMain 41148+2612/10000 := by
  have hs := floor_lower 10000000000 41148 (by norm_num)
  rw [prefix_41148] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 42702 (by norm_num)
  rw [prefix_42702] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 42702 15 7 0 (10662002/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (10662002/1000000) 3 7 0 (2366687/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 41148 15 7 (10624930/1000000) (10624931/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (10624930/1000000) 3 7 (2363203/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 41148 42702 (26250067329/10000000000) (10662002/1000000) (2366687/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 41148 42702 (26288035834/10000000000) (10624930/1000000) (10624931/1000000) (2363203/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩
end RSMiddle
