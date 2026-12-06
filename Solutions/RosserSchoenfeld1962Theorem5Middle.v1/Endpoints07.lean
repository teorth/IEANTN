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

lemma endpoint_91752_95152 : lowerMain 95152+2617/10000 < primeReciprocalSum 91752 ∧
    primeReciprocalSum 95152 < upperMain 91752+2612/10000 := by
  have hs := floor_lower 10000000000 91752 (by norm_num)
  rw [prefix_91752] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 95152 (by norm_num)
  rw [prefix_95152] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 95152 16 7 0 (11463231/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11463231/1000000) 3 7 0 (2439145/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 91752 16 7 (11426844/1000000) (11426845/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11426844/1000000) 3 7 (2435965/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 91752 95152 (26976690082/10000000000) (11463231/1000000) (2439145/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 91752 95152 (27009755822/10000000000) (11426844/1000000) (11426845/1000000) (2435965/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_95152_98730 : lowerMain 98730+2617/10000 < primeReciprocalSum 95152 ∧
    primeReciprocalSum 98730 < upperMain 95152+2612/10000 := by
  have hs := floor_lower 10000000000 95152 (by norm_num)
  rw [prefix_95152] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 98730 (by norm_num)
  rw [prefix_98730] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 98730 16 7 0 (11500145/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11500145/1000000) 3 7 0 (2442360/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 95152 16 7 (11463230/1000000) (11463231/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11463230/1000000) 3 7 (2439144/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 95152 98730 (27009660669/10000000000) (11500145/1000000) (2442360/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 95152 98730 (27041341558/10000000000) (11463230/1000000) (11463231/1000000) (2439144/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_98730_100000 : lowerMain 100000+2617/10000 < primeReciprocalSum 98730 ∧
    primeReciprocalSum 100000 < upperMain 98730+2612/10000 := by
  have hs := floor_lower 10000000000 98730 (by norm_num)
  rw [prefix_98730] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 100000 (by norm_num)
  rw [prefix_100000] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 100000 16 7 0 (11512926/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (11512926/1000000) 3 7 0 (2443471/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 98730 16 7 (11500144/1000000) (11500145/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (11500144/1000000) 3 7 (2442359/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 98730 100000 (27041242827/10000000000) (11512926/1000000) (2443471/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 98730 100000 (27052817030/10000000000) (11500144/1000000) (11500145/1000000) (2442359/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩
end RSMiddle
