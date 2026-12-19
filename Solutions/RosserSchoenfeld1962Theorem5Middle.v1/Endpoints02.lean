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

lemma endpoint_1510_1570 : lowerMain 1570+2617/10000 < primeReciprocalSum 1510 ∧
    primeReciprocalSum 1570 < upperMain 1510+2612/10000 := by
  have hs := floor_lower 10000000000 1510 (by norm_num)
  rw [prefix_1510] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1570 (by norm_num)
  rw [prefix_1570] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1570 10 7 0 (7358831/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7358831/1000000) 2 7 0 (1995902/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1510 10 7 (7319864/1000000) (7319865/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7319864/1000000) 2 7 (1990591/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1510 1570 (22556282414/10000000000) (7358831/1000000) (1995902/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1510 1570 (22608171580/10000000000) (7319864/1000000) (7319865/1000000) (1990591/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1570_1618 : lowerMain 1618+2617/10000 < primeReciprocalSum 1570 ∧
    primeReciprocalSum 1618 < upperMain 1570+2612/10000 := by
  have hs := floor_lower 10000000000 1570 (by norm_num)
  rw [prefix_1570] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1618 (by norm_num)
  rw [prefix_1618] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1618 10 7 0 (7388947/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7388947/1000000) 2 7 0 (1999986/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1570 10 7 (7358830/1000000) (7358831/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7358830/1000000) 2 7 (1995900/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1570 1618 (22608170009/10000000000) (7388947/1000000) (1999986/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1570 1618 (22658332520/10000000000) (7358830/1000000) (7358831/1000000) (1995900/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1618_1668 : lowerMain 1668+2617/10000 < primeReciprocalSum 1618 ∧
    primeReciprocalSum 1668 < upperMain 1618+2612/10000 := by
  have hs := floor_lower 10000000000 1618 (by norm_num)
  rw [prefix_1618] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1668 (by norm_num)
  rw [prefix_1668] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1668 10 7 0 (7419381/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7419381/1000000) 2 7 0 (2004096/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1618 10 7 (7388946/1000000) (7388947/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7388946/1000000) 2 7 (1999985/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1618 1668 (22658330901/10000000000) (7419381/1000000) (2004096/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1618 1668 (22700980301/10000000000) (7388946/1000000) (7388947/1000000) (1999985/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1668_1732 : lowerMain 1732+2617/10000 < primeReciprocalSum 1668 ∧
    primeReciprocalSum 1732 < upperMain 1668+2612/10000 := by
  have hs := floor_lower 10000000000 1668 (by norm_num)
  rw [prefix_1668] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1732 (by norm_num)
  rw [prefix_1732] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1732 10 7 0 (7457033/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7457033/1000000) 2 7 0 (2009158/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1668 10 7 (7419380/1000000) (7419381/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7419380/1000000) 2 7 (2004095/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1668 1732 (22700978632/10000000000) (7457033/1000000) (2009158/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1668 1732 (22742122996/10000000000) (7419380/1000000) (7419381/1000000) (2004095/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1732_1800 : lowerMain 1800+2617/10000 < primeReciprocalSum 1732 ∧
    primeReciprocalSum 1800 < upperMain 1732+2612/10000 := by
  have hs := floor_lower 10000000000 1732 (by norm_num)
  rw [prefix_1732] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1800 (by norm_num)
  rw [prefix_1800] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1800 10 7 0 (7495542/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7495542/1000000) 2 7 0 (2014309/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1732 10 7 (7457032/1000000) (7457033/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7457032/1000000) 2 7 (2009157/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1732 1800 (22742121263/10000000000) (7495542/1000000) (2014309/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1732 1800 (22793172551/10000000000) (7457032/1000000) (7457033/1000000) (2009157/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1800_1876 : lowerMain 1876+2617/10000 < primeReciprocalSum 1800 ∧
    primeReciprocalSum 1876 < upperMain 1800+2612/10000 := by
  have hs := floor_lower 10000000000 1800 (by norm_num)
  rw [prefix_1800] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1876 (by norm_num)
  rw [prefix_1876] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1876 10 7 0 (7536898/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7536898/1000000) 2 7 0 (2019811/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1800 10 7 (7495541/1000000) (7495542/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7495541/1000000) 2 7 (2014308/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1800 1876 (22793170750/10000000000) (7536898/1000000) (2019811/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1800 1876 (22842021456/10000000000) (7495541/1000000) (7495542/1000000) (2014308/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1876_1972 : lowerMain 1972+2617/10000 < primeReciprocalSum 1876 ∧
    primeReciprocalSum 1972 < upperMain 1876+2612/10000 := by
  have hs := floor_lower 10000000000 1876 (by norm_num)
  rw [prefix_1876] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1972 (by norm_num)
  rw [prefix_1972] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1972 10 7 0 (7586804/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7586804/1000000) 2 7 0 (2026411/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1876 10 7 (7536897/1000000) (7536898/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7536897/1000000) 2 7 (2019810/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1876 1972 (22842019579/10000000000) (7586804/1000000) (2026411/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1876 1972 (22894304985/10000000000) (7536897/1000000) (7536898/1000000) (2019810/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1972_2062 : lowerMain 2062+2617/10000 < primeReciprocalSum 1972 ∧
    primeReciprocalSum 2062 < upperMain 1972+2612/10000 := by
  have hs := floor_lower 10000000000 1972 (by norm_num)
  rw [prefix_1972] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 2062 (by norm_num)
  rw [prefix_2062] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 2062 11 7 0 (7631432/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7631432/1000000) 2 7 0 (2032276/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1972 10 7 (7586803/1000000) (7586804/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7586803/1000000) 2 7 (2026410/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1972 2062 (22894303012/10000000000) (7631432/1000000) (2032276/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1972 2062 (22959047078/10000000000) (7586803/1000000) (7586804/1000000) (2026410/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_2062_2140 : lowerMain 2140+2617/10000 < primeReciprocalSum 2062 ∧
    primeReciprocalSum 2140 < upperMain 2062+2612/10000 := by
  have hs := floor_lower 10000000000 2062 (by norm_num)
  rw [prefix_2062] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 2140 (by norm_num)
  rw [prefix_2140] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 2140 11 7 0 (7668562/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7668562/1000000) 2 7 0 (2037130/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 2062 11 7 (7631431/1000000) (7631432/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7631431/1000000) 2 7 (2032275/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 2062 2140 (22959045015/10000000000) (7668562/1000000) (2037130/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 2062 2140 (23016215412/10000000000) (7631431/1000000) (7631432/1000000) (2032275/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_2140_2242 : lowerMain 2242+2617/10000 < primeReciprocalSum 2140 ∧
    primeReciprocalSum 2242 < upperMain 2140+2612/10000 := by
  have hs := floor_lower 10000000000 2140 (by norm_num)
  rw [prefix_2140] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 2242 (by norm_num)
  rw [prefix_2242] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 2242 11 7 0 (7715124/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7715124/1000000) 2 7 0 (2043183/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 2140 11 7 (7668561/1000000) (7668562/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7668561/1000000) 2 7 (2037128/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 2140 2242 (23016213271/10000000000) (7715124/1000000) (2043183/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 2140 2242 (23066442092/10000000000) (7668561/1000000) (7668562/1000000) (2037128/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_2242_2346 : lowerMain 2346+2617/10000 < primeReciprocalSum 2242 ∧
    primeReciprocalSum 2346 < upperMain 2242+2612/10000 := by
  have hs := floor_lower 10000000000 2242 (by norm_num)
  rw [prefix_2242] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 2346 (by norm_num)
  rw [prefix_2346] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 2346 11 7 0 (7760468/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7760468/1000000) 2 7 0 (2049043/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 2242 11 7 (7715123/1000000) (7715124/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7715123/1000000) 2 7 (2043182/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 2242 2346 (23066439849/10000000000) (7760468/1000000) (2049043/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 2242 2346 (23127523324/10000000000) (7715123/1000000) (7715124/1000000) (2043182/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_2346_2436 : lowerMain 2436+2617/10000 < primeReciprocalSum 2346 ∧
    primeReciprocalSum 2436 < upperMain 2346+2612/10000 := by
  have hs := floor_lower 10000000000 2346 (by norm_num)
  rw [prefix_2346] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 2436 (by norm_num)
  rw [prefix_2436] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 2436 11 7 0 (7798113/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7798113/1000000) 2 7 0 (2053882/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 2346 11 7 (7760467/1000000) (7760468/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7760467/1000000) 2 7 (2049042/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 2346 2436 (23127520977/10000000000) (7798113/1000000) (2053882/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 2346 2436 (23182046520/10000000000) (7760467/1000000) (7760468/1000000) (2049042/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_2436_2548 : lowerMain 2548+2617/10000 < primeReciprocalSum 2436 ∧
    primeReciprocalSum 2548 < upperMain 2436+2612/10000 := by
  have hs := floor_lower 10000000000 2436 (by norm_num)
  rw [prefix_2436] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 2548 (by norm_num)
  rw [prefix_2548] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 2548 11 7 0 (7843065/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7843065/1000000) 2 7 0 (2059630/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 2436 11 7 (7798112/1000000) (7798113/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7798112/1000000) 2 7 (2053881/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 2436 2548 (23182044083/10000000000) (7843065/1000000) (2059630/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 2436 2548 (23230318177/10000000000) (7798112/1000000) (7798113/1000000) (2053881/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_2548_2676 : lowerMain 2676+2617/10000 < primeReciprocalSum 2548 ∧
    primeReciprocalSum 2676 < upperMain 2548+2612/10000 := by
  have hs := floor_lower 10000000000 2548 (by norm_num)
  rw [prefix_2548] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 2676 (by norm_num)
  rw [prefix_2676] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 2676 11 7 0 (7892079/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7892079/1000000) 2 7 0 (2065860/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 2548 11 7 (7843064/1000000) (7843065/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7843064/1000000) 2 7 (2059629/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 2548 2676 (23230315628/10000000000) (7892079/1000000) (2065860/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 2548 2676 (23287734532/10000000000) (7843064/1000000) (7843065/1000000) (2059629/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_2676_2788 : lowerMain 2788+2617/10000 < primeReciprocalSum 2676 ∧
    primeReciprocalSum 2788 < upperMain 2676+2612/10000 := by
  have hs := floor_lower 10000000000 2676 (by norm_num)
  rw [prefix_2676] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 2788 (by norm_num)
  rw [prefix_2788] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 2788 11 7 0 (7933080/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7933080/1000000) 2 7 0 (2071042/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 2676 11 7 (7892078/1000000) (7892079/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7892078/1000000) 2 7 (2065859/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 2676 2788 (23287731855/10000000000) (7933080/1000000) (2071042/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 2676 2788 (23350262226/10000000000) (7892078/1000000) (7892079/1000000) (2065859/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_2788_2896 : lowerMain 2896+2617/10000 < primeReciprocalSum 2788 ∧
    primeReciprocalSum 2896 < upperMain 2788+2612/10000 := by
  have hs := floor_lower 10000000000 2788 (by norm_num)
  rw [prefix_2788] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 2896 (by norm_num)
  rw [prefix_2896] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 2896 11 7 0 (7971086/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7971086/1000000) 2 7 0 (2075821/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 2788 11 7 (7933079/1000000) (7933080/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7933079/1000000) 2 7 (2071041/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 2788 2896 (23350259437/10000000000) (7971086/1000000) (2075821/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 2788 2896 (23399703484/10000000000) (7933079/1000000) (7933080/1000000) (2071041/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_2896_3018 : lowerMain 3018+2617/10000 < primeReciprocalSum 2896 ∧
    primeReciprocalSum 3018 < upperMain 2896+2612/10000 := by
  have hs := floor_lower 10000000000 2896 (by norm_num)
  rw [prefix_2896] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 3018 (by norm_num)
  rw [prefix_3018] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 3018 11 7 0 (8012350/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8012350/1000000) 3 7 0 (2080985/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 2896 11 7 (7971085/1000000) (7971086/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7971085/1000000) 2 7 (2075820/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 2896 3018 (23399700587/10000000000) (8012350/1000000) (2080985/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 2896 3018 (23447149910/10000000000) (7971085/1000000) (7971086/1000000) (2075820/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_3018_3168 : lowerMain 3168+2617/10000 < primeReciprocalSum 3018 ∧
    primeReciprocalSum 3168 < upperMain 3018+2612/10000 := by
  have hs := floor_lower 10000000000 3018 (by norm_num)
  rw [prefix_3018] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 3168 (by norm_num)
  rw [prefix_3168] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 3168 11 7 0 (8060856/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8060856/1000000) 3 7 0 (2087020/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 3018 11 7 (8012349/1000000) (8012350/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8012349/1000000) 3 7 (2080983/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 3018 3168 (23447146891/10000000000) (8060856/1000000) (2087020/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 3018 3168 (23499020978/10000000000) (8012349/1000000) (8012350/1000000) (2080983/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_3168_3322 : lowerMain 3322+2617/10000 < primeReciprocalSum 3168 ∧
    primeReciprocalSum 3322 < upperMain 3168+2612/10000 := by
  have hs := floor_lower 10000000000 3168 (by norm_num)
  rw [prefix_3168] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 3322 (by norm_num)
  rw [prefix_3322] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 3322 11 7 0 (8108323/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8108323/1000000) 3 7 0 (2092892/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 3168 11 7 (8060855/1000000) (8060856/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8060855/1000000) 3 7 (2087019/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 3168 3322 (23499017809/10000000000) (8108323/1000000) (2092892/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 3168 3322 (23557602105/10000000000) (8060855/1000000) (8060856/1000000) (2087019/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_3322_3490 : lowerMain 3490+2617/10000 < primeReciprocalSum 3322 ∧
    primeReciprocalSum 3490 < upperMain 3322+2612/10000 := by
  have hs := floor_lower 10000000000 3322 (by norm_num)
  rw [prefix_3322] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 3490 (by norm_num)
  rw [prefix_3490] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 3490 11 7 0 (8157658/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (8157658/1000000) 3 7 0 (2098958/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 3322 11 7 (8108322/1000000) (8108323/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (8108322/1000000) 3 7 (2092890/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 3322 3490 (23557598782/10000000000) (8157658/1000000) (2098958/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 3322 3490 (23616494065/10000000000) (8108322/1000000) (8108323/1000000) (2092890/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩
end RSMiddle
