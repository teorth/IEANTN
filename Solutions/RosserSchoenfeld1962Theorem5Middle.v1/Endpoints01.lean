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

lemma endpoint_681_708 : lowerMain 708+2617/10000 < primeReciprocalSum 681 ∧
    primeReciprocalSum 708 < upperMain 681+2612/10000 := by
  have hs := floor_lower 10000000000 681 (by norm_num)
  rw [prefix_681] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 708 (by norm_num)
  rw [prefix_708] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 708 9 7 0 (6562445/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (6562445/1000000) 2 7 0 (1881364/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 681 9 7 (6523562/1000000) (6523563/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6523562/1000000) 2 7 (1875420/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 681 708 (21439923141/10000000000) (6562445/1000000) (1881364/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 681 708 (21483302253/10000000000) (6523562/1000000) (6523563/1000000) (1875420/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_708_738 : lowerMain 738+2617/10000 < primeReciprocalSum 708 ∧
    primeReciprocalSum 738 < upperMain 708+2612/10000 := by
  have hs := floor_lower 10000000000 708 (by norm_num)
  rw [prefix_708] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 738 (by norm_num)
  rw [prefix_738] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 738 9 7 0 (6603944/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (6603944/1000000) 2 7 0 (1887668/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 708 9 7 (6562444/1000000) (6562445/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6562444/1000000) 2 7 (1881363/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 708 738 (21483301544/10000000000) (6603944/1000000) (1887668/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 708 738 (21538712582/10000000000) (6562444/1000000) (6562445/1000000) (1881363/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_738_760 : lowerMain 760+2617/10000 < primeReciprocalSum 738 ∧
    primeReciprocalSum 760 < upperMain 738+2612/10000 := by
  have hs := floor_lower 10000000000 738 (by norm_num)
  rw [prefix_738] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 760 (by norm_num)
  rw [prefix_760] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 760 9 7 0 (6633319/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (6633319/1000000) 2 7 0 (1892106/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 738 9 7 (6603943/1000000) (6603944/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6603943/1000000) 2 7 (1887666/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 738 760 (21538711843/10000000000) (6633319/1000000) (1892106/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 738 760 (21592228971/10000000000) (6603943/1000000) (6603944/1000000) (1887666/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_760_796 : lowerMain 796+2617/10000 < primeReciprocalSum 760 ∧
    primeReciprocalSum 796 < upperMain 760+2612/10000 := by
  have hs := floor_lower 10000000000 760 (by norm_num)
  rw [prefix_760] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 796 (by norm_num)
  rw [prefix_796] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 796 9 7 0 (6679600/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (6679600/1000000) 2 7 0 (1899059/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 760 9 7 (6633318/1000000) (6633319/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6633318/1000000) 2 7 (1892105/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 760 796 (21592228210/10000000000) (6679600/1000000) (1899059/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 760 796 (21644016602/10000000000) (6633318/1000000) (6633319/1000000) (1892105/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_796_826 : lowerMain 826+2617/10000 < primeReciprocalSum 796 ∧
    primeReciprocalSum 826 < upperMain 796+2612/10000 := by
  have hs := floor_lower 10000000000 796 (by norm_num)
  rw [prefix_796] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 826 (by norm_num)
  rw [prefix_826] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 826 9 7 0 (6716595/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (6716595/1000000) 2 7 0 (1904582/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 796 9 7 (6679599/1000000) (6679600/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6679599/1000000) 2 7 (1899057/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 796 826 (21644015805/10000000000) (6716595/1000000) (1904582/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 796 826 (21705586013/10000000000) (6679599/1000000) (6679600/1000000) (1899057/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_826_858 : lowerMain 858+2617/10000 < primeReciprocalSum 826 ∧
    primeReciprocalSum 858 < upperMain 826+2612/10000 := by
  have hs := floor_lower 10000000000 826 (by norm_num)
  rw [prefix_826] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 858 (by norm_num)
  rw [prefix_858] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 858 9 7 0 (6754605/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (6754605/1000000) 2 7 0 (1910225/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 826 9 7 (6716594/1000000) (6716595/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6716594/1000000) 2 7 (1904581/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 826 858 (21705585186/10000000000) (6754605/1000000) (1910225/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 826 858 (21765051560/10000000000) (6716594/1000000) (6716595/1000000) (1904581/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_858_886 : lowerMain 886+2617/10000 < primeReciprocalSum 858 ∧
    primeReciprocalSum 886 < upperMain 858+2612/10000 := by
  have hs := floor_lower 10000000000 858 (by norm_num)
  rw [prefix_858] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 886 (by norm_num)
  rw [prefix_886] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 886 9 7 0 (6786717/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (6786717/1000000) 2 7 0 (1914968/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 858 9 7 (6754604/1000000) (6754605/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6754604/1000000) 2 7 (1910224/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 858 886 (21765050701/10000000000) (6786717/1000000) (1914968/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 858 886 (21822358789/10000000000) (6754604/1000000) (6754605/1000000) (1910224/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_886_928 : lowerMain 928+2617/10000 < primeReciprocalSum 886 ∧
    primeReciprocalSum 928 < upperMain 886+2612/10000 := by
  have hs := floor_lower 10000000000 886 (by norm_num)
  rw [prefix_886] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 928 (by norm_num)
  rw [prefix_928] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 928 9 7 0 (6833032/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (6833032/1000000) 2 7 0 (1921769/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 886 9 7 (6786716/1000000) (6786717/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6786716/1000000) 2 7 (1914967/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 886 928 (21822357902/10000000000) (6833032/1000000) (1921769/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 886 928 (21866516486/10000000000) (6786716/1000000) (6786717/1000000) (1914967/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_928_970 : lowerMain 970+2617/10000 < primeReciprocalSum 928 ∧
    primeReciprocalSum 970 < upperMain 928+2612/10000 := by
  have hs := floor_lower 10000000000 928 (by norm_num)
  rw [prefix_928] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 970 (by norm_num)
  rw [prefix_970] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 970 9 7 0 (6877297/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (6877297/1000000) 2 7 0 (1928226/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 928 9 7 (6833031/1000000) (6833032/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6833031/1000000) 2 7 (1921768/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 928 970 (21866515557/10000000000) (6877297/1000000) (1928226/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 928 970 (21929974242/10000000000) (6833031/1000000) (6833032/1000000) (1921768/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_970_1012 : lowerMain 1012+2617/10000 < primeReciprocalSum 970 ∧
    primeReciprocalSum 1012 < upperMain 970+2612/10000 := by
  have hs := floor_lower 10000000000 970 (by norm_num)
  rw [prefix_970] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1012 (by norm_num)
  rw [prefix_1012] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1012 9 7 0 (6919684/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (6919684/1000000) 2 7 0 (1934371/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 970 9 7 (6877296/1000000) (6877297/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6877296/1000000) 2 7 (1928225/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 970 1012 (21929973271/10000000000) (6919684/1000000) (1934371/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 970 1012 (21990713007/10000000000) (6877296/1000000) (6877297/1000000) (1928225/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1012_1050 : lowerMain 1050+2617/10000 < primeReciprocalSum 1012 ∧
    primeReciprocalSum 1050 < upperMain 1012+2612/10000 := by
  have hs := floor_lower 10000000000 1012 (by norm_num)
  rw [prefix_1012] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1050 (by norm_num)
  rw [prefix_1050] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1050 10 7 0 (6956546/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (6956546/1000000) 2 7 0 (1939684/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1012 9 7 (6919683/1000000) (6919684/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6919683/1000000) 2 7 (1934369/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1012 1050 (21990711994/10000000000) (6956546/1000000) (1939684/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1012 1050 (22058729964/10000000000) (6919683/1000000) (6919684/1000000) (1934369/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1050_1090 : lowerMain 1090+2617/10000 < primeReciprocalSum 1050 ∧
    primeReciprocalSum 1090 < upperMain 1050+2612/10000 := by
  have hs := floor_lower 10000000000 1050 (by norm_num)
  rw [prefix_1050] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1090 (by norm_num)
  rw [prefix_1090] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1090 10 7 0 (6993933/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (6993933/1000000) 2 7 0 (1945044/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1050 10 7 (6956545/1000000) (6956546/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6956545/1000000) 2 7 (1939682/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1050 1090 (22058728913/10000000000) (6993933/1000000) (1945044/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1050 1090 (22105631326/10000000000) (6956545/1000000) (6956546/1000000) (1939682/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1090_1122 : lowerMain 1122+2617/10000 < primeReciprocalSum 1090 ∧
    primeReciprocalSum 1122 < upperMain 1090+2612/10000 := by
  have hs := floor_lower 10000000000 1090 (by norm_num)
  rw [prefix_1090] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1122 (by norm_num)
  rw [prefix_1122] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1122 10 7 0 (7022869/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7022869/1000000) 2 7 0 (1949172/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1090 10 7 (6993932/1000000) (6993933/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (6993932/1000000) 2 7 (1945042/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1090 1122 (22105630235/10000000000) (7022869/1000000) (1949172/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1090 1122 (22160098026/10000000000) (6993932/1000000) (6993933/1000000) (1945042/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1122_1170 : lowerMain 1170+2617/10000 < primeReciprocalSum 1122 ∧
    primeReciprocalSum 1170 < upperMain 1122+2612/10000 := by
  have hs := floor_lower 10000000000 1122 (by norm_num)
  rw [prefix_1122] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1170 (by norm_num)
  rw [prefix_1170] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1170 10 7 0 (7064760/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7064760/1000000) 2 7 0 (1955120/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1122 10 7 (7022868/1000000) (7022869/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7022868/1000000) 2 7 (1949171/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1122 1170 (22160096903/10000000000) (7064760/1000000) (1955120/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1122 1170 (22203819763/10000000000) (7022868/1000000) (7022869/1000000) (1949171/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1170_1222 : lowerMain 1222+2617/10000 < primeReciprocalSum 1170 ∧
    primeReciprocalSum 1222 < upperMain 1170+2612/10000 := by
  have hs := floor_lower 10000000000 1170 (by norm_num)
  rw [prefix_1170] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1222 (by norm_num)
  rw [prefix_1222] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1222 10 7 0 (7108245/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7108245/1000000) 2 7 0 (1961256/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1170 10 7 (7064759/1000000) (7064760/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7064759/1000000) 2 7 (1955118/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1170 1222 (22203818592/10000000000) (7108245/1000000) (1961256/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1170 1222 (22262421095/10000000000) (7064759/1000000) (7064760/1000000) (1955118/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1222_1278 : lowerMain 1278+2617/10000 < primeReciprocalSum 1222 ∧
    primeReciprocalSum 1278 < upperMain 1222+2612/10000 := by
  have hs := floor_lower 10000000000 1222 (by norm_num)
  rw [prefix_1222] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1278 (by norm_num)
  rw [prefix_1278] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1278 10 7 0 (7153052/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7153052/1000000) 2 7 0 (1967540/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1222 10 7 (7108244/1000000) (7108245/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7108244/1000000) 2 7 (1961255/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1222 1278 (22262419872/10000000000) (7153052/1000000) (1967540/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1222 1278 (22318722080/10000000000) (7108244/1000000) (7108245/1000000) (1961255/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1278_1318 : lowerMain 1318+2617/10000 < primeReciprocalSum 1278 ∧
    primeReciprocalSum 1318 < upperMain 1278+2612/10000 := by
  have hs := floor_lower 10000000000 1278 (by norm_num)
  rw [prefix_1278] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1318 (by norm_num)
  rw [prefix_1318] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1318 10 7 0 (7183871/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7183871/1000000) 2 7 0 (1971839/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1278 10 7 (7153051/1000000) (7153052/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7153051/1000000) 2 7 (1967538/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1278 1318 (22318720801/10000000000) (7183871/1000000) (1971839/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1278 1318 (22380561045/10000000000) (7153051/1000000) (7153052/1000000) (1967538/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1318_1380 : lowerMain 1380+2617/10000 < primeReciprocalSum 1318 ∧
    primeReciprocalSum 1380 < upperMain 1318+2612/10000 := by
  have hs := floor_lower 10000000000 1318 (by norm_num)
  rw [prefix_1318] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1380 (by norm_num)
  rw [prefix_1380] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1380 10 7 0 (7229839/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7229839/1000000) 2 7 0 (1978217/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1318 10 7 (7183870/1000000) (7183871/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7183870/1000000) 2 7 (1971838/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1318 1380 (22380559726/10000000000) (7229839/1000000) (1978217/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1318 1380 (22425194572/10000000000) (7183870/1000000) (7183871/1000000) (1971838/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1380_1450 : lowerMain 1450+2617/10000 < primeReciprocalSum 1380 ∧
    primeReciprocalSum 1450 < upperMain 1380+2612/10000 := by
  have hs := floor_lower 10000000000 1380 (by norm_num)
  rw [prefix_1380] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1450 (by norm_num)
  rw [prefix_1450] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1450 10 7 0 (7279319/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7279319/1000000) 2 7 0 (1985038/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1380 10 7 (7229838/1000000) (7229839/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7229838/1000000) 2 7 (1978216/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1380 1450 (22425193191/10000000000) (7279319/1000000) (1985038/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1380 1450 (22488552466/10000000000) (7229838/1000000) (7229839/1000000) (1978216/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩

lemma endpoint_1450_1510 : lowerMain 1510+2617/10000 < primeReciprocalSum 1450 ∧
    primeReciprocalSum 1510 < upperMain 1450+2612/10000 := by
  have hs := floor_lower 10000000000 1450 (by norm_num)
  rw [prefix_1450] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper 10000000000 1510 (by norm_num)
  rw [prefix_1510] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled 1510 10 7 0 (7319865/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled (7319865/1000000) 2 7 0 (1990592/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled 1450 10 7 (7279318/1000000) (7279319/1000000)
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled (7279318/1000000) 2 7 (1985037/1000000) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint 1450 1510 (22488551015/10000000000) (7319865/1000000) (1990592/1000000)
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint 1450 1510 (22556283925/10000000000) (7279318/1000000) (7279319/1000000) (1985037/1000000)
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩
end RSMiddle
