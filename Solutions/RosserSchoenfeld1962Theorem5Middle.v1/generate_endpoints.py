from pathlib import Path
import json
c=Path(__file__).resolve().parent;g=json.loads((c/'partition.json').read_text());D=g['scale'];R=g['log_scale'];M=g['terms']
header='''/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
'''
mods=[]
for batch in range((len(g['intervals'])+19)//20):
 need=(g['intervals'][min(20*(batch+1),len(g['intervals']))-1]['b']+9999)//10000
 m=f'Endpoints{batch+1:02d}';s=header+f'import Blocks{need:02d}\n'+ 'import MiddleAnalysis\nopen Real Finset\nopen RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)\nopen RosserSchoenfeld1962Theorem5Finite.v1 (upperMain)\nnamespace RSMiddle\nset_option maxRecDepth 100000\nset_option maxHeartbeats 2000000\n'
 for row in g['intervals'][20*batch:20*(batch+1)]:
  a,b,sl,su=row['a'],row['b'],row['floor_a'],row['ceil_b'];la,lb=row['logs_a'],row['logs_b']
  s+=f'''
lemma endpoint_{a}_{b} : lowerMain {b}+2617/10000 < primeReciprocalSum {a} ∧
    primeReciprocalSum {b} < upperMain {a}+2612/10000 := by
  have hs := floor_lower {D} {a} (by norm_num)
  rw [prefix_{a}] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have ht := floor_upper {D} {b} (by norm_num)
  rw [prefix_{b}] at ht
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ht
  have hb := (RS1962Finite.log_bounds_scaled {b} {lb['k']} {M} 0 ({lb['U']}/{R})
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have hbb := (RS1962Finite.log_bounds_scaled ({lb['U']}/{R}) {lb['ku']} {M} 0 ({lb['UU']}/{R})
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).2
  have ha := RS1962Finite.log_bounds_scaled {a} {la['k']} {M} ({la['L']}/{R}) ({la['U']}/{R})
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])
  have haa := (RS1962Finite.log_bounds_scaled ({la['L']}/{R}) {la['kl']} {M} ({la['LL']}/{R}) 10
    (by norm_num) (by norm_num [RS1962Finite.logSeries,sum_range_succ])
    (by norm_num [RS1962Finite.logSeries,sum_range_succ])).1
  exact ⟨lower_endpoint {a} {b} ({sl}/{D}) ({lb['U']}/{R}) ({lb['UU']}/{R})
    (by convert hs using 1 <;> norm_num) (by norm_num) hb hbb (by norm_num),
    upper_endpoint {a} {b} ({su}/{D}) ({la['L']}/{R}) ({la['U']}/{R}) ({la['LL']}/{R})
    (by convert ht using 1 <;> norm_num) (by norm_num) ha haa (by norm_num)⟩
'''
 s+='end RSMiddle\n';(c/(m+'.lean')).write_text(s);mods.append(m)
(c/'endpoint-modules.json').write_text(json.dumps(mods,indent=2)+'\n')
s=header+''.join('import '+m+'\n' for m in mods)+'''open Real
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962Theorem5Finite.v1 (upperMain)
open RosserSchoenfeld1962MertensConstant.v1 (seriesConstant)
namespace RSMiddle
lemma numerical_band {x : ℝ} (hx : 681 ≤ x) (hxu : x ≤ 100000) :
    lowerMain x+2617/10000 < primeReciprocalSum x ∧
    primeReciprocalSum x < upperMain x+2612/10000 := by
'''
for i,row in enumerate(g['intervals']):
 a,b=row['a'],row['b'];ha='hx' if i==0 else f'(le_of_lt (lt_of_not_ge h{a}))'
 if i+1<len(g['intervals']):s+=f'  by_cases h{b} : x ≤ {b}\n  · exact interval_bound (by norm_num) {ha} h{b} endpoint_{a}_{b}.1 endpoint_{a}_{b}.2\n'
 else:s+=f'  exact interval_bound (by norm_num) {ha} hxu endpoint_{a}_{b}.1 endpoint_{a}_{b}.2\n'
s+='''lemma theorem5_middle (hLo : (2612:ℝ)/10000 < seriesConstant)
    (hHi : seriesConstant < (2617:ℝ)/10000)
    {x : ℝ} (hx : 681 ≤ x) (hxu : x ≤ (10:ℝ)^5) :
    log (log x)+seriesConstant-1/(2*log x^2) < primeReciprocalSum x ∧
    primeReciprocalSum x < log (log x)+seriesConstant+1/(2*log x^2) := by
  have h := numerical_band hx (by norm_num at hxu; exact hxu)
  unfold lowerMain upperMain at h
  constructor <;> linarith [h.1,h.2]
#print axioms theorem5_middle
end RSMiddle
''';(c/'MiddleAssembly.lean').write_text(s)
