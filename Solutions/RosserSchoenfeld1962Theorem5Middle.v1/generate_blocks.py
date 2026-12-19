from pathlib import Path
import json
c=Path(__file__).resolve().parent;g=json.loads((c/'partition.json').read_text());D=g['scale']
header="""/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
"""
mods=[]
for batch in range(1,11):
 m=f'Blocks{batch:02d}';prev='Accumulator' if batch==1 else f'Blocks{batch-1:02d}'
 s=header+f'import {prev}\nnamespace RSMiddle\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 2000000\n'
 if batch==1:s+=f'lemma prefix_0 : sumFloor {D} 0 = 0 := by decide +kernel\n'
 for b in g['blocks']:
  n=b['end']
  if not (batch-1)*10000<n<=batch*10000:continue
  a,le,bs,ps=b['a'],b['length'],b['floor'],b['prefix_floor']
  s+=f'\nlemma block_{n} : blockFloor {D} {a} {le} = {bs} := by decide +kernel\n'
  s+=f'lemma prefix_{n} : sumFloor {D} {n} = {ps} :=\n  prefix_step {D} {a-1} {a} {le} {n} {ps-bs} {bs} {ps} rfl rfl rfl prefix_{a-1} block_{n}\n'
 s+='end RSMiddle\n';(c/(m+'.lean')).write_text(s);mods.append(m)
(c/'block-modules.json').write_text(json.dumps(mods,indent=2)+'\n')
