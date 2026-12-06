from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
import json
c=Path(__file__).resolve().parent
N=100000;D=10**10;R=10**6;M=7
sieve=bytearray(b"\1")*(N+1);sieve[0]=sieve[1]=0
for d in range(2,317):
 if sieve[d]:sieve[d*d:N+1:d]=b"\0"*len(sieve[d*d:N+1:d])
f=[0]*(N+1);cnt=[0]*(N+1)
for n in range(1,N+1):f[n]=f[n-1]+(D//n if sieve[n] else 0);cnt[n]=cnt[n-1]+sieve[n]
def scaled_bounds(x):
 x=Q(x);k=0
 while 2**(k+1)<=x:k+=1
 z=(x-2**k)/(x+2**k);v=sum((z**(2*j+1)/Q(2*j+1) for j in range(M)),Q(0))
 return k,k*Q(6931471803,10**10)+2*v,k*Q(6931471808,10**10)+2*(v+z**(2*M+1)/(1-z*z))
def floor(q):return q.numerator*R//q.denominator
def ceil(q):return -((-q.numerator*R)//q.denominator)
@lru_cache(None)
def logs(n):
 k,lo,hi=scaled_bounds(n);L=floor(lo);U=ceil(hi)
 kl,ll,_=scaled_bounds(Q(L,R));ku,_,uu=scaled_bounds(Q(U,R));LL=floor(ll);UU=ceil(uu)
 return {'n':n,'k':k,'L':L,'U':U,'kl':kl,'LL':LL,'ku':ku,'UU':UU}
def lowertarget(n):
 v=logs(n);return Q(v['UU'],R)+Q(2617,10000)-1/(2*Q(v['U'],R)**2)
def uppertarget(n):
 v=logs(n);return Q(v['LL'],R)+Q(2612,10000)+1/(2*Q(v['U'],R)**2)
rows=[];a=681
while a<N:
 low=a+1;hi=N;best=None
 while low<=hi:
  b=(low+hi)//2
  good=lowertarget(b)+Q(1,100000)<Q(f[a],D) and Q(f[b]+b+1,D)+Q(1,100000)<uppertarget(a)
  if good:best=b;low=b+1
  else:hi=b-1
 assert best is not None,a
 b=best;rows.append({'a':a,'b':b,'floor_a':f[a],'ceil_b':f[b]+b+1,'logs_a':logs(a),'logs_b':logs(b),'lower_margin':str(Q(f[a],D)-lowertarget(b)),'upper_margin':str(uppertarget(a)-Q(f[b]+b+1,D))});a=b
ends=sorted(set([0,681,N]+[row['b'] for row in rows]+list(range(1000,N,1000))))
blocks=[{'a':a+1,'length':b-a,'end':b,'floor':f[b]-f[a],'count':cnt[b]-cnt[a],'prefix_floor':f[b],'prefix_count':cnt[b]} for a,b in zip(ends,ends[1:])]
(c/'partition.json').write_text(json.dumps({'status':'untrusted candidates, not Lean verified','scale':D,'log_scale':R,'terms':M,'intervals':rows,'blocks':blocks},indent=2)+'\n')
print(len(rows),'intervals;',len(blocks),'blocks; max length',max(b['length'] for b in blocks))
