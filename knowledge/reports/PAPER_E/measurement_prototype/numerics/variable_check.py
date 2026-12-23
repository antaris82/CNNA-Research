from fractions import Fraction
from math import isqrt
from settled import Arm, ceil, require
from hold_check import serve
import hashlib,json

def dose_rows(n,bits):
 d=1<<bits; h=isqrt(7*d*d);r,s,den=0,3,4
 for k in range(n):
  low,high=sorted([r*h,r*(h+1)])
  dose=[[(0,0),(0,0)] + [((d*den//2+a)*c//(337*den),ceil((d*den//2+b)*c,337*den)) for c in (81,256)] for a,b in [(-high,-low),(low,high)]]
  for j in range(4):yield k,j,[dose[i][j] for i in range(2)]
  r,s,den=s,s-16*r,4*den

def earliest(n,bits):
 D=1<<bits; a=[Arm(Fraction(2),2,D) for _ in range(2)];rows=[];holds=[0,0]
 for k,j,dose in dose_rows(n,bits):
  hs=[serve(x,*y) for x,y in zip(a,dose)]
  for i,x in enumerate(a): require(x.count==x.starts==x.lo//D==x.hi//D);holds[i]+=hs[i]
  require(not(hs[0] and hs[1]));rows.append(max(hs))
  if j==3: require(sum(x.count for x in a)==k)
 return rows,holds,[x.count for x in a]

def replay(n,bits,rows):
 D=1<<bits; a=[Arm(Fraction(2),2,D) for _ in range(2)];first=0;t=0;events=[];maxgap=0
 for (k,j,dose),gap in zip(dose_rows(n,bits),rows,strict=True):
  old=[x.count for x in a]
  for x,y in zip(a,dose):x.advance(*y)
  t+=1
  for x,y in zip(a,old):
   if x.count!=y:events.append((t,k,j,a.index(x)))
  for _ in range(gap):
   old=[x.count for x in a]
   for x in a:x.advance(0,0)
   t+=1
   for i,(x,y) in enumerate(zip(a,old)):
    if x.count!=y:require(x.count==y+1);events.append((t,k,j,i))
  for x in a:require(not x.pending and x.count==x.starts==x.lo//D==x.hi//D)
  maxgap=max(maxgap,gap)
  if j==3:require(sum(x.count for x in a)==k)
 require(t==n*4+sum(rows));require(len(events)==n-1);require(len(set(t for t,*_ in events))==len(events))
 return t,[x.count for x in a],maxgap,events

if __name__=='__main__':
 n=6000;rows,h,c=earliest(n,96); r2,h2,c2=earliest(n,192);require((rows,h,c)==(r2,h2,c2));ans=replay(n,96,rows);ans2=replay(n,192,rows);require(ans==ans2)
 print('6000 blocks; precomputed immutable schedule, independently replayed unchanged H12 at 96 and 192 bits')
 print('waits',h,'count',c,'gaps sum',sum(rows),'max gap',max(rows),'ticks',ans[0], 'unique same-model-tick completions',len(ans[3]))
 print('schedule SHA256',hashlib.sha256(bytes(rows)).hexdigest()); print('events SHA256',hashlib.sha256(json.dumps(ans[3],separators=(',',':')).encode()).hexdigest());print('uniform seven gap ticks',4*n+2*n*7,'relative saved',1-ans[0]/(4*n+2*n*7));
