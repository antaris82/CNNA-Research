# Claude: runtime checks for CL-322 with an own exact model (numbers a+b*sqrt7 over Fractions). Not a proof.
import subprocess,os,re,json,sys
from fractions import Fraction as Fr
from math import isqrt,ceil
O='/home/claude/host322/out/'; src='/home/claude/cl242-host/knowledge/reports/OPTIONAL_CHOICE_FREE_IO_CL322/'; env=dict(os.environ); raw=[]
def lean(f,*a):
    p=subprocess.run(['lean','-j1','-DwarningAsError=true','--run',f,*a],capture_output=True,text=True,env=env); raw.append(dict(file=os.path.basename(f),args=a,exit=p.returncode,out=p.stdout if len(p.stdout)<6000 else p.stdout[:300]+'...',err=p.stderr)); return p
res={}
# strings
p=lean('/home/claude/host322/t/Strings.lean'); L=p.stdout.splitlines(); bad=0; acc=0
for l in L:
    c,v=l.split('|'); s=''.join(chr(int(x)) for x in c.split(',') if x); w=str(int(s.replace('_',''))) if re.fullmatch(r'[0-9]+(_[0-9]+)*',s) else 'none'; bad+=w!=v; acc+=w!='none'
res['strings']=dict(exit=p.returncode,lines=len(L),distinct_exhaustive=len(set(L[:-12])),mismatch=bad,accepted=acc)
p=lean('/home/claude/host322/t/StringsStd.lean'); res['standard_parser']=dict(exit=p.returncode,out=p.stdout.strip())
p=lean('/home/claude/host322/t/Scalars.lean'); res['scalars']=dict(exit=p.returncode,out=p.stdout.strip())
# exact ledger: block k adds (1 +- sin(2k t))/2 to an arm, cos t=-3/4, sin t=sqrt7/4; the early part is 81/337 of it
def fl(x):   # floor(a+b*sqrt7)
    a,b=x; d=a.denominator*b.denominator; A=a.numerator*b.denominator; B=b.numerator*a.denominator; r=isqrt(7*B*B); r=r if B>=0 else (-r if r*r==7*B*B else -r-1); return (A+r)//d
add=lambda x,y:(x[0]+y[0],x[1]+y[1]); sc=lambda k,x:(k*x[0],k*x[1])
def model(n):
    c,s=Fr(1),Fr(0); T=[(Fr(0),Fr(0))]*2; rows=[]; need=0; upto=[]   # cos(k t)=c, sin(k t)=s*sqrt7
    for k in range(n):
        assert c*c+7*s*s==1; row=[str(k)]
        for i,sg in enumerate((1,-1)):
            w=(Fr(1,2),sg*c*s); S=T[i]; E=add(S,sc(Fr(81,337),w)); F=add(S,w); a,b,d=fl(S),fl(E),fl(F); assert a<=b<=d<=a+1
            row+=[str(x).lower() for x in (d>a,b>a,d>a and not b>a)]
            for x,m in ((E,b),(F,d)):
                u,v=x[0]-m,x[1]; N=u*u-7*v*v; inv=(u/N,-v/N); need=max(need,-fl((-inv[0],-inv[1])))   # least integer g with g*rest >= 1
            T[i]=F
        rows.append(','.join(row)); upto.append(need); c,s=c*Fr(-3,4)-7*s*Fr(1,4),s*Fr(-3,4)+c*Fr(1,4)
    return rows,upto
rows,need=model(64); H='k,A_full,A_early,A_late,B_full,B_early,B_late'; calls=0; ok=True
for a,n in (((),21),(('21',),21),(('0_2_1',),21),(('64',),64)):
    p=lean(src+'Demo.lean',*a); calls+=1; good=p.returncode==0 and p.stdout.splitlines()==[H]+rows[:n]; ok&=good
    if n==64: open(O+'trace64.csv','w').write(p.stdout)
res['traces_equal_own_model']=ok; res['least_gain']={'n=0':need[0],'n=20':need[20]}
ok=True
for a,(n,g) in (((),(20,203)),(('20','202'),(20,202)),(('2_0','2_03'),(20,203)),(('0','8'),(0,8)),(('0','9'),(0,9))):
    p=lean(src+'Gain.lean',*a); calls+=1; ok&=p.returncode==0 and p.stdout==f"last_block={n} normalized_gain={g} spaced={str(g>=need[n]).lower()}\n"; res.setdefault('gain',{})[f'{n},{g}']=p.stdout.strip()
res['gain_equal_own_model']=ok
err=0
for f,a in [('Demo.lean',x) for x in (['0'],['1__0'],['_2'],['１'],['1','2'])]+[('Gain.lean',x) for x in (['20'],['1_','2'],['2','1__2'],['0','8','9'],['٢','09'])]:
    p=lean(src+f,*a); calls+=1; err+=p.returncode!=0 and 'Usage:' in p.stderr+p.stdout
res['driver_calls']=calls; res['usage_errors_of_10']=err
# extra own boundary points of the gain criterion
x=True
for n in (1,5,12,33):
    for g in (need[n]-1,need[n]): p=lean(src+'Gain.lean',str(n),str(g)); x&=p.returncode==0 and p.stdout.strip().endswith('spaced='+str(g>=need[n]).lower())
res['own_extra_gain_boundaries_ok']=x; res['own_extra_points']={n:need[n] for n in (1,5,12,33)}
res['pass']=res['strings']['mismatch']==0 and len(L)==37461 and res['standard_parser']['exit']==0 and res['scalars']['exit']==0 and 'checks=2224128' in res['scalars']['out'] and res['traces_equal_own_model'] and res['gain_equal_own_model'] and err==10 and calls==19 and x
json.dump(raw,open(O+'runtime_raw.json','w'),indent=1,ensure_ascii=False); json.dump(res,open(O+'runtime.json','w'),indent=1); print(json.dumps(res,indent=1,ensure_ascii=False)); sys.exit(not res['pass'])
