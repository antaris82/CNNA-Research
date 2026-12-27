from fractions import Fraction as F
from collections import Counter
c=Counter()
def ck(label,value):
 assert value,label
 c[label]+=1
for b in range(256):
 lam=F(b+1,(b+2)**3)
 a=1-8*lam*(1-lam)
 z=16*lam*(1-lam)*(1-2*lam)**2
 first=a*(1+z); second=-(first+z*z)
 B=3+2*z; L=first*first; R=second*second; t=L/2
 ck('native_rotation',a*a+z==1 and 0<z<1 and a>0)
 ck('two_inlet_costs',0<L<R and L+R<=B)
 ck('derived_test_threshold',0<t<L<R and 2*t<=B)
 ck('local_debit',z>0 and z-z**3>0)
 ck('unfunded_donor_countercheck',(a+z*z)**2>0 and -z**3<0)
 ck('full_archive_residual',B-L-R>=0)
 for t in (L,R,B/2,B/2+F(1,100),B):
  ck('majority_exclusion',not (2*t>B and t<=L and t<=R))
for a in range(1,31):
 for b in range(31):
  k=F(5,7); L=k*a*a;R=k*b*b;B=L+R
  q=B/2+F(1,100)
  ck('calibrated_exact_budget',not(q<=L and q<=R))
  if a==b:ck('balanced_stall',not(q<=L) and not(q<=R))
  if b==0:ck('asymmetric_progress',B>0 and B<2*L and L>=B and R<B)
print(dict(c));print('TOTAL',sum(c.values()),'PASS (exact rational controls; no additional Lean or physical proof)')
