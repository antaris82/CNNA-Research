from fractions import Fraction as F
from itertools import product
checks=0
def ck(x):
    global checks
    assert x
    checks+=1
def run(r,u,inputs,a,q):
    # RadiativeContact.read, ClosedReturn.round_reads; no omitted coordinate used.
    bank=record=F(0)
    out=[]; states=[]; budgets=[]
    stock=r*r
    states.append((r,bank,record))
    budgets.append(stock)
    for v in inputs:
        k=u*v
        co,si=(1-k*k)/(1+k*k),2*k/(1+k*k)
        reserve,contact_bank=co*r-si*bank,si*r+co*bank
        drive=a*contact_bank-q*record
        bnext=a*drive-q*v
        fresh=q*drive+a*v
        rec=q*contact_bank+a*record
        nextstock=reserve*reserve+bnext*bnext+rec*rec
        ck(nextstock+fresh*fresh==stock+v*v)
        r,bank,record=reserve,bnext,rec
        stock=nextstock
        out.append(fresh);states.append((r,bank,record));budgets.append(stock)
    return out,states,budgets
for r,t,delay,tail,rot in product((F(-2),F(0),F(3,2)),(F(-1,2),F(1),F(2)),range(4),((F(0),F(0)),(F(1,3),F(-1,3)),(F(1,2),F(0))),((F(3,5),F(4,5)),(F(4,5),F(3,5)))):
    a,q=rot; u=1/t
    h=delay+8
    y=[F(0)]*(h+5);y[delay+1]=t
    x=y.copy();x[h]=tail[0];x[h+2]=tail[1]
    ox,sx,bx=run(r,u,x,a,q);oy,sy,by=run(r,u,y,a,q)
    ck(ox[:h]==oy[:h]);ck(sx[:h+1]==sy[:h+1])
    protected=sum(v*v for v in oy[:h])
    total_tail=sum(v*v for v in tail)
    for n in range(h,len(x)+1):
        new=sum(v*v for v in ox[h:n])
        ck(bx[n]+new+protected<=r*r+t*t+total_tail)
        ck(bx[n]+new<=total_tail+by[h])
    for n in range(h,len(x)):
        # Actual downstream joint bank and fresh gap; contact drive gap is the complementary square.
        db=sx[n+1][1]-sy[n+1][1]; do=ox[n]-oy[n]
        ck(db*db+do*do>=(x[n]-y[n])**2)
print('exact rational recurrence checks:',checks)
print('Signed matched pulse, two tail arrivals, fixed native rotation fixtures, exact protected budget and joint sensitivity.')
