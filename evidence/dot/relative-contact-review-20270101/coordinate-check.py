from fractions import Fraction as F
c,d,w=F(-3,4),F(7,32),F(7,64)
count=0
for i in range(-20,21):
 for j in range(-20,21):
  x,m=F(i,7),F(j,11)
  z=-m/8
  u,M=c*x+d*m,-2*x+c*m
  assert (u,-M/8)==(c*x-F(7,4)*z,x/4+c*z)
  assert x*x+7*z*z==u*u+7*(-M/8)**2==x*x+w*m*m
  count+=1
print(count,'CL288 rational chart conjugacy controls PASS (coordinate identity only)')
