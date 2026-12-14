import sympy as s
c,d,x,y,t,u,v=s.symbols('c d x y t u v')
checks=[((c*x-d*y)**2+d*(x+c*y)**2,(c*c+d)*(x*x+d*y*y)),((u+t*v)**2+(v-t*u)**2,(u*u+v*v)*(1+t*t)),((u+t*v)**2-t*t*(u*u+v*v),u*(u*(1-t*t)+2*t*v)),((u*(1-t*t)+2*t*v)**2+(v*(1-t*t)-2*t*u)**2,(u*u+v*v)*(1+t*t)**2)]
for a,b in checks: assert s.expand(a-b)==0
print('4 polynomial identities PASS')
