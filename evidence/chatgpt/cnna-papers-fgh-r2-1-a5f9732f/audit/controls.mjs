const run = ()=>{
const ensure=(test,label)=>{if(!test)throw Error(label)}, report={},close=(x,y)=>Math.abs(x-y)<1e-10
let n=0
for(let x=-25;x<=25;x++)for(let y=-25;y<=25;y++){let u=x+y,v=y-x;ensure(u*u+v*v===2*(x*x+y*y)&&v===-(x-y),'input');for(let [a,b] of [[-3,1],[0,1],[1,0]]){let X=a*x-b*y,Y=b*x+a*y;ensure(a*u-b*v===X+Y&&b*u+a*v===Y-X,'commutation')}n++}
report.F_coordinate_tests=n
let qlist=[]
for(let q of [2,3,10,100,1000,10000]){
let delta=Math.asin(1/q)-Math.asin(Math.sqrt((q-2)/q)/q),lambda=(q-1)/q**3,R=(1-8*lambda*(1-lambda))**2
function plus(k){let angle=2*k*delta,A=1-R*Math.cos(angle),B=R*Math.sin(angle);return (1+(1-R)*B/(A*A+B*B))/2}
qlist.push({q:q,scaled:4*q*q*delta,correct:plus(4),full_angle_control:plus(8)})
}
ensure(Math.abs(qlist.at(-1).correct-.7)<.0001&&Math.abs(qlist.at(-1).full_angle_control-.75)<.0001,'angle')
report.F_infinite_window_control=qlist
let funds=0
for(let k=1;k<1000;k++){let g=k/1000,a=Math.sqrt(1-g*g),y=-a*(1+g*g)-g**4,z=-a-g**4;ensure(y!==z&&Math.min(y*y,z*z)>a*a/2&&g*g-g**6>0&&-(g**6)<0,'funded');funds++}report.F_separate_debits=funds
let mult=0
for(let q=2n;q<=50n;q++)for(let N=1n;N<=16n;N++){let Z=0n,W=0n;for(let j=0n;j<N;j++){let base=q**(2n*(N-j));Z+=(q-1n)*q**j*base;W+=q**j*base}ensure(Z===(q-1n)*W&&Z===q*(q**(2n*N)-q**N),'multiplicity');mult++}report.G_exact_denominator_cleared_tests=mult
let num=0
for(let i=-40;i<=40;i++)for(let j=-40;j<=40;j++){let x=i/10,z=j/10,L=(x+1)**2+(z-1)**2,R=(x-1)**2+(z-1)**2;ensure(close((L+R)/2,1+x*x+(z-1)**2)&&Math.max(L,R)>=1,'squared');num++}
report.H_squared_tolerance_tests=num
let v=[2,-4,1,7,-5];ensure(v.reduce((s,x)=>s+(x/2)**2,0)===v.reduce((s,x)=>s+x*x,0)/4,'half')
report.H_discrepancy_scale='d/2 inside squared samples'
let depth=[]
for(let P of [20,100,1000,10000]){let u=(P-1)/P**3,r=(1-8*u*(1-u))**2;let d=L=>(1-r**L)/4;depth.push({P,linear:d(P),quadratic:d(P*P),limiting_quadratic:(1-Math.exp(-16))/4})}
ensure(depth.at(-1).linear<0.0005&&Math.abs(depth.at(-1).quadratic-depth.at(-1).limiting_quadratic)<1e-8,'depth');report.H_bank_term=depth
return report
}
console.log(JSON.stringify(run(), null, 2))
