function tests() {
  let failed=[], log={}, bad=(s)=>{if(failed.length<8)failed.push(s)};
  let n1=0,n2=0,n3=0,n4=0,n5=0,grid=0,tie=0,maxLoss=0;
  for(let n=1;n<=13;n++)for(let m=1;m<=13;m++)for(let u=0;u<=Math.min(m,n)*16;u++){
    let N=BigInt(n),M=BigInt(m),U=BigInt(u),A=16n*N,B=16n*M;
    if((B-U)**M*A**N*A*A > B**M*((A-U)**N*A*A+N*U*U*A**N))bad(['mesh',m,n,u]);
    n1++;
  }
  for(let q=2;q<=1536;q++){
    let Q=BigInt(q),J=Q**3n,l=Q-1n,A=J*J-8n*l*(J-l),D=J**4n-A*A;
    if(D!==16n*l*(J-l)*(J-2n*l)**2n|| A*8n<J*J||A>=J*J|| D*Q*Q< J**4n||D*Q*Q>16n*J**4n)bad(['loss',q]);
    n2++;
    for(let n of [0,1,2,q,Math.floor(q*q/8),q*q,4*q*q,100*q*q]) {
      let N=BigInt(n),r=Number(D)/Number(J**4n),x=n*r;
      for(let y of [0,x,1,16*n/(q*q),x*.99,x*1.1]){
        let f=-Math.expm1(n*Math.log1p(-r)),g=-Math.expm1(-y),e=Math.abs(x-y)+n*r*r;
        let delta=Math.abs(f-g)-e;if(delta>2e-15)bad(['window',q,n,y,delta]);
        maxLoss=Math.max(maxLoss,delta); n3++;
      }
      for(let V of [0n,1n,17n,123457n]){
        let U=Q*Q*N*(J*J-A)**2n+A*J*J*V,K=D*Q*Q;
        if(U<0n||U*Q*Q>K*(64n*N+Q*Q*V)||V*K>128n*U)bad(['budget',n,q,String(V)]);
        n4++;
      }
    }
  }
  for(let n=1;n<=5;n++){
    let cost=t=>4*Math.sin(t/2)**2;
    let rec=(k,z,b)=>{if(!k){let v=Math.abs(((z+6+120)%12)-6),opt=n*cost(Math.PI*v/(6*n));grid++; if(b+1e-12<opt)bad(['angle',n,z,b,opt]);if(v===6&&n===2&&Math.abs(b-opt)<1e-12)tie++;return}
    for(let s=-6;s<=6;s++)rec(k-1,z+s,b+cost(Math.PI*s/6))};rec(n,0,0)
  }
  for(let n=1;n<=1024;n++)for(let j=0;j<=32;j++){
    let t=j*Math.PI/32,u=t/n,a=n*n*4*Math.sin(u/2)**2;
    if(Math.abs(a-t*t)>t*t*u*u+1e-13)bad(['small',t,n]); n5++
  }
  let table=[4,16,128,4096].map(q=>{let n=q*q/8,l=(q-1)/q**3,a=1-8*l*(1-l),r=16*l*(1-l)*(1-2*l)**2;return [q,n,...[q*q*r,-Math.expm1(n*Math.log1p(-r)),n/r*((1-a)**2+4*a*Math.sin(1/(2*n))**2)].map(v=>v.toFixed(6))]});
  let want=['4&2&9.393494&0.829508&0.971143','16&32&14.726948&0.849823&1.001273','128&2048&15.870194&0.862583&1.000029','4096&2097152&15.996089&0.864599&1.000000'];
  if(table.some((r,i)=>r.join('&')!==want[i]))bad('table');
  return {exactMesh:n1,exactWidth:n2,exactBudget:n4,floatingWindow:n3,maxWindowOvershoot:maxLoss,angleGrid:grid,antipodalTwoStepTies:tie,smallAngle:n5,table,failed};
}
const result = tests();
console.log(JSON.stringify(result,null,2));
if (result.failed.length) throw Error("Counterexample");
