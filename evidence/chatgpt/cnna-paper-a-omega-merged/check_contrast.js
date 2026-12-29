"use strict";
function ensure(b, label) { if (!b) throw new Error(label); }
function abs(x) { return x < 0n ? -x : x; }
function gcd(a,b) { while(b) [a,b]=[b,a%b]; return abs(a); }
function Q(n,d=1n) {
  ensure(d!==0n, "zero denominator");
  const h=gcd(n,d)*(d<0n?-1n:1n);
  return [n/h,d/h];
}
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d);
const sub=([a,b],[c,d])=>Q(a*d-b*c,b*d);
const mul=([a,b],[c,d])=>Q(a*c,b*d);
const div=([a,b],[c,d])=>Q(a*d,b*c);
const lt=([a,b],[c,d])=>a*d<b*c;
const eq=([a,b],[c,d])=>a*d===b*c;
const one=Q(1n),three=Q(3n),four=Q(4n),best=Q(3n,4n);
function angle(q,r,k) {
  ensure(q>=2n && q<r && k>0n, "inadmissible index");
  const p=q**(2n*k);
  return Q((r-q)*(p-1n),(q+1n)*(r-1n)*p);
}
const signal=x=>mul(four,mul(x,sub(one,x)));
function secant(x,y){return div(sub(y,x),sub(signal(y),signal(x)));}
const pool=[],widths=new Set();
for(let q=2n;q<=9n;++q) for(let r=q+1n;r<20n;++r) {
  const values=[]; let sum=Q(0n);
  for(let k=1n;k<=6n;++k) {
    const x=angle(q,r,k), z=signal(x);
    sum=add(sum,Q((r-q)*(q-1n),q**(2n*k)*(r-1n)));
    ensure(eq(sum,x), "geometric sum");
    ensure(lt(Q(0n),x)&&lt(x,Q(1n,q+1n)), "angle cap");
    ensure(eq(signal(sub(one,x)),z),"complementary root");
    const a=Q(r-q,(q+1n)*(r-1n)),g=sub(sub(one,a),x);
    ensure(eq(sub(signal(a),z),mul(mul(four,g),div(a,Q(q**(2n*k))))),"signal tail");
    pool.push([...x,...z]); values.push(z);
  }
  const key=values.slice(0,2).join(":");
  ensure(!widths.has(key),"matched pair collision"); widths.add(key);
}
let comparisons=0,equal=0;
for(let i=0;i<pool.length;++i) for(let j=0;j<i;++j){
  const [a,b,c,d]=pool[i],[e,f,g,h]=pool[j];
  const X=4n*abs(a*f-e*b)*d*h, Z=3n*abs(c*h-g*d)*b*f;
  ensure(X===0n ? Z===0n : X<Z, "strict upper bound");
  if(X===0n) equal++; comparisons++;
}
const samples=[];
let witnesses=0;
for(let n=1n;n<=192n;++n) {
  const m=2n**n,r=m+2n,x=angle(2n,r,n),y=angle(2n,r,n+1n),ratio=secant(x,y);
  ensure(eq(mul(three,x),Q(m-1n,m)), "diagonal");
  ensure(lt(x,y)&&lt(Q(3n*m,4n*(m+2n)),ratio)&&lt(ratio,best), "secant bracket");
  if([1n,4n,8n,16n].includes(n)){
    let [a,b]=ratio;
    let digits=((2000000n*a+b)/(2n*b)).toString().padStart(6,"0");
    samples.push([Number(n),Number(r),"0."+digits]);
  }
  const L=sub(best,Q(1n,m)),a=div(add(L,best),Q(2n));
  const delta=div(sub(three,mul(four,a)),three);
  let u=1n;
  while(!lt(Q(2n,2n**u),delta))++u;
  const R=2n+2n**u,X=angle(2n,R,u),Y=angle(2n,R,u+1n);
  ensure(lt(mul(a,sub(signal(Y),signal(X))),sub(Y,X))&&lt(L,a), "finite witness");
  witnesses++;
}
ensure(samples.map(t=>t[2]).join(",")==="0.400000,0.668305,0.744194,0.749977","table");
const c=Q(-3n,4n);
ensure(eq(div(add(one,c),Q(2n)),Q(1n,8n)),"parallel readings");
ensure(eq(signal(angle(2n,3n,1n)),Q(7n,16n)),"A to E phase");
for (let q=2n;q<=9n;++q)for(let k=1n;k<=6n;++k) {
  let loss=Q(1n,q**(2n*k));
  let upper=mul(Q(2n,2n**(2n*k)),sub(one,Q(1n,q)));
  ensure(!lt(upper,loss)&&(q!==2n || eq(upper,loss)),"singleton product");
}
console.log(JSON.stringify({status:"PASS",arithmetic:"exact BigInt",angles:pool.length,matchedWidthPairs:widths.size,comparisons,equalAnglePairs:equal,strictPairs:comparisons-equal,adjacentDepthWitnesses:witnesses,table:samples},null,2));
