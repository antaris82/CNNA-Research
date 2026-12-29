// Run with node checks.mjs. No imports, files or network required.
function check(ok, where) {
    if (!ok) throw new Error(where)
}

// Paper B. Numerators of (a+b sqrt(3)) + i(c+d sqrt(3)).
function product([a,b,c,d], [e,f,g,h]) {
    return [a*e+3n*b*f-c*g-3n*d*h, a*f+b*e-c*h-d*g,
            a*g+3n*b*h+c*e+3n*d*f, a*h+b*g+c*f+d*e]
}
function equal(x,y) {
    return x.length === y.length && x.every((v,i) => v === y[i])
}
function square(x) { return product(x,x) }

const m = [0n,1n,1n,0n] // denominator 2, the other mode equals 1
const z = square(square(m)) // denominator 16
const w = square(z) // denominator 256
check(equal(z, [-8n,0n,0n,8n]), "phase")
check(equal(w, [-128n,0n,0n,-128n]), "doubled phase")

function binaryWindow(turn, sign) {
    let v = [1n,0n,0n,0n], den = 1n, H = 0n, first = null
    for (let n=0; n<=128; n++) {
        // L_n - R_n = H sqrt(3) / (2 * 64^n). Compare with the whole reserve.
        const locked = 3n*H*H > 4n
        if (locked && first === null) first = n
        check(locked === (n>=2 && sign!==0n) && (locked ? H*sign>0n : H===0n), "prefix "+n)
        if (n===2) check(H === sign*63n, "second prefix")
        if (n===8) {
            const t = 64n
            check(H === sign*63n*(t**6n-t**5n+t**3n-t**2n+1n), "cubic prefix")
        }
        check(v[2]===0n && (2n*v[3])%den===0n, "imaginary coefficient")
        H = 64n*H + 63n*((2n*v[3])/den)
        v = product(v, turn)
        den *= 256n
    }
    return first
}
const firstRight = binaryWindow(w,-1n)
const firstLeft = binaryWindow([w[0],w[1],-w[2],-w[3]],1n)
const firstUnit = binaryWindow([256n,0n,0n,0n],0n)
check(firstRight===2 && firstLeft===2 && firstUnit===null, "directions")
console.log("B PASS | q=2, n=0..128 | sibling first right 2 | conjugate first left 2 | unit tied")

// Paper C. Row-major BigInt matrices. Construct the star from its entries,
// without using the commutator formula. Vertex 0 is the centre.
function star(n) {
    const size = n+1
    const mk = f => Array.from({length:size*size}, (_,k) => f(Math.floor(k/size), k%size))
    const times = (a,b) => mk((i,j) => {
        let v = 0n
        for (let k=0;k<size;k++) v += a[i*size+k]*b[k*size+j]
        return v
    })
    const combine = (r,a,s,b) => a.map((v,k) => r*v+s*b[k])
    const comm = (a,b) => combine(1n,times(a,b),-1n,times(b,a))
    const data = Array.from({length:2**n}, (_,mask) => {
        const f = Array.from({length:size}, (_,i) => i===0 ? 0n : BigInt((mask>>(i-1))&1))
        const b = f.reduce((s,v)=>s+v,0n)
        const L = mk((i,j) => i===0 ? (j===0 ? b : -f[j]) :
                              j===0 ? -f[i] : i===j ? f[i] : 0n)
        const sigma = [-b,...f.slice(1)]
        const p = mk((i,j) => f[i]*f[j]*((i===j ? b : 0n)-1n)) // b P
        const scale = b===0n ? 1n : b*(b+1n)
        const S = combine(b,L,-(b+2n),p) // scale (Q-P)
        const I = combine(b,L,b,p)       // scale (Q+P)
        check(equal(times(S,S),I.map(v=>scale*v)), "stage square")
        return {b,L,sigma,S,scale}
    })
    let nested=0, zero=0, total=0, excluded=0
    for (const [i,A] of data.entries()) for (const [j,B] of data.entries()) {
        const D = data[i & ~j]
        const {b,L,S,scale} = B
        const K = comm(L,A.L)
        check(equal(K,mk((u,v)=>B.sigma[u]*A.sigma[v]-A.sigma[u]*B.sigma[v])), "wedge")
        const F = combine(1n,times(S,K),1n,times(K,S))
        const C = comm(L,D.L)
        check(equal(F,C.map(v=>scale*v)), "defect")
        const norm2 = F.reduce((s,v)=>s+v*v,0n)
        const d = D.b
        check(norm2===scale*scale*2n*b*d*(b+d+1n), "squared Frobenius norm")
        check((norm2===0n)===(b===0n || d===0n), "converse")
        if (d===0n) nested++
        if (norm2===0n) zero++
        else excluded++
        total++
    }
    return [total,nested,zero,excluded]
}
let counts = [0,0,0,0]
for (let n=1;n<=6;n++) {
    const c = star(n)
    counts = counts.map((v,k)=>v+c[k])
}
check(equal(counts,[5460,1092,1212,4248]),"coverage")
console.log("C PASS | n=1..6 | ordered pairs "+counts[0]+" | nested "+counts[1]+" | zero "+counts[2]+" | nonzero "+counts[3])

// Paper C, sections 1 and 2. Compute the Lie rank without using gains
// to generate the matrices. Work in the ordered frame Pw e, Pv e, Pw f, Pu f.
// The Gram matrix is multiplied by (x+1)(y+1)(z+1).
function gcd(u,v) {
    u = u<0n ? -u : u
    v = v<0n ? -v : v
    while (v!==0n) [u,v]=[v,u%v]
    return u
}
function primitive(row) {
    const d = row.reduce(gcd,0n)
    return d<=1n ? row : row.map(v=>v/d)
}
function bracket4(A,B) {
    return A.map((_,k)=>{
        const i=k-k%4, j=k%4
        let v=0n
        for (let t=0;t<4;t++) v+=A[i+t]*B[4*t+j]-B[i+t]*A[4*t+j]
        return v
    })
}
function lieRank(x,y,z) {
    const X=x+1n, Y=y+1n, Z=z+1n
    const m=X*y*Z, a=x*Y*Z, h=X*Y*z, t=X*Z
    const G = [[m,x*y*Z,t,X*z],[x*y*Z,a,x*Z,0n],
               [t,x*Z,m,X*y*z],[X*z,0n,X*y*z,h]]
    function action(p,q) {
        return G.flatMap((_,i)=>G[q].map((v,j)=>i===p ? v : i===q ? -G[p][j] : 0n))
    }
    const basis=[]
    function insert(v) {
        for (const [k,u] of basis) {
            const c=v[k]
            if (c!==0n) v=primitive(v.map((w,i)=>w*u[k]-c*u[i]))
        }
        const k=v.findIndex(c=>c!==0n)
        if (k!==-1) basis.push([k,primitive(v)])
    }
    // Subtracting a multiple of the first vector of a simple pair from
    // the second vector leaves its skew action unchanged.
    insert(action(0,1))
    insert(action(2,3))
    for (let i=1;i<basis.length;i++) {
        for (let j=0;j<i;j++) insert(bracket4(basis[i][1],basis[j][1]))
    }
    return basis.length
}
let fours=0, sixes=0
for (let x=1n;x<=8n;x++) for (let y=2n;y<=9n;y++) for (let z=1n;z<=8n;z++) {
    const rank = lieRank(x,y,z)
    const X=x+1n,Z=z+1n
    const countsAgree = y*Z+X*Z+X*y===X*y*Z
    check(rank===(countsAgree?4:6),"shell "+[x,y,z])
    if (rank===4) fours++
    else sixes++
}
check(fours===10 && sixes===502, "shell ranks")
console.log("C PASS | shell ranks | x,z=1..8, y=2..9 | rank 4: "+fours+" | rank 6: "+sixes)

// Paper C, section 9.1. Test the Zorn product against Hamilton multiplication.
// The two sign parameters are varied independently.
function dot(u,v) { return u.reduce((s,a,i)=>s+a*v[i],0n) }
function cross([a,b,c],[d,e,f]) { return [b*f-c*e,c*d-a*f,a*e-b*d] }
function plus(u,v) { return u.map((x,i)=>x+v[i]) }
function conj([a,b,c,d]) { return [a,-b,-c,-d] }
function ham([a,b,c,d],[e,f,g,h]) {
    return [a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e]
}
function phi([a,...v],[b,...w]) {
    return [a+b,...v.map((q,i)=>w[i]-q),...plus(v,w),a-b]
}
function norm(Z) { return Z[0]*Z[7]-dot(Z.slice(1,4),Z.slice(4,7)) }
function zorn(Z,T,s,t) {
    const x=Z.slice(1,4),y=Z.slice(4,7),u=T.slice(1,4),v=T.slice(4,7)
    return [Z[0]*T[0]+dot(x,v),
            ...cross(y,v).map((w,i)=>Z[0]*u[i]+T[7]*x[i]+s*w),
            ...cross(x,u).map((w,i)=>T[0]*y[i]+Z[7]*v[i]+t*w),
            Z[7]*T[7]+dot(y,u)]
}
const units=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>i===j?1n:0n))
let failures=[]
for (const s of [-1n,1n]) for (const t of [-1n,1n]) {
    let bad=0
    for (const P of units) for (const Q of units) {
        const h=P.slice(0,4), k=P.slice(4), u=Q.slice(0,4), v=Q.slice(4)
        const A=phi(h,k), B=phi(u,v)
        const expected=phi(plus(ham(h,u),ham(conj(v),k)),plus(ham(v,h),ham(k,conj(u))))
        const observed=zorn(A,B,s,t)
        if (!equal(observed,expected)) bad++
        check(norm(A)===dot(h,h)-dot(k,k),"split norm")
        if (s===-1n && t===1n) check(norm(observed)===norm(A)*norm(B),"norm product")
    }
    failures.push(bad)
}
check(equal(failures,[24,0,24,24]),"Zorn sign controls "+failures)
console.log("C PASS | Zorn doubling | failures per 64 basis pairs (--,-+,+-,++): "+failures)
