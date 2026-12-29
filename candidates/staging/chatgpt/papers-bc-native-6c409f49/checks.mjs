import {readFileSync} from "node:fs"
const source = readFileSync(new URL("./PaperCStageDefect.lean", import.meta.url), "utf8")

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

function verifyCertificates(source) {
    const proofs = [...source.matchAll(/\(show polyCheck\s+([^=]+?)\s*=\s*true\s+from by decide \+kernel\)/g)]
    if (proofs.length!==5) throw Error("certificate count")
    for (const [k,p] of proofs.entries()) {
        const input = p[1].replace(/vv i(\d)/g,"$1").replaceAll("PE.one","I")
        const t = input.replace(/\s+/g,"").split("")
        let j=0
        function atom() {
            const c=t[j++]
            if (c==="-") return atom().map(([m,v])=>[m,-v])
            if (c==="(") {
                const terms=add()
                if (t[j++]!==")") throw Error("unbalanced")
                return terms
            }
            if (c==="I") return [["",1n]]
            if (c && /^[xy0-9]$/.test(c)) return [[c,1n]]
            throw Error("token "+c)
        }
        function mul() {
            let a=atom()
            while (t[j]==="*") {
                j++
                const b=atom()
                a=a.flatMap(([x,s])=>b.map(([y,v])=>[[...x+y].sort().join(""),s*v]))
            }
            return a
        }
        function add() {
            let a=mul()
            while (t[j]==="+") {
                j++
                a=a.concat(mul())
            }
            return a
        }
        const left=atom(), right=atom(), residual=new Map()
        if (j!==t.length) throw Error("trailing tokens")
        for (const [m,v] of left.concat(right.map(([m,v])=>[m,-v]))) {
            residual.set(m,(residual.get(m)??0n)+v)
        }
        if ([...residual.values()].some(v=>v!==0n)) throw Error("false identity "+(k+1))
        console.log("PASS | C polyCheck "+(k+1)+" | "+left.length+" and "+right.length+" expanded terms")
    }
}
verifyCertificates(source)
