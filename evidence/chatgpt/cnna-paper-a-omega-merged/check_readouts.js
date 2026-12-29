// Standalone ECMAScript. Run with Node.js or another ES2022 runtime.
// Integer arithmetic throughout. The pair [a,b] represents a + b*sqrt(D).
function paperAReadouts() {
    function check(ok, label) { if (!ok) throw new Error(label) }
    const phases = [[3n,4n,5n],[0n,1n,1n],[1n,0n,1n],[-1n,0n,1n],[-3n,4n,5n]]
    const rows = []
    for (let x = -2n; x <= 2n; x++)
        for (let y = -2n; y <= 2n; y++) rows.push([x, y])
    let signals=0, paths=0, packets=0
    for (const [c, a, d] of phases) for (const s of new Set([a, -a])) {
        check(c*c+s*s===d*d,'unit')
        for (const [u,v] of rows) for (const [w,t] of rows) {
            function scaledI(sign, y, x1, x2, y1, y2) {
                const r = c*x1+d*y1-sign*y*x2
                const i = y*x1+sign*(c*x2+d*y2)
                return r*r+i*i
            }
            const m = e => scaledI(e,s,u,v,w,t)
            const diff = m(1n)-m(-1n)
            check(diff===4n*d*s*(u*t-v*w),'tap determinant')
            check(m(1n)===scaledI(-1n,-s,u,v,w,t),'both signs')
            check(m(1n)===scaledI(-1n,s,w,t,u,v),'reverse taps')
            if (s===0n || u*t===v*w) check(diff===0n,'blindness')
            signals++
        }
        for (const e of [-1n,1n]) {
            const power = c*c+(s+e*d)**2n
            check(power===2n*d*(d+e*s),'ordered coordinate reading')
            for (let N=2n;N<=9n;N++) {
                let x=1n,y=0n,h=1n,total=0n
                for(let m=0n;m<N;m++) {
                    const sq=x*x+y*y+(-e*y)**2n+(e*x)**2n
                    check(sq===2n*h*h,'slot')
                    total=total*d*d+sq
                    ;[x,y]=[c*x-s*y,s*x+c*y]
                    h*=d
                }
                check(total===2n*N*(h/d)**2n,'packet')
                packets++
            }
        }
    }
    for (let q=2n;q<=7n;q++) for (let r=q+1n;r<=11n;r++) for (let k=1n;k<=5n;k++) {
        const pow=q**(2n*k), a=(r-q)*(pow-1n), b=(q+1n)*(r-1n)*pow
        check(a>0n&&a<b,'positive angle')
        const D=a*(b-a)
        const mul=([x,y],[z,w])=>[x*z+D*y*w,x*w+y*z]
        const add=([x,y],[z,w])=>[x+z,y+w]
        const sub=([x,y],[z,w])=>[x-z,y-w]
        const mm=(m,n)=>m.map(row=>[0,1].map(j=>add(mul(row[0],n[0][j]),mul(row[1],n[1][j]))))
        const O=[0n,0n],P=[[[1n,0n],O],[O,O]],Q=[[[a,0n],[0n,-1n]],[[0n,-1n],[b-a,0n]]]
        const eq=(x,y)=>x[0]===y[0]&&x[1]===y[1]
        const pp=mm(P,Q),qp=mm(Q,P)
        const C=pp.map((row,i)=>row.map((x,j)=>sub(x,qp[i][j])))
        const B=mm(C,C)
        check(eq(B[0][0],[-D,0n])&&eq(B[1][1],[-D,0n])&&eq(B[0][1],O)&&eq(B[1][0],O),'commutator')
        const H=[[[1n,0n],O],[O,[-1n,0n]]]
        const K=Q.map((row,i)=>row.map(([u,v],j)=>[2n*u-(i===j?b:0n),2n*v]))
        const R=mm(H,K)
        check(eq(R[0][0],[2n*a-b,0n])&&eq(R[1][0],[0n,2n]),'oriented step')
        const U=mm(P,mm(R,mm(R,P))),W=mm(P,mm(R,mm(P,mm(R,P))))
        check(eq(sub(U[0][0],W[0][0]),[-4n*D,0n]),'path return')
        const c=2n*a-b
        check(c*c+4n*D===b*b,'unit phase on path')
        // Scale the two intensities by 4*b^2 before expanding the squares.
        const level=e=>add([c*c,0n],mul([e*b,2n],[e*b,2n]))
        check(eq(add(level(1n),level(-1n)),[4n*b*b,0n]),'levels sum')
        check(eq(sub(level(1n),level(-1n)),[0n,8n*b]),'signed contrast')
        if(q===2n&&r===3n&&k===1n) {
            check(8n*a===b && 64n*D===7n*b*b,'smallest angle and square')
            check(8n*U[0][0][0]===b*b && 16n*W[0][0][0]===9n*b*b,'two return coefficients')
        }
        paths++
    }
    return {signals,packets,paths}
}
if (typeof console!=='undefined') console.log(paperAReadouts())
