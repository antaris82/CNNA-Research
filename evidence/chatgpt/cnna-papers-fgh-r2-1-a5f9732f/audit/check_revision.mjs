function verifyRevision() {
    const ensure = (ok, msg) => { if (!ok) throw Error(msg) }
    const transpose = a => a[0].map((_, i) => a.map(row => row[i]))
    const dot = (x, y) => x.reduce((s, v, j) => s + v * y[j], 0)
    const apply = (a, v) => a.map(r => dot(r, v))
    const times = (a, b) => a.map(row => transpose(b).map(col => dot(row, col)))
    const same = (x, y) => JSON.stringify(x) === JSON.stringify(y)
    const id = [[1,0,0],[0,1,0],[0,0,1]]
    const i = [[1,0,0],[0,-1,0],[0,0,-1]]
    const j = [[-1,0,0],[0,1,0],[0,0,-1]]
    const base = [[0,0,1],[0,-1,0],[1,0,0]]
    const cuts = [i,j,base]
    for (const a of cuts) {
        ensure(same(times(a,a),id) && same(transpose(a),a),'involution')
    }
    ensure(same(times(i,j),times(j,i)), 'disjoint coordinate reflections')
    const forward = times(base,times(j,i))
    const backward = times(i,times(j,base))
    ensure(same(transpose(forward),backward),'reverse equals inverse')
    const word = v => cuts.reduce((y, r) => apply(r, y), v)
    let tests = 0, different = 0
    for (let x = -4; x <= 4; x++) for (let y = -4; y <= 4; y++) for (let z = -4; z <= 4; z++) {
        const v = [x,y,z]
        ensure(same(word(v),apply(forward,v)), 'order')
        ensure(dot(word(v),word(v)) === dot(v,v), 'isometry')
        tests++
        if (!same(word(v),apply(backward,v))) different++
    }
    ensure(different > 0,'negative control')
    const endpoint = { real: -1/2, imaginary: Math.sqrt(3)/2 }
    const angle = 4 * (Math.asin(1/2) - Math.asin(0))
    ensure(Math.abs(Math.cos(angle)-endpoint.real)<1e-14 &&
        Math.abs(Math.sin(angle)-endpoint.imaginary)<1e-14,'endpoint')
    const depth = []
    for (const eps of [0.01,0.125,0.25,1]) {
        const bound = -Math.expm1(-8*eps)
        for (const P of [100,1000,10000,100000]) {
            const lambda = (P-1)/(P*P*P)
            const a = 8*lambda*(1-lambda)
            const gain = n => -Math.expm1(2*n*Math.log1p(-a))
            const low = gain(Math.floor(eps*P*P/2))
            const high = gain(Math.ceil(eps*P*P))
            ensure(0<=low && low<=high && high<=1,'gain monotonicity')
            if (P === 100000) {
                ensure(Math.abs(low-bound)<1e-5,'asymptotic control')
                depth.push({eps,low,bound})
            }
        }
    }
    return {
        word: {integer_tests:tests,reverse_different:different,
            input:[1,0,0],left_to_right:word([1,0,0]),reversed:apply(backward,[1,0,0])},
        binary_phase:endpoint,subsequence_lower_bound:depth
    }
}
console.log(JSON.stringify(verifyRevision(),null,2))
