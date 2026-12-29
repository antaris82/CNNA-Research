function dividedAngleCheck(){
    const unit=(x,y)=>{const d=Math.hypot(x,y);return [x/d,y/d]}
    const mul=([a,b],[c,d])=>unit(a*c-b*d,a*d+b*c)
    function half([a,b],eta){
        if(a<0){
            const d=eta*Math.sqrt((1-a)/2)
            return unit(b/(2*d),d)
        }
        const c=Math.sqrt((1+a)/2)
        return unit(c,b/(2*c))
    }
    function root(z,n,eta){
        if(n===1)return z
        let v=z,w=[1,0],rem=1
        for(let k=1;k<=72;k++){
            v=half(v,eta)
            rem*=2
            if(rem>=n){
                rem-=n
                w=mul(w,v)
            }
        }
        return w
    }
    const alpha=([a,b])=>Math.atan2(Math.abs(b),a)/Math.PI
    let trials=0,comparisons=0,err=0,defect=0
    for(const [j,k] of [[1,0],[0,1],[1,1],[1,1e-10],[1e-10,1],...Array.from({length:51},(_,j)=>[j+1,51-j])]){
        for(const eta of [-1,1]){
            const z=unit(j*j-k*k,eta*2*j*k)
            for(const n of [1,2,3,4,5,7,8,9,13,31,32,63,100,257,1001,10007]){
                trials++
                const w=root(z,n,eta)
                const delta=Math.abs(n*alpha(w)-alpha(z))
                if(delta>5e-11||eta*w[1]<-1e-15)throw Error('angle '+[j,k,n,eta,delta])
                err=Math.max(err,delta)
                let v=w
                for(const r of [2,4,8,16]){
                    v=half(v,eta)
                    const m=n*r
                    const x=root(z,m,eta)
                    const diff=m*Math.hypot(x[0]-v[0],x[1]-v[1])
                    if(diff>5e-9)throw Error('refinement '+[j,k,n,eta,diff])
                    defect=Math.max(defect,diff)
                    comparisons++
                }
            }
        }
    }
    const wrongRoot=unit(-1,Math.sqrt(3))
    if(Math.abs(3*alpha(wrongRoot)-2)>1e-12||Math.abs(3*alpha(wrongRoot)-alpha([1,0]))<1)throw Error('long root')
    return {trials,comparisons,err,defect}
}

console.log(JSON.stringify(dividedAngleCheck()))
