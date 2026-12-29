function exactCases(){
    let series=0,powers=0,divisions=0,halvings=0
    const check = (v,m) => {if(!v) throw Error(m)}
    for(let i=0n;i<=12n;i++) for(let p=-12n;p<=12n;p++){
        const a=i*i-p*p,b=2n*i*p,c=i*i+p*p
        if(!c)continue
        check(a*a+b*b===c*c,'unit')
        series++
        const d=2n*(c-a)
        if(a>=0n && a*a>=b*b){
            const x=4n*b*b, y=d*c, den=c*c
            check(x*den+y*y===4n*y*den,'halving')
            check(x-3n*y>=0n && 8n*y*y<=x*x,'nesting')
            halvings++
        }
        let x=1n,y=0n,q=1n
        for(let j=0n;j<=36n;j++){
            const l=2n*(q-x)
            const v=j*j*d
            check(l*c<=v*q && v*q*c<=l*c*c+v*v*q,'power bound')
            ;[x,y]=[a*x-b*y,a*y+b*x]
            q*=c
            powers++
        }
    }
    for(let n=1n;n<=127n;n++){
        let m=1n/n,r=1n%n
        for(let k=0n;k<=48n;k++){
            check(m*n+r===(1n<<k)&&r>=0n&&r<n,'division')
            const t=r+r
            m=m+m+(t>=n?1n:0n)
            r=t>=n?t-n:t
            divisions++
        }
    }
    return {series,powers,divisions,halvings}
}

function geometryCheck(){
    const d = t => 4 * Math.sin(t / 2)**2
    let examples=0,steps=0,maxDefect=0,lower=0,upper=0
    const tol=1e-12
    for (let r=-128;r<=128;r++) {
        const a = Math.PI*r/128, A=a*a
        for (let n=2;n<=257;n++) {
            const x=d(a/n), y=d(a/(2*n)), e=n*n*x, f=4*n*n*y
            const bound=e*x, next=f*y
            maxDefect=Math.max(maxDefect, Math.abs(x+y*y-4*y))
            lower=Math.max(lower,e-A)
            upper=Math.max(upper,A-e-bound)
            if (e>f+tol || e>A+tol || A>e+bound+tol ||
                f+next>e+bound+tol || next+next>bound+tol ||
                Math.abs(x+y*y-4*y)>tol) throw Error([a,n].join(','))
            examples++
        }
        for (let k=0;k<15;k++) {
            const q=2**(k+1), n=q*q, t=a/n, T=n/(q*q), S=q*q*n*d(t)
            if(Math.abs(T*(1+Math.cos(t))*S - 2*(n*Math.sin(t))**2)>tol) throw Error('tangent')
            steps++
        }
    }
    const tests=[
        ['wrong root',3*d(2*Math.PI/3),9],
        ['identity',3*d(0),0],
        ['half A',2*d(Math.PI/2),4],
        ['half B',2*d(-Math.PI/2),4],
        ['unequal',d(0)+d(Math.PI),4]
    ]
    for(const [name,x,y] of tests) if(Math.abs(x-y)>tol)throw Error(name)
    return {examples,steps,maxDefect,lower,upper,tol,edgeCases:tests.length}
}

function directedCases(){
    const counts=[1,2,3,4,5,6,7,9,10,12,17,29,53,71,128]
    const d = a => 4*Math.sin(a/2)**2
    const tol=2e-10
    let seed=711, paths=0,moduli=0,maxMismatch=0,maxBudgetRatio=0
    const sample=() => ((seed= (Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)
    for(let i=-16;i<=16;i++)for(const n of counts){
        const theta=Math.PI*i/16, t=theta/n, m=n*d(t), E=n*m, A=theta*theta
        if(E>A+tol||A-E>A*A/(n*n)+tol)throw Error('polygon enclosure')
        const y=n*Math.sin(t),s=4*n*n*(A-y*y),v=4*n*n*(E-y*y)
        if(Math.abs(v-E*E)>2e-8||s < -2e-8||s>5*A*A+2e-8)throw Error('ordinate')
        for(let l=0;l<=14;l++){
            const D=2**(2*(l+3)), a=Math.floor(D/n)*theta/D
            const bound=2**(-l)
            const err=Math.max(Math.abs(Math.cos(a)-Math.cos(t)),Math.abs(Math.sin(a)-Math.sin(t)))
            if(err>bound+tol)throw Error('root approximation')
            maxBudgetRatio=Math.max(maxBudgetRatio,err/bound)
            moduli++
        }
        for(let j=0;j<20;j++){
            let v=0,sum=0,q=0,oldX=0,oldY=0
            for(let k=1;k<=n;k++){
                const w=k===n?theta+2*Math.PI*((j%7)-3):Math.PI*(2*sample()-1)
                sum+=d(w-v)
                const x=Math.cos(w)-Math.cos(k*t), y=Math.sin(w)-Math.sin(k*t)
                q+=2*Math.cos(t)*(x*x+y*y)-2*(oldX*x+oldY*y)
                oldX=x
                oldY=y
                v=w
            }
            if(sum+tol<m||Math.abs((sum-m)-q)>tol)throw Error('path comparison')
            maxMismatch=Math.max(maxMismatch,Math.abs(sum-m-q))
            paths++
        }
    }
    let costs=[]
    for(let q of [4,16,128,4096]){
        const n=q*q/8, L=(1-1/q)/(q*q), loss=8*L*(1-L), delta=loss*(2-loss)
        const cost=n*(loss*loss+(1-loss)*d(1/n))/delta
        const emitted=-Math.expm1(n*Math.log1p(-delta))
        costs.push([q,n,...[q*q*delta,emitted,cost].map(x=>x.toFixed(6))])
    }
    return {paths,moduli,maxMismatch,maxBudgetRatio,costs,tol}
}

console.log(JSON.stringify({exact:exactCases(),floating:geometryCheck(),directed:directedCases()}))
