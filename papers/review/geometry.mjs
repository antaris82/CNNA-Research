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

console.log(JSON.stringify({exact:exactCases(),floating:geometryCheck()}))
