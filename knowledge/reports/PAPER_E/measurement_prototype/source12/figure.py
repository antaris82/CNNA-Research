"""Generate the signed bias trace and direction inset in Section 9.9."""
from fractions import Fraction as Q
import math
from check_pilot import positives


def diagram():
    pos={t for t,_,_ in positives(32)}
    assert pos=={4,8,13,17,21,26,30}
    print(r"\begin{center}\begin{tikzpicture}[x=0.37cm,y=1cm]")
    print(r"\draw[muted,thin] (-.45,0)--(31.45,0);")
    print(r"\node[anchor=east,text=ink,font=\small] at (-.65,0) {$s_t$};")
    print(r"\node[anchor=east,text=ink,font=\small] at (-.65,-1.89) {$y_k$};")
    u,v,j=0,1,0
    for t in range(32):
        a=Q(7*u*v,2**(2*t+3))
        active=a>0
        assert active==(t in pos) and (not active or 54*a>=1)
        col='sea' if active else 'muted!62'
        print(r"\draw["+col+r",line width=2.8pt] ("+str(t)+",0)--("+str(t)+f",{float(a)*1.24:.6f});")
        if active:
            print(r"\node[font=\scriptsize,text=sea] at ("+str(t)+",.39){"+str(t)+"};")
            print(r"\draw[sea,thin] ("+str(t)+r",-1.89) circle[radius=.3cm];")
            theta=-math.pi/4+j*math.acos(-.75)
            print(r"\draw[ink,->,line width=.75pt] ("+str(t)+",-1.89)--("+f"{t+.74*math.cos(theta):.6f},{-1.89+.274*math.sin(theta):.6f}"+");")
            print(r"\node[text=ink,font=\scriptsize] at ("+str(t)+",-2.44){"+str(j)+"};")
            j+=1
        u,v=v,-3*v-4*u
    print(r"\end{tikzpicture}\par\small\color{muted}Raw steps $0$--$31$ at $K_s=54$. Positive controls (green) are labelled by step $t$.\\ Arrows show the emitted directions for $q=q_*$, labelled by delivery index $k$.\end{center}")


if __name__=="__main__":
    diagram()
