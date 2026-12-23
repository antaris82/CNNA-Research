# Settling after a rotating train

For H12 let \(J\) count all started cells, including completed ones, on one arm. The unfilled fraction of those cells is \(D=J-M\). Each fresh cell reads the local mass immediately before the older lamps update. The results here concern the rotating preparation \(q_*\) and the raw normalized doses \(W=Y/P\) from the manuscript. A silent tick includes self-contact. There must be enough ready cells for all indicated ticks, including settling.

## Statement

For each finite \(g\ge1,\kappa\ge2\), consider the family of experiments in which the source sends \(n\) blocks, the captured input stops increasing, and both arms continue ticking to completion. The lengths \(n\) where the final count exceeds \(\lfloor W_i(n)\rfloor\) have positive lower density for each arm individually. At such lengths the final total is at least \(n\), exceeding the H6 reference total \(n-1\).

This is a statement about stopping lengths. No inference about the frequency of empty or multiple-completion blocks along an uninterrupted H12 run is needed. The two propagation settings only insert leading silent ticks and shift the stopping times when each arm receives its own final dose. Leading silence leaves a ready tape dark.

## Proof map

1. **Start count.** The H11 upper residual bound \(W-M\le1\) holds under H12 too. At \(u=r+d-1\le0\) the fresh response is zero and \(r'\le1\). At \(0<u\le1\) the fresh lamp is at least \(u\) for \(g\ge1\). The extra growth of older cells is nonnegative. Silent ticks cannot initiate further cells. Since \(M\le J\), \(J\ge W-1\). The positive, noninteger contact totals of the rotating train give \(J\ge\lfloor W\rfloor\). The ordinary lamp update leaves a completed lamp full. The finite positive-seed completion theorem for \(\kappa>1\) then identifies the settled count with \(J\).
2. **Target windows.** For \(h=+1\) in A and \(-1\) in B take \(k=2m-(1-h)/2\). Put \(\alpha=(2k-1)\phi\), \((c,s)=h(\cos\alpha,\sin\alpha)\), \(s>0\). The ideal cumulative law gives
   \[
   W_i(k)=m-\delta,\quad \delta=(1-h)/4+(3h/4-c)/\sqrt7,
   \quad w_i(k)=\frac{4-3s-\sqrt7c}{8},\quad
   w_i(k-1)=\frac{4-3s+\sqrt7c}{8}.
   \]
   The routine `angle` checks both windows in rational arithmetic. In A use \(c\in[.747,.748]\), \(s\in[.663,.665]\). In B use \(c\in[.570,.5715]\), \(s\in[.820,.822]\). Squaring verifies the sine enclosures and \(2.645751<\sqrt7<2.645752\). The resulting bounds are \(0<\delta<.002\), \(.002<w_i(k)<.005\), \(.35<w_i(k-1)<.55\), and the continuous early excess \(e=81w_i(k)/337-\delta\) has opposite strict signs at the two endpoints of each interval. For each fixed finite gain and finite integer \(L\ge0\), the angle condition
   \[
      0<e<1/(2000g(1+2\kappa)^L)
   \]
   therefore contains a nonempty open subarc. The parity subsequence rotates by \(4\phi\), with \(\phi/\pi\) irrational. This subarc is visited with positive frequency.
3. **Plateau and two starts.** The floor at endpoints \(k-1\) and \(k\) is \(m-1\). Unless one of those lengths already has excess starts, both have \(J=m-1\). Hence no new lamp started during block \(k-1\). Inactivity at its last tick implies that the old mass already satisfies \(M\ge m-1-\delta\). The total unfilled fraction is at most \(\delta\), so every positive lamp exceeds \(.998\) and becomes full at that very update for \(\kappa\ge2\). At block \(k\) the early positive lamp obeys \(l\le2ge\). For \(z=\min(1,\kappa l)\) and any extra silent tick,
   \[
      l'=l+(1-l)z(2-z)\le(1+2\kappa)l .
   \]
   Even after \(L\) such ticks it remains below \(.001\). The late dose increment exceeds \((256/337)\cdot .002>.001\), giving a strictly positive fresh excess. Thus \(J(k+1)\ge m+1\) but the floor is \(m\). Every target index produces an excess at one of three consecutive lengths. Any length is charged at most three times, proving the positive lower density. This applies to the original protocol and to a consistent family of prefixes with uniformly bounded padding between contacts.
4. **Total.** At every positive endpoint the floors sum to \(n-1\), and neither settled arm falls below its own floor. This uses the two-arm conservation and nonintegral cumulative weights.

## Avoiding an excess

An exact contact-by-contact criterion is available when \(J\) previously matches the floor. If the floor rises then the next dose starts one cell, since \(M\le J\) and the new cumulative amount strictly exceeds \(J+1\). If the floor stays fixed, then agreement persists precisely when
\[
 D_{\rm old}=J-M_{\rm old}\le J+1-W_{\rm new}.
\]
This is a criterion for agreement at every contact, stronger than agreement only at block endpoints. The simplest sufficient condition is to allow all positive lamps to reach one before every new dose. Each finite train admits such waits by the positive-seed completion result. The theorem rules out a uniform finite padding bound over all train lengths for the stated gains. Waiting changes the experimental protocol, and access to a completion decision for an arbitrary real state is a separate issue.

## Reproduction

Run `python3 settled.py` from this directory. The script checks the angle inequalities by fractions and three stopped runs using integer enclosures. With \(P=3033/1024\) and \(\kappa=2\) it gives

| Blocks \(n\) | Gain \(g\) | Floor A/B | Full at final contact A/B | Full after settling A/B | Additional local ticks A/B |
|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 1 / 2 | 0 / 2 | 2 / 2 | 1 / 0 |
| 346 | \(280P\) | 172 / 173 | 172 / 173 | 172 / 174 | 0 / 1 |
| 80,410 | \(1995P\) | 40,204 / 40,205 | 40,204 / 40,205 | 40,204 / 40,206 | 0 / 2 |

For the first run, \(W_A(3)=3/2-15\sqrt7/64\) and \(W_A(4)=2-15\sqrt7/256\). The early positive excess in block 3 is about 0.11186. After the late dose two A lamps are still partial. Both saturate on the very next silent tick.

To enclose the input, set \(d=2^{128}\), \(u=\lfloor\sqrt{63}d\rfloor\) and start from \((x,y)=(d,0)\). Each update applies the approximate rotation with rows \((d,-u)/(8d)\) and \((u,d)/(8d)\), rounding both coordinates down. The script checks \(x^2+y^2\le4d^2\) before the update. The error in applying the rounded coefficient is then at most \(1/4\) scaled unit in Euclidean norm. Coordinate rounding contributes less than \(\sqrt2\). The exact rotation is isometric, so after \(j\) steps the error is bounded by \(2j\). Doses enclose \((1\mp\sin(2j\phi))/2\) times the two shares. Subsequent lamp bounds use monotonicity on each nonsaturated interval. The code stops on every undecidable classification. Repeating with 224 bits gave identical counts.

The rational certificates and replay scripts are external to Lean. The arguments assume the H12 contact law. They do not identify a completion with a physical click.
