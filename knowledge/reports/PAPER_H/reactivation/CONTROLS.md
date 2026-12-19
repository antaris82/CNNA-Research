# Exact finite check of reactivation and the two-read rule

Run `python3 -I -B controls/reactivation.py` from this directory. The [script](controls/reactivation.py) uses only the Python standard library. All scalar arithmetic uses rational fractions.

The check constructs a positive definite Gram matrix in the ordered coordinates
$$X,\quad a=D_1X,\quad b=(E_0-D_1)X,\quad c,\quad d=E_1c,\quad r,\quad z,\quad y.$$
Here $c$ is the fresh ternary contrast. The remaining symbols follow the [packet construction](INTERLEAVE.md) and [original probe](../selection/JOIN.md). The binary child compression is $1/8$, the ternary child compression is $1/6$ per branch and the ternary collective gain is $1/4$. The cross terms use $\langle X,c\rangle=-1/4$ and the three [projected overlaps](../local_global/OVERLAP.md) $(1/16,1/16,0)$. Their sum determines $\langle X,r\rangle$ and their combination with coefficients $(-1/2,-1/2,1)$ determines $\langle X,d\rangle$.

The finite model uses projection ranges
$$D_0:\langle X,z\rangle,\qquad D_1:\langle a,c,z,y\rangle,\qquad
E_0:\langle a,b,c,z,y\rangle,\qquad E_1:\langle a+c/4,d,r,z,y\rangle.$$
These are choices of a finite comparison model. No claim is made that the eight actual Ω vectors span an invariant subspace for all four projections. The script constructs Gram-orthogonal projections from the ranges, multiplies their reflection matrices, and forms the mean of the cubes. It checks isometry, parent return, commutation of the completed triples and failure of individual commutation on $r$. The recovered reading is $-1/32$. The equal-energy pair $z\pm r$ has energy $3/2$ apiece, common initial read $z$, recovered readings $\mp1/32$ and common reference pairing $1$.

The [two-read update](READS.md) starts from two actual reads and then runs recursively. Its predicted pairs are compared with direct matrix orbits on zero, all eight basis vectors, $-r$, $z\pm r$ and 32 reproducible mixed vectors. Each of the 44 starts gives nine correct pairs for each turn, totaling 792. Swapping the two prescribed projections gives a wrong first prediction on 40 starts for $W_0$ and 37 for $W_1$. These counts describe the finite test set. The proofs on the full carrier are separate.

The same model tests the [child witness](REVERSE.md) and its equal-energy pair, and [the delayed switch](SWITCH.md) at delays 0 through 127. In both orders, stacking the observations before the turns, after one and after both gives successive ranks 4, 5 and 6. Exact elimination also verifies two inclusions. The kernel of the stacked maps $M,MW_0,MW_1$ is invariant under both turns. The state difference after the two turns belongs to this kernel whenever the three observed differences vanish. These ranks belong to this finite comparison only.
