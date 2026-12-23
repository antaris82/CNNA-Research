# Verifying the two short returns

[Return conditions](../lag11/Long11Defs.lean) · [Limit theorems](../lag11/Long11Result.lean) · [Earlier angle construction](../angle/Angle.md) · [Exact binary arithmetic](../execproof/BinaryOrder.lean)

These eight modules establish the strict geometric inequalities and enclosures needed to apply the general lag argument. The angles, signs and winding counts are proved from the original orbit. The finite computations use kernel reduction of comparisons on signed digit lists. They introduce no floating-point data, trigonometric axiom or Mathlib dependency.

## Scales and certificate format

[Cert11Base](Cert11Base.lean) uses the **Signed** representation of the earlier counter implementation. A pair of lists represents the difference of the two unsigned binary numbers, least significant digit first. The map $r$ embeds this value into the project's real scalar field. A statement $\mathrm{Bounds}(d,l,h,x)$ means

$$
r(l)\le r(d)x\le r(h).
$$

[Cert11Scale](Cert11Scale.lean) supplies the common argument scale $s=2^{60}$ and 50 angular scales $2^j$. The numerator bounds below can be read by summing $2^i$ over the true entries of each list, starting at index zero, then subtracting the second sum from the first.

## Compute certified angle intervals

[Cert11Step](Cert11Step.lean) proves a general rule for transporting an angular enclosure backwards along $T(x)=2x^2-1$. The argument is the evaluated real part of an exact pair in $\mathbb Q(\sqrt7)$. The two initial values are $3/4$ and $-3/4+\sqrt7/2$. The seed comparison uses exact signs in that field.

To reconstruct the witness for either input, take the initial $l,h$ to be the floor and ceiling of $s x$. At each of the 50 forward steps the current interval lies strictly on one side of zero. For negative inputs replace $(l,h)$ by $(-h,-l)$ for the squaring operation. With $0<l\le h$ the next bounds are

$$
l'=\left\lfloor \frac{2l^2}{s}\right\rfloor-s,\qquad
h'=\left\lceil \frac{2h^2}{s}\right\rceil-s.
$$

The proof checks $s l'\le 2l^2-s^2$ and $2h^2-s^2\le s h'$ directly. It does not depend on the tightness of a floor or ceiling. Begin the backward step with the general angle range $[0,1]$. If $[i/e,j/e]$ encloses the next angle, the preceding angle lies in $[i,j]/(2e)$ for positive input and $[2e-j,2e-i]/(2e)$ for negative input. These are the two equations of the already constructed angle function $A$ in units of $\pi$.

The witnesses in [Cert11Px](Cert11Px.lean) and [Cert11Bx](Cert11Bx.lean) are ordered from the last iterate to the seed. Each row proves an implication for **every** exact argument in the listed interval. The final rows use the actual inputs. Let $L=2^{50}=1\,125\,899\,906\,842\,624$. The two conclusions are

| Quantity | Lower numerator | Upper numerator | Scale |
|---|---:|---:|---:|
| $p=D(1)=A(3/4)$ | 259017164862312 | 259017164862313 | $L$ |
| $b=A(-3/4+\sqrt7/2)$ | 344331476583604 | 344331476583605 | $L$ |

## Return of the phase coordinate on the model orbit

[Cert11Orbit](Cert11Orbit.lean) uses the previously proved [orbit addition law](../formal/LagPhase.lean). A **Turn** carries both a bound for $D(n)$ and an identity $np=D(n)+r(w)$. For every addition used here the entire sum of two certified phase intervals is strictly below or strictly above one. The range of $D$ then forces the actual binary carry. In the first case the winding counts add. In the second they add with one further turn. Thus an externally supplied phase shift is unnecessary.

[Cert11Returns](Cert11Returns.lean) proves **wind100**, **wind752**, **cert100** and **cert752** in the namespace CNNA.PaperELag.Long. Both remainders are positive.

| Quantity | Lower numerator | Upper numerator | Scale |
|---|---:|---:|---:|
| $D(100)=100p-23$ | 6018628850848 | 6018628850948 | $L$ |
| $D(752)=752p-173$ | 224092684672 | 224092685424 | $L$ |
| $\gamma=(1-3p-b)/2$ | 4516935672080 | 4516935672084 | $2L$ |

In particular $0<D(752)<\gamma<D(100)$. Both shifts lie below $p$, $b$ and the other gap $(1+p-b)/2$. The [lag proof](../lag11/Long11Result.lean) applies these inequalities to the actual count sequence and obtains $C_{100}=D(100)+\gamma$ and $C_{752}=2D(752)$.

[Cert11Values](Cert11Values.lean) proves strict enclosures by cross-multiplication. In **value100** and **value752** the multiplier **decimalScale** is $10^{12}$. With the normalized quantities $G_\ell=4C_\ell$ the results read

$$
0.029406154620<G_{100}<0.029406154621,\qquad
0.001592274292<G_{752}<0.001592274298.
$$

These bounds quantify the error of the numerical presentation of the mathematical limits. They provide no bound on finite-sample error, detector efficiency, clock drift or experimental uncertainty. The index counts ordered input steps. Its mapping to an ordered herald sequence remains a separate physical hypothesis.
