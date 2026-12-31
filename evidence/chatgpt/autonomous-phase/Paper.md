# What can an autonomous detector contribute to a relative phase?

Consider a laboratory described by a single state on Ω. We observe the incoming packet, the visible part of a coupling cell, the total energy and two recording regions A and B. Two preparations are macroscopically equivalent here if these observations agree initially. The recording regions have disjoint edge sets. Both are initially empty.

The inlet also describes propagation. A mode initially in slot $j$ reaches the output port after $j+1$ elementary transport steps. This statement concerns the transport operator. A recording round includes other operations as well. In the example we use the nearest slot. The description distinguishes an incoming packet, a port and two records. It leaves the spatial extent of the laboratory, the location of a source within it and the geometry of an optical fibre unspecified. In particular, two recording regions need not represent two independently evolving detectors.

## A sign carried by the apparatus

For visible amplitude $x$ and internal coordinate $t$, the elementary interaction gives an emitted amplitude $e$ and a remaining coordinate $t'$,

$$
e=cx+dt,\qquad t'=-2x+ct,\qquad c=-3/4,\quad d=7/32.
$$

These coefficients follow from the binary and ternary branches at the chosen site. Since $c^2+2d=1$, the interaction preserves $x^2+dt^2/2$. Reversing the internal sign leaves this energy unchanged. Nevertheless the emitted energy contains the term $2cdxt$. This is a relative sign between two real amplitudes. Establishing an arbitrary optical phase would require more.

The first two interactions use visible amplitudes $a$ and $u$. They produce

$$
e_0=ca+dt,\qquad e_1=cu-2da+dct.
$$

The first round holds these amplitudes while the registers remain empty. The next round records energies $(e_1+e_0)^2/2$ and $(e_1-e_0)^2/2$. Their difference is $2e_1e_0$. Thus equal energies in the two emissions can accompany either sign of the difference.

## How the preparation was chosen

To obtain opposite cancellations for $t=T$ and $t=-T$, impose $e_1(T)=e_0(T)$ and $e_1(-T)=-e_0(-T)$ when designing the experiment. Adding and subtracting the equations gives $cu-2da=dT$ and $dcT=ca$. Hence $a=dT$ and $u=dT(1+2d)/c$. We choose $T=c$, giving $a=-21/128$ and $u=161/512$. The cancellation is a property of this calibrated preparation. The same evolution acts in both runs.

| Initial coordinate | Emissions in time order | Energy in A after two rounds | Energy in B after two rounds |
|---|---|---:|---:|
| $-3/4$ | $(-21,-21)/512$ | 441/131072 | 0 |
| $+3/4$ | $(147,-147)/512$ | 0 | 21609/131072 |

Both initial energies are $49105/262144$ in the reduced normalization. Equal magnitudes within each emitted pair do not imply equal emitted energies across runs. Replacing $u$ by $u+\delta$ changes each recording amplitude by $c\delta/2$. The previously dark channel then receives energy $c^2\delta^2/2$. Exact cancellation is sensitive to detuning.

## What happens if the apparatus keeps running?

The remaining coordinate after the first pair is $m=-2u+c(-2a+ct)$. Its values are $-83/64$ and $-29/64$, respectively. With no further input the next emissions are $dm$ and $cdm$. Both recording amplitudes are nonzero. After three rounds the previously empty register B in the first run contains $16540489/134217728$. In the second run A contains $41209/134217728$. The first exclusive record therefore fails to guarantee lasting exclusivity.

The interaction converts an initially unobserved sign into a relative sign of the emissions. It leaves the origin of the initial sign unexplained. Identical complete states under the same deterministic map give identical records by iteration. To account for variation across repetitions one would have to exhibit a preparation history that restores the observed conditions while leaving different internal states. A physical measurement model would also have to explain when a record becomes final and where the residual energy goes. No distribution of outcomes follows from these two preparations.
