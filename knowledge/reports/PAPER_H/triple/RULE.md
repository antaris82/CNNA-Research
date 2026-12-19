# Which neighbor can move next if decisions must be reversible?

[Native proof](RotorRuleDraft.lean) · [Two tests](../coupling/MUTUAL.md) · [Third operation](THIRD_WRITE.md)

Use the original polarities with $x_{ab}=z+(2a-1)R+(2b-1)Q$. Restrict attention to six vectors $\pm x_{11},\pm x_{10},\pm x_{01}$ where at least one request is on. The squared previews identify the two bits on every one of them (`sensed`). The reference pairing distinguishes their signs (`reference`). Thus the signed representation is faithful (`faithful`).

Make three **controller assumptions**. A decision depends only on the current two requests. At each decision permit the upper triple $T$ if the upper request is on, the middle triple $S$ if the middle request is on, and the third write $W$ if the two disagree. Require that the resulting step be injective on the six signed states. The permitted moves can also be described by enabling the requesting sites and allowing the writer whenever it leaves a request active. No idle move is allowed. No record outside this set is supplied.

| Read | Forward choice and output | Reverse choice and output |
|---|---|---|
| $11$ | $T$ gives $10$ | $S$ gives $01$ |
| $10$ | $W$ gives $-01$ | $T$ gives $11$ |
| $01$ | $S$ gives $11$ | $W$ gives $-10$ |

Entries are for a positive input sign. A negative input negates the output. The table follows from the actual turns (`advance`), including the extra sign on writing. The two orientations exhaust all possibilities. Indeed if two reads map to the same read, choose their input signs to make their outputs identical. Thus injectivity forces a permutation without fixed points on three reads, leaving only the two columns (`forced`, `choice`). Both columns give concrete permutations implemented on the six inputs (`code`, `implements`, `opposite`, `cycle`). A choice of priority at $11$ fixes every remaining choice. Dropping injectivity permits, for example, $11\to10\to11$ with $01\to11$.

Every three decisions reverse the vector, every six restore it (`three`, `six`). The two previews repeat after three decisions. One tour uses $3+1+3=7$ individual native turns in the forward order from $11$. The timing **between** decisions is uneven. The seven-letter [refinement motif](MINIMAL.md) uses other sites' widths, other actions and another sampling criterion. Equality of the two integer counts gives no equivalence between the constructions.

Reversibility here is on a finite set. The map need not preserve distances between different inputs. In the [finite Gram realization](../coupling/DETECTOR.md) the squared distance between $x_{11}$ and $x_{10}$ is $4\|Q\|^2=1$. The forward images $x_{10},-x_{01}$ have squared distance $4\|z\|^2=4$. The inverse is therefore also excluded as a common isometry. The rule has not supplied a common unitary step, an apparatus reading the previews without disturbance, or a mechanism choosing a unique event. See also the [different alternating sequence](RESERVE.md) and [loss of this writer at larger widths](RISE_WRITE.md).
