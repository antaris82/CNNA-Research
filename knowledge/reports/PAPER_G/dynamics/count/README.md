# Counting steps of one O6 shift

[GCountDraft.lean](GCountDraft.lean) is an unsealed native Lean draft based on `8932a488320890b89753a7478fa28312c078131e`. All statements concern a chosen pin and lateral site. The common finite arm domain `Arm` is the union of the native spans $C_k$ of the outgoing modes $X_j$ for $j<k$. The pairing $B$ is real and $E(x)=B(x,x)$.

## Constructing the count

Use the actual unweighted shifts $U,D$ from `PHASE_III/Phase3_0201/FoilO6LateralLadder.lean`, lines 25–55, with `false` raising and `true` lowering. Start with $P_0=I$ and $P_{n+1}=UP_nD$. The only counting convention is to include each positive step once.

$$
P_n=U^nD^n,\qquad T_k=\sum_{n=1}^k P_n,\qquad T_0=0.
$$

On the finite arm, $DU=I$ and $P_iP_j=P_jP_i=P_j$ for $i\le j$ (`count_lift`, `count_range_nested`). Thus the $P_j$ are nested symmetric projections there. The recursion $T_{k+1}=U(I+T_k)D$ gives $T_kX_j=jX_j$ for $j\le k$, including the vacuum. Linearity then gives exact stabilization on every $C_k$. The quotient map `number` takes $Nx=T_kx$ for any support certificate $x\in C_k$. It requires neither a minimum cutoff nor a limit procedure. Theorems `number_mode`, `number_raise`, `number_symmetric` and `number_nonneg` yield

$$
NX_j=jX_j,\qquad NU=U+UN,\qquad B(Nx,y)=B(x,Ny),\qquad B(x,Nx)\ge 0.
$$

The mode formula follows from the shift action. No scalar commutator is assumed in this construction.

## What this fixes

For paired raising and lowering shifts $U_u,D_u$ with an arbitrary common real edge weight sequence $u$, `number_factor_iff` proves

$$
(\forall x\in\mathrm{Arm},\ U_uD_u x=rNx)
\iff (\forall j,\ u_j^2=(j+1)r).
$$

Testing the product on $X_{j+1}$ gives necessity. Sufficiency follows from the two edge actions, the zero case and induction over finite linear combinations. For the existing O6 square-root weights and supplied $r\ge0$, `number_weighted` realizes $rN$. At $r=1$, `number_unit` gives equality on the quotient itself. Matching a single count per step selects a dimensionless normalization. Choosing this factorization, fixing signs, assigning energy units or selecting a physical clock requires additional input.

## Exact finite tests and an obstruction

`countExpr` implements the recursion with the R181 windows in `GFiniteResponseDraft`. Lowering takes $C_{k+1}$ to $C_k$, so a single expression for cutoff $k$ represents $N$ on all of $C_k$ (`number_response`). In contrast, $E(NX_j)=j^2$ exceeds every bound for suitable $j$. For any fixed finite R181 algebra element $f$, `number_no_single_response` gives an arm input of energy one with $E(fx)<E(Nx)$, using the existing finite-response bound. The witness may depend on $f$. These results leave density in the ambient completion, self-adjoint realization and continuous unitary dynamics open.

## Verification

The isolated probe queried all 36 public declarations. See the [joint replay](../joint/README.md) for hashes. The direct import is `GFiniteResponseDraft`, which imports `GO6CoreDraft` and `Phase3_0008.LinearSeries`. The two Paper G sources under `knowledge/reports/PAPER_G/arm` were checked against the pinned tree. This run reused compiled native dependencies. It was a single-module Lean check, without a whole-project Lake rebuild or independent review.

With the native dependencies and both arm modules on `LEAN_PATH`, run the following in this directory.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -o GCountDraft.olean GCountDraft.lean
( echo 'import GCountDraft'
  awk '/^(def|theorem) / {print "#print axioms LocalStar.Rootless.PaperG."$2}' GCountDraft.lean
) | lean -j1 --stdin
```

Lean 4.35.0 accepted the draft. Every public declaration reported only `propext` and `Quot.sound`.
