module

public import LocalStar.GreenOperator

@[expose] public section

/-!
# Task 05 — scope: what is (and is not) constructed for the global Green operator

**Constructed and kernel-proved (`b ≥ 2`, unit edge conductances, grounded at infinity in the
sense of Task 04 `Klim`).**

* A1–A2: the constructed inverse response `Ginv B` of every derived terminal response `Klim B`
  (existence, uniqueness, both inverse identities, symmetry, strict positive definiteness).
* A3: projective consistency `Ginv C = Ginv B` on `B × B` for `B ⊆ C`, derived from
  `Klim_schur_compat`.
* B4–B5: the global Green kernel `Gb : Word (Child b) → Word (Child b) → QStar`, independent of
  every finite terminal enumeration containing the two addresses; symmetric; strictly positive
  diagonal; finite strict positive definiteness.
* B6–B8: the Green operator `Green` on finitely supported rational sources `Charge b`, support-
  witness independence, `QStar`-linearity, the positive Green pairing `pairG`, the **pointwise
  Kirchhoff identity** `infLap (Green φ) = φ` at every address, and the obstruction to two-sided
  invertibility (nonzero constants are harmonic; Poisson solutions are not unique without a
  boundary/decay/energy class).
* C9: exact core energies (`core_energy`, stabilizing for every admissible cutoff) and convergence
  of the energies of the actual grounded depth-`n` solutions to `⟨φ, φ⟩_G` with an explicit rate
  (`energy_tail`, `energy_converges`).

**OPEN (C10, not claimed).**  No completion of finitely supported potentials in the edge-energy
norm, no `ℓ²` completion, no Hilbert space, no closed or Dirichlet form, no self-adjoint operator,
no spectrum, and no statement about other boundary conditions (in particular the free boundary
problem is a different problem from the grounded one and is not treated).  The Foundation's
completeness results concern tracked Cauchy data of *scalars* (`TreeRStar`); the minimal missing
interface for C10 is:

1. a carrier of *vector* Cauchy data: sequences `n ↦ U_n` of finitely supported potentials
   with an explicit modulus for the edge-energy seminorm `E(U_n − U_m)` (a finite sum for
   finitely supported potentials), modulo energy-null equivalence;
2. a constructive completeness theorem for that carrier (every modulated Cauchy sequence of
   classes converges), which is not provided by `TreeAnalysis.CompletenessScope`;
3. continuity of the Green pairing in that norm and the identification of `Green φ` with a limit
   of finitely supported potentials (a natural candidate are the grounded solutions `Ugr`, whose
   energies converge by `energy_converges`; the cross-energy identity
   `E(U_j − U_k) = E_j − E_k` that would make them energy-Cauchy is **not** proved here).

Finite-terminal Schur compatibility by itself does not imply an analytic operator limit, a closed
form, self-adjointness, a spectrum or canonical behaviour under other boundary conditions.

The bundled statement below only collects already proved results; it adds no hypothesis.

*Note added in Task 06.* Items 1 and 3 above (vector Cauchy data modulo energy-null equivalence,
the cross-energy identity, the identification of `Green φ` in the completion) are constructed and
proved in the Task 06 modules `GreenCross`, `ModCompletion`, `EnergySpace`, `GreenIdentify` and
`L2Match` (summary: `EnergyScope`).  Item 2 is proved only in its *tracked* form (`Tower`); the
unrestricted form remains OPEN.  This Task 05 module itself is unchanged apart from this note.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ)

namespace LocalStar

namespace Green

open FTree Ground

variable {b : TreeN}

/-- **Task 05 principal result, bundled** (`b ≥ 2`): the global Green kernel is independent of
the finite carrier, symmetric, with positive diagonal; the Green operator is a right inverse of
the pointwise infinite Kirchhoff operator on finitely supported sources; and global Poisson
solutions are not unique. -/
theorem task05_principal (hb : PathLT TreeN.one b) :
    (∀ (C : Terminals b) (x y : Word (Child b)), InL x C.list → InL y C.list →
        Gb x y = Ginv C x y) ∧
      (∀ x y : Word (Child b), Gb x y = Gb y x) ∧ (∀ x : Word (Child b), 𝟘 < Gb x x) ∧
      (∀ (φ : Charge b) (x : Word (Child b)), Wired.infLap (Green φ) x = φ.fn x) ∧
      (∀ (x : Word (Child b)), Wired.infLap (fun _ => (𝟙 : QStar)) x = 𝟘) :=
  ⟨fun _ _ _ hx hy => Gb_indep hb hx hy, Gb_symm hb, Gb_diag_pos hb,
    Green_kirchhoff hb, fun x => infLap_const 𝟙 x⟩

end Green

end LocalStar
end
