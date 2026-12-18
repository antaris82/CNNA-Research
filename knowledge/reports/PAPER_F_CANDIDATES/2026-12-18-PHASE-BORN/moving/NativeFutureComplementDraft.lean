import Phase3_0212.CL104Outlet

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.FutureComplement
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
variable (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity)) (b : TreeN)
variable (ho : k.idx ≠ g.out.idx) (hi : k.idx ≠ g.inlet.idx)
local notation "U" => cl104U p g k
local notation "T" => ewBridgeOutletStep p g k b
local notation "I" => ewBridgeOutletInv p g k b
local notation "W" => ffLateralOut p g (s o)
local notation "aa" => cl104A b
local notation "q" => cl104Beta b

def probe (j : TreeN) : V p := cl104OrbitInv p g k b (s j) W

def fresh (j : TreeN) (x : V p) : F := B p W (cl104Orbit p g k b (s j) x)

include ho in
theorem pullback (j : TreeN) (x : V p) :
    B p (probe p g k b j) x = fresh p g k b j x := by
    have hh := cl104_orbit_pair p g k ho b (s j) (probe p g k b j) x
    rw [probe,cl104_orbit_orbitInv p g k ho] at hh
    exact hh.symm

include ho in
theorem probe_unit (j : TreeN) :
    B p (probe p g k b j) (probe p g k b j) = 𝟙 :=
    cl104_gram_bwd_diag p g k ho b (s j)

include ho in
theorem probe_orth (i j : TreeN) (h : i ≠ j) :
    B p (probe p g k b i) (probe p g k b j) = 𝟘 :=
    cl104_gram_bwd p g k ho b (s i) (s j) (cl104_succ_ne i j h)

def silent (n : TreeN) (x : V p) : Prop :=
    ∀ j, TreeN.PathLT j n → fresh p g k b j x = 𝟘

include ho in
theorem strict_filter (n : TreeN) :
    (∀ x, silent p g k b (s n) x → silent p g k b n x) ∧
    silent p g k b n (probe p g k b n) ∧
    ¬silent p g k b (s n) (probe p g k b n) := by
    refine ⟨fun x hx j hj => hx j (TreeN.lt_trans hj (TreeN.lt_succ_self n)), ?_, ?_⟩
    · intro j hj
      rw [← pullback p g k b ho, probe_orth p g k b ho j n (fun he => TreeN.lt_irrefl n (he ▸ hj))]
    · intro hh
      have ht := hh n (TreeN.lt_succ_self n)
      rw [← pullback p g k b ho,probe_unit p g k b ho] at ht
      exact TreeR.lt_irrefl 𝟘 (ht ▸ TreeR.zero_lt_one (K := QStar))

def seen (x : V p) : TreeN → V p
    | [] => Z p
    | _ :: n => A p (seen x n) (S p (B p (probe p g k b n) x) (probe p g k b n))

def rest (x : V p) (n : TreeN) : V p := D p x (seen p g k b x n)

include ho in
theorem seen_late (x : V p) (n j : TreeN) (h : TreeN.PathLE n j) :
    B p (probe p g k b j) (seen p g k b x n) = 𝟘 := by
    induction n with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons t n ih =>
        cases t
        have hn := TreeN.lt_of_succ_le h
        have hj : j ≠ n := fun he => TreeN.lt_irrefl n (he ▸ hn)
        change B p (probe p g k b j) (A p (seen p g k b x n)
            (S p (B p (probe p g k b n) x) (probe p g k b n))) = 𝟘
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            ih (TreeN.le_of_lt hn),probe_orth p g k b ho j n hj,mul_zero,add_zero]

include ho in
theorem seen_early (x : V p) (n j : TreeN) (h : TreeN.PathLT j n) :
    B p (probe p g k b j) (seen p g k b x n) = B p (probe p g k b j) x := by
    induction n with
    | nil => exact False.elim (TreeN.not_lt_zero j h)
    | cons t n ih =>
        cases t
        have hh := TreeN.le_of_lt_succ h
        change B p (probe p g k b j) (A p (seen p g k b x n)
            (S p (B p (probe p g k b n) x) (probe p g k b n))) = _
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
        rcases TreeN.lt_or_eq_or_gt j n with hj | hj | hj
        · rw [ih hj,probe_orth p g k b ho j n (fun e => TreeN.lt_irrefl n (e ▸ hj)),mul_zero,add_zero]
        · subst j
          rw [seen_late p g k b ho x n n (TreeN.le_refl n),probe_unit p g k b ho,mul_one,zero_add]
        · have e := TreeN.le_antisymm hh (TreeN.le_of_lt hj)
          exact False.elim (TreeN.lt_irrefl n (e ▸ hj))

include ho in
theorem residual_early (x : V p) (n : TreeN) : silent p g k b n (rest p g k b x n) := by
    intro j hj
    rw [← pullback p g k b ho,rest,omegaHaarCompletion_pair_difference_right,
        seen_early p g k b ho x n j hj,add_neg_cancel]

include ho in
theorem residual_late (x : V p) (n j : TreeN) (h : TreeN.PathLE n j) :
    fresh p g k b j (rest p g k b x n) = fresh p g k b j x := by
    rw [← pullback p g k b ho,← pullback p g k b ho,rest,omegaHaarCompletion_pair_difference_right,
        seen_late p g k b ho x n j h,neg_zero,add_zero]

include ho in
theorem seen_orthogonal (x y : V p) (n : TreeN) (hy : silent p g k b n y) :
    B p (seen p g k b x n) y = 𝟘 := by
    induction n with
    | nil => exact omegaHaarCompletion_pair_zero_left p _
    | cons t n ih =>
        cases t
        have hh := hy n (TreeN.lt_succ_self n)
        rw [← pullback p g k b ho] at hh
        change B p (A p (seen p g k b x n) (S p (B p (probe p g k b n) x) (probe p g k b n))) y = 𝟘
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            ih (fun j hj => hy j (TreeN.lt_trans hj (TreeN.lt_succ_self n))),hh,mul_zero,add_zero]

include ho in
theorem ledger (x : V p) (n : TreeN) :
    B p (seen p g k b x n) (seen p g k b x n) +
        B p (rest p g k b x n) (rest p g k b x n) = B p x x := by
    have hz := seen_orthogonal p g k b ho x (rest p g k b x n) n (residual_early p g k b ho x n)
    have hsplit : A p (seen p g k b x n) (rest p g k b x n) = x := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_add_right,rest,omegaHaarCompletion_pair_difference_right,
            add_comm (B p z (seen p g k b x n)),add_assoc,add_comm (-B p z (seen p g k b x n)),add_neg_cancel,add_zero]
    have hh := congrArg (fun z => B p z z) hsplit
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,hz,omegaHaarCompletion_pair_comm p (rest p g k b x n) (seen p g k b x n),
        hz,add_zero,zero_add] at hh
    exact hh

include ho hi in
theorem bank_probe (j : TreeN) :
    B p (probe p g k b j) U = q * cl104Pow aa j := by
    have hh := congrArg (B p U) (cl104_ebwd_generated p g k ho hi b j)
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,cl104_autocorr_bwd p g k ho hi,
        cl104_autocorr_bwd p g k ho hi,cl104_pow_succ] at hh
    rw [omegaHaarCompletion_pair_comm]
    apply TreeR.mul_left_cancel_of_ne (cl104_beta_ne_zero b)
    change q * B p U (probe p g k b j) = _
    change q * B p U (cl104OrbitInv p g k b (s j) W) = _
    rw [hh]
    have he := cl104_beta_sq b
    let x := cl104Pow aa j
    change x + (-aa)*(aa*x) = q*(q*x)
    apply add_right_cancel (c := (aa*aa)*x)
    rw [← mul_assoc,neg_mul,neg_mul,add_assoc,add_comm (-(aa*aa*x)),add_neg_cancel,add_zero,
        ← mul_assoc,← right_distrib,he,one_mul]

include ho hi in
theorem bank_seen (n : TreeN) : seen p g k b U n = cl104Recon p g k b n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change A p (seen p g k b U n) (S p (B p (probe p g k b n) U) (probe p g k b n)) = _
        rw [ih,bank_probe p g k b ho hi]
        rfl

include ho hi in
theorem bank_rest (n : TreeN) :
    rest p g k b U n = S p (cl104Pow aa n) (cl104OrbitInv p g k b n U) := by
    unfold rest
    rw [bank_seen p g k b ho hi]
    apply omegaHaarCompletion_pair_ext p
    intro z
    have hh := congrArg (B p z) (cl104_reconstruction p g k ho hi b n)
    rw [omegaHaarCompletion_pair_add_right] at hh
    rw [omegaHaarCompletion_pair_difference_right,hh,add_comm (B p z (cl104Recon p g k b n)),add_assoc,
        add_neg_cancel,add_zero]

include ho hi in
theorem bank_cost (n : TreeN) :
    B p (seen p g k b U n) (seen p g k b U n) =
        𝟙 + -(cl104Pow aa n * cl104Pow aa n) := by
    have hh := ledger p g k b ho U n
    rw [bank_rest p g k b ho hi,cl104_remainder_energy p g k ho,cl104_gUU] at hh
    exact cl104_alg_solve _ _ (by rw [add_comm]; exact hh)

include ho in
theorem cancellation_cost (x y : V p) (n : TreeN)
    (hy : silent p g k b n (D p x y)) :
    B p (seen p g k b x n) (seen p g k b x n) ≤ B p y y := by
    have hread : silent p g k b n (D p y (seen p g k b x n)) := by
        intro j hj
        have h := hy j hj
        rw [← pullback p g k b ho,omegaHaarCompletion_pair_difference_right] at h
        have hxy : B p (probe p g k b j) x = B p (probe p g k b j) y := by
            apply add_right_cancel (c := -(B p (probe p g k b j) y))
            rw [h,add_neg_cancel]
        rw [← pullback p g k b ho,omegaHaarCompletion_pair_difference_right,
            seen_early p g k b ho x n j hj,hxy,add_neg_cancel]
    let z := D p y (seen p g k b x n)
    have hz := seen_orthogonal p g k b ho x z n hread
    have hs : A p (seen p g k b x n) z = y := by
        apply omegaHaarCompletion_pair_ext p
        intro t
        unfold z
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
            add_comm (B p t (seen p g k b x n)),add_assoc,
            add_comm (-(B p t (seen p g k b x n))),add_neg_cancel,add_zero]
    have hh := congrArg (fun t => B p t t) hs
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,hz,omegaHaarCompletion_pair_comm p z (seen p g k b x n),
        hz,add_zero,zero_add] at hh
    have hp := TreeR.add_le_add_left (B p (seen p g k b x n) (seen p g k b x n))
        (omegaHaarCompletion_pair_nonneg p z)
    rw [add_zero,hh] at hp
    exact hp

include ho hi in
theorem minimum_bank_cancellation (n : TreeN) :
    let c := 𝟙 + -(cl104Pow aa n * cl104Pow aa n)
    (∀ y : V p, silent p g k b n (D p U y) → c ≤ B p y y) ∧
    ∃ y : V p, silent p g k b n (D p U y) ∧ B p y y = c := by
    dsimp only
    refine ⟨fun y hy => ?_,seen p g k b U n,residual_early p g k b ho U n,bank_cost p g k b ho hi n⟩
    rw [← bank_cost p g k b ho hi n]
    exact cancellation_cost p g k b ho U y n hy

include ho in
theorem seen_increment (x : V p) (n : TreeN) :
    B p (seen p g k b x (s n)) (seen p g k b x (s n)) =
        B p (seen p g k b x n) (seen p g k b x n) +
        fresh p g k b n x * fresh p g k b n x := by
    have hz := seen_late p g k b ho x n n (TreeN.le_refl n)
    have hz' := (omegaHaarCompletion_pair_comm p (seen p g k b x n) (probe p g k b n)).trans hz
    change B p (A p (seen p g k b x n) (S p (B p (probe p g k b n) x) (probe p g k b n)))
        (A p (seen p g k b x n) (S p (B p (probe p g k b n) x) (probe p g k b n))) = _
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
        hz,hz',probe_unit p g k b ho,mul_zero,add_zero,zero_add,mul_one,pullback p g k b ho]

include ho in
theorem edit_one (x : V p) (t : F) (n : TreeN) :
    fresh p g k b n (A p x (S p t (probe p g k b n))) = fresh p g k b n x + t ∧
    ∀ j, j ≠ n → fresh p g k b j (A p x (S p t (probe p g k b n))) = fresh p g k b j x := by
    constructor
    · rw [← pullback p g k b ho,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          probe_unit p g k b ho,mul_one,pullback p g k b ho]
    · intro j hj
      rw [← pullback p g k b ho,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          probe_orth p g k b ho j n hj,mul_zero,add_zero,pullback p g k b ho]

end CNNA.FutureComplement
