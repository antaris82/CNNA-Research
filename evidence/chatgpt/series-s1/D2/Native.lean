import D2.Endpoint
import Phase3_0269.HeldBudget

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.InletMotion CNNA.ExteriorChoice CNNA.HeldTurns
open Std Lean.Grind

namespace CNNA.D2

set_option linter.unusedSectionVars false

attribute [local instance] Lean.Grind.Semiring.natCast decEqFromOrder decLtFromOrder

set_option maxHeartbeats 1600000

local notation "F" => TreeR QStar
local notation "Z" => r173RotationCoord

structure Reading (R : Type) [Lean.Grind.Field R] [LE R] where
    read : F → R
    zero : read 𝟘 = 0
    one : read 𝟙 = 1
    add : ∀ a b, read (a+b) = read a + read b
    neg : ∀ a, read (-a) = -read a
    mul : ∀ a b, read (a*b) = read a * read b
    order : ∀ {a b}, a ≤ b → read a ≤ read b

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [DecidableLE R] (B : Reading R)

def reciprocal (b : TreeN) := B.read (ofQ (c109T b))

theorem actual_width (b : TreeN) : Width (reciprocal B b) := by
    have low := B.order (ofQ_le_ofQ (TOField.le_of_lt (c109_t_pos b)))
    have high := B.order (ofQ_le_ofQ (c109_one_sub_two_t b))
    have unit := congrArg (fun z : QStar => B.read (ofQ z)) (c109_Pt b)
    simp only [ofQ_mul,ofQ_zero,ofQ_one,ofQ_add,ofQ_neg,B.zero,B.one,B.mul,B.add,B.neg]
        at low high unit
    unfold Width reciprocal
    constructor
    · have ne : B.read (ofQ (c109T b)) ≠ 0 := by
          intro h
          rw [h,Lean.Grind.Semiring.mul_zero] at unit
          exact Lean.Grind.Field.zero_ne_one unit
      rcases tri (B.read (ofQ (c109T b))) 0 with lt | eq | gt
      · exact False.elim (Preorder.not_ge_of_lt lt low)
      · exact False.elim (ne eq)
      · exact gt
    · refine proveDec (fun hcontra => ?_)
      grind

theorem actual_keep (b : TreeN) : B.read (cl104A b) = keep (reciprocal B b) := by
    rw [cl104_a_closed,c109_lam_t]
    simp only [ofQ_mul,ofQ_one,ofQ_add,ofQ_neg,B.one,B.mul,B.add,B.neg]
    unfold keep rate lam reciprocal
    refine proveDec (fun hcontra => ?_)
    grind

theorem actual_loss (b : TreeN) :
        B.read (cl104Beta b * cl104Beta b) = loss (reciprocal B b) := by
    have p := congrArg B.read (cl104_beta_sq b)
    rw [B.add,B.mul (cl104A b),actual_keep B,B.one] at p
    rw [(loss_formula _).1]
    refine proveDec (fun hcontra => ?_)
    grind

theorem actual_count (n : TreeN) : B.read (natR n) = (n.length:R) := by
    induction n with
    | nil =>
        change B.read (ofQ 𝟘) = ((0:Nat):R)
        rw [ofQ_zero,B.zero,Lean.Grind.Semiring.natCast_zero]
    | cons h n ih =>
        cases h
        change B.read (natR (TreeN.succ n)) = ((n.length+1:Nat):R)
        rw [HeldBudget.count_succ,B.add,B.one,ih,Lean.Grind.Semiring.natCast_succ,
            Lean.Grind.Semiring.add_comm]

theorem actual_power (z : F) (n : TreeN) :
        B.read (cl104Pow z n) = (B.read z)^n.length := by
    induction n with
    | nil =>
        change B.read 𝟙 = (B.read z)^(0:Nat)
        rw [B.one,Lean.Grind.Semiring.pow_zero]
    | cons h n ih =>
        cases h
        change B.read (cl104Pow z (TreeN.succ n)) = (B.read z)^(n.length+1)
        rw [cl104_pow_succ,B.mul,ih,Lean.Grind.Semiring.pow_succ,
            Lean.Grind.CommSemiring.mul_comm]

def actualEmission (b n : TreeN) : R :=
    B.read (𝟙 + -cl104Pow (nativeOutletSurvival b) n)

theorem read_window (b n : TreeN) :
        actualEmission B b n = emission (loss (reciprocal B b)) n.length := by
    unfold actualEmission emission nativeOutletSurvival
    rw [B.add,B.one,B.neg,actual_power B,B.mul,actual_keep B,(loss_formula _).1]
    rw [show (1:R)-(1-keep (reciprocal B b)*keep (reciprocal B b)) =
        keep (reciprocal B b)*keep (reciprocal B b) by
            refine proveDec (fun hcontra => ?_)
            grind]
    rw [Lean.Grind.Ring.sub_eq_add_neg]

theorem native_window (H : Complete R) (b n : Nat → TreeN) {t : R}
        (hx : Tends (fun i => reciprocal B (b i)) 0)
        (ht : Tends (fun i => time (reciprocal B (b i)) (n i).length) t)
        (hp : 0 ≤ t) :
        Tends (fun i => actualEmission B (b i) (n i)) (1-expNeg H (16*t)) :=
    (theorem8 (n := fun i => (n i).length) H (fun i => actual_width B (b i)) hx ht hp).same
        (fun i => (read_window B (b i) (n i)).symm)

structure Plan where
    b : TreeN
    n : TreeN
    u : Z
    z : Z
    v : TreeN → Z
    hu : r173RotationUnit u
    hv : ∀ j, r173RotationUnit (v j)

def actualCost (P : Plan) : R :=
    B.read (inputPrefix (planned P.b P.u P.z P.v) P.n) / B.read (r173RotationNorm P.z)

def actualChords (P : Plan) := B.read (HeldBudget.chordSum P.u P.v P.n)

theorem read_budget (P : Plan) (hz : 0 < B.read (r173RotationNorm P.z)) :
        actualCost B P = relative (reciprocal B P.b) P.n.length (actualChords B P) := by
    have p := congrArg B.read (HeldBudget.sum_cost P.b P.u P.z P.v P.n P.hu P.hv)
    rw [B.mul, actual_loss B, B.mul, B.add, B.mul, actual_count B, HeldBudget.baseCost,
        B.mul, B.add, B.one, B.neg, actual_keep B, B.mul (cl104A P.b), actual_keep B] at p
    unfold actualCost relative actualChords
    rw [Lean.Grind.Ring.sub_eq_add_neg]
    apply quotient (positive_loss (actual_width B P.b))
    let z := B.read (r173RotationNorm P.z)
    let a := B.read (inputPrefix (planned P.b P.u P.z P.v) P.n)
    let d := loss (reciprocal B P.b)
    rw [show a/z*d = d*a/z by
        rw [Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Field.div_eq_mul_inv]
        refine proveDec (fun hcontra => ?_)
        grind]
    exact (quotient hz p.symm).symm

def scaledChords (P : Plan) : R :=
    actualChords B P / (reciprocal B P.b * reciprocal B P.b)

theorem read_scaled (P : Plan) (hz : 0 < B.read (r173RotationNorm P.z)) :
        actualCost B P = budget (reciprocal B P.b) (time (reciprocal B P.b) P.n.length)
            (scaledChords B P) := by
    have hp := (actual_width B P.b).1
    exact (read_budget B P hz).trans (change_scale (actual_width B P.b) P.n.length
        (div_cancel (OrderedRing.mul_pos hp hp) (actualChords B P)))

theorem native_cost (p : Nat → Plan) {t L : R}
        (hz : ∀ i, 0 < B.read (r173RotationNorm (p i).z))
        (hx : Tends (fun i => reciprocal B (p i).b) 0)
        (ht : Tends (fun i => time (reciprocal B (p i).b) (p i).n.length) t)
        (hd : Tends (fun i => scaledChords B (p i)) L) :
        Tends (fun i => actualCost B (p i)) (4*t+L/16) :=
    (corollary11 (n := fun i => (p i).n.length) (fun i => actual_width B (p i).b)
        hx ht hd).same (fun i => (read_scaled B (p i) (hz i)).symm)

theorem scaled_nonneg (P : Plan) : 0 ≤ scaledChords B P := by
    have h : ∀ n : TreeN, 𝟘 ≤ HeldBudget.chordSum P.u P.v n := by
        intro n
        induction n with
        | nil => exact TreeR.le_refl _
        | cons a n ih =>
            rw [HeldBudget.chordSum]
            exact c109_add_nonneg (SixArmBudget.norm_nonneg _) ih
    have hp := B.order (h P.n)
    rw [B.zero] at hp
    have hi := (actual_width B P.b).1
    unfold scaledChords actualChords
    rw [Lean.Grind.Field.div_eq_mul_inv]
    exact nn hp (Preorder.le_of_lt (invPositive (OrderedRing.mul_pos hi hi)))

theorem native_bounded (p : Nat → Plan) {t : R}
        (hz : ∀ i, 0 < B.read (r173RotationNorm (p i).z))
        (ht : Tends (fun i => time (reciprocal B (p i).b) (p i).n.length) t) :
        Bounded (fun i => actualCost B (p i)) ↔ Bounded (fun i => scaledChords B (p i)) := by
    have e := funext (fun i => read_scaled B (p i) (hz i))
    rw [e]
    exact corollary11_bounded (n := fun i => (p i).n.length)
        (fun i => actual_width B (p i).b) ht (fun i => scaled_nonneg B (p i))

def turns (f : TreeN → R) : TreeN → List R
    | [] => []
    | _::n => f n :: turns f n

theorem turn_count (f : TreeN → R) (n : TreeN) : (turns f n).length = n.length := by
    induction n with
    | nil => rfl
    | cons h n ih => rw [turns,List.length_cons,ih,List.length_cons]

def Chart (C : Circle R) (P : Plan) (f : TreeN → R) : Prop :=
    ∀ j, B.read (P.u.1*(P.v j).1 + P.u.2*(P.v j).2) = C.cos (mag (f j))

theorem read_chords (C : Circle R) (P : Plan) (f : TreeN → R) (h : Chart B C P f) :
        actualChords B P = bill C (turns f P.n) := by
    have step (j : TreeN) :
            B.read (r173RotationNorm (csub P.u (P.v j))) = chord C.cos (mag (f j)) := by
        have u := P.hu
        have v := P.hv j
        change P.u.1 * P.u.1 + P.u.2 * P.u.2 = 𝟙 at u
        change (P.v j).1*(P.v j).1 + (P.v j).2*(P.v j).2 = 𝟙 at v
        have a := congrArg B.read u
        have b := congrArg B.read v
        have d := h j
        change B.read ((P.u.1 + -(P.v j).1)*(P.u.1 + -(P.v j).1) +
            (P.u.2 + -(P.v j).2)*(P.u.2 + -(P.v j).2)) = _
        simp only [B.one,B.add,B.mul,B.neg] at a b d ⊢
        unfold chord
        rw [← d]
        refine proveDec (fun hcontra => ?_)
        grind
    have e : ∀ n, B.read (HeldBudget.chordSum P.u P.v n) = bill C (turns f n) := by
        intro n
        induction n with
        | nil => exact B.zero
        | cons a n ih => rw [HeldBudget.chordSum,B.add,step,ih,turns,bill]
    exact e P.n

theorem native_endpoint (C : Circle R) (P : Plan) (f : TreeN → R) (t : R)
        (hz : 0 < B.read (r173RotationNorm P.z)) (hn : 0 < P.n.length)
        (ht : mag t ≤ C.pi) (h : endsAt C t (turns f P.n))
        (ch : Chart B C P f) :
        relative (reciprocal B P.b) P.n.length (optimum C t P.n.length) ≤ actualCost B P := by
    rw [read_budget B P hz, read_chords B C P f ch]
    exact relative_order (actual_width B P.b) _ ((theorem12_finite C ht hn).2.2 _ (turn_count f P.n) h)

theorem native_uniform (C : Circle R) (P : Plan) (t : R)
        (hz : 0 < B.read (r173RotationNorm P.z)) (hn : 0 < P.n.length)
        (ht : mag t ≤ C.pi)
        (ch : Chart B C P (fun _ => t/(P.n.length:R))) :
        actualCost B P = relative (reciprocal B P.b) P.n.length (optimum C t P.n.length) := by
    have e : ∀ n : TreeN, turns (fun _ => t/(P.n.length:R)) n =
            List.replicate n.length (t/(P.n.length:R)) := by
        intro n
        induction n with
        | nil => rfl
        | cons a n ih => rw [turns,ih,List.length_cons,List.replicate_succ]
    rw [read_budget B P hz, read_chords B C P _ ch, e, (theorem12_finite C ht hn).2.1]

theorem native_uniform_limit (C : Circle R) (p : Nat → Plan) (t : R) {τ : R}
        (ht : mag t ≤ C.pi) (hτ : 0 < τ) (hn : ∀ i, 0 < (p i).n.length)
        (hz : ∀ i, 0 < B.read (r173RotationNorm (p i).z))
        (hx : Tends (fun i => reciprocal B (p i).b) 0)
        (hs : Tends (fun i => time (reciprocal B (p i).b) (p i).n.length) τ)
        (ch : ∀ i, Chart B C (p i) (fun _ => t/((p i).n.length:R))) :
        Tends (fun i => actualCost B (p i)) (4*τ + (t*t)/(16*τ)) :=
    (theorem12_limit (n := fun i => (p i).n.length) C ht hn
        (fun i => actual_width B (p i).b) hx hτ hs).same
        (fun i => (native_uniform B C (p i) t (hz i) (hn i) ht (ch i)).symm)

end CNNA.D2
