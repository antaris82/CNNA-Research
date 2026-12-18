import NativeSeamDurationDraft
import NativeSiblingWordDraft
import NativeTwoPortBudgetDraft
import NativeOutletLimitDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.PaperFO6Concurrent CNNA.PaperFTwoPortBudget
namespace CNNA.PaperFTwoPortTime

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "a" => cl104A
local notation "q" => cl104Beta
local notation "P" => cl104Pow
local notation "R" => nativeOutletSurvival

theorem sq_mul (u v : F) : sq (u*v) = sq u*sq v := mul_mul_mul_comm u v u v

theorem sq_neg (u : F) : sq (-u) = sq u := neg_mul_neg u u

theorem leftover (b : TreeN) : (𝟙+R b)*sq (q b) = 𝟙+ -sq (R b) := by
    have hh : sq (q b) = 𝟙+ -R b := cl104_alg_solve _ _ ((add_comm _ _).trans (cl104_beta_sq b))
    rw [hh,sq,left_distrib,mul_one,mul_neg,right_distrib,one_mul,neg_add,
        ← add_assoc,add_assoc 𝟙,add_neg_cancel,add_zero]

theorem time_cap (b : TreeN) (y : F) :
    sq (a b+y)+sq (𝟙 + -(a b*y)) = (𝟙+R b)*(𝟙+sq y) := by
    let i := PE.var o
    let j := PE.var (s o)
    let t := PE.one + -(i*j)
    exact polyCheck_sound (lookup [a b,y]) (show polyCheck
        ((i+j)*(i+j)+t*t) ((PE.one+i*i)*(PE.one+j*j)) = true from by decide +kernel)

theorem advance (r w z : F) :
    (𝟙+ -sq w)*z + (𝟙+ -sq r)*(sq w*z) = (𝟙+ -sq (r*w))*z := by
    rw [sq_mul,← mul_assoc (𝟙+ -sq r),← right_distrib,right_distrib 𝟙 (-(sq r)) (sq w),one_mul,neg_mul,
        ← add_assoc,add_assoc 𝟙,neg_add_cancel,add_zero]

section Port
variable (p : N) (c : Ports) (b : TreeN) (y : F)

def dwell : TreeN → F
    | [] => 𝟘
    | _ :: n => dwell n + stored p c b y n

theorem stored_value (n : TreeN) :
    stored p c b y n = sq (q b)*(sq (P (R b) n)*sq (a b+y)) := by
    have ht := (future p c b _ (initial_reads p c y).1 n).2.2
    rw [stored,level,ht,(split p c b y).2.2,sq_mul,sq_neg,sq_mul,
        ← mul_assoc,mul_comm (sq _) (sq (q b)),mul_assoc]
    rfl

theorem dwell_formula (n : TreeN) :
    (𝟙+R b)*dwell p c b y n = (𝟙+ -sq (P (R b) n))*sq (a b+y) := by
    induction n with
    | nil =>
        change (𝟙+R b)*𝟘 = (𝟙+ -(𝟙*𝟙))*sq (a b+y)
        rw [mul_zero,mul_one,add_neg_cancel,zero_mul]
    | cons h n ih =>
        cases h
        change (𝟙+R b)*(dwell p c b y n + stored p c b y n) =
            (𝟙+ -sq (R b * P (R b) n))*sq (a b+y)
        rw [left_distrib,ih,stored_value,← mul_assoc (𝟙+R b) (sq (q b)),leftover,advance]

theorem time_limit :
    TreeR.ConvergesTo (fun n => (𝟙+R b)*dwell p c b y n) (sq (a b+y)) := by
    have ht := fixed_tail_limit b
    have hs := TreeR.converges_mul ht ht
    have h := TreeR.converges_mul
        (TreeR.converges_add (omegaRealConverges_constant 𝟙) (TreeR.converges_neg hs))
        (omegaRealConverges_constant (sq (a b+y)))
    rw [zero_mul,neg_zero,add_zero,one_mul] at h
    rw [show (fun n => (𝟙+R b)*dwell p c b y n) =
        (fun n => (𝟙+ -sq (P (R b) n))*sq (a b+y)) from funext (dwell_formula p c b y)]
    exact h

theorem time_to_A (n : TreeN) :
    countA p c b y n = R b + sq (q b)*dwell p c b y n := by
    induction n with
    | nil =>
        change sq (left p c (run p c b (start p c y))) = R b + sq (q b)*𝟘
        rw [left,(split p c b y).1,mul_zero,add_zero]
        rfl
    | cons h n ih =>
        cases h
        change countA p c b y n + sq (left p c (path p c b (start p c y) (s n))) =
            R b + sq (q b)*(dwell p c b y n+stored p c b y n)
        have hu := future p c b _ (initial_reads p c y).1 n
        have hf := (fresh p c b _ (initial_reads p c y).1 n).1
        rw [ih,left,hf,sq_mul,stored,level,hu.2.2,left_distrib (sq (q b)),add_assoc]

theorem time_to_B (n : TreeN) :
    countB p c b y n + stored p c b y n + sq (q b)*dwell p c b y n =
        (𝟙+sq y)+ -R b := by
    have h := budget p c b y n
    rw [time_to_A,add_assoc (R b+_),add_assoc (R b),add_comm (sq (q b)*_)] at h
    rw [← h,add_comm (R b),add_assoc _ (R b) (-(R b)),add_neg_cancel,add_zero]

end Port
end CNNA.PaperFTwoPortTime

open CNNA.PaperFSibling CNNA.PaperFSeamDuration
namespace CNNA.PaperFTwoPortPhase
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "T" => ewBridgeOutletStep
local notation "E" => omegaHaarCompletion_energy
local notation "a" => cl104A
local notation "q" => cl104Beta
local notation "G" => CNNA.PaperFO6Concurrent.run
local notation "H" => CNNA.PaperFO6Concurrent.path
variable (p : N) (c : Ports) (b : TreeN)
local notation "g₁" => c.g.first
local notation "g₂" => c.g.second
local notation "U₀" => cl104U p g₁ c.k

def prepare (y t : F) := A p (start p c y) (S p t (Y p g₂ o))

theorem prepare_energy (y t : F) :
    E p (prepare p c y t) = (𝟙+y*y)+t*t := by
    have hu : B p (Y p g₂ o) (X p g₁ o) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondIn c.g.first.out
            (fun h => c.g.outIn (congrArg Child.idx h.symm)) o o
    have hp : B p (Y p g₂ o) (start p c y) = 𝟘 := by
        rw [start,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            hu,cl104_gWV,mul_zero,add_zero]
    have hs := (initial_reads p c y).2.2.2.2
    rw [prepare,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_self,hs,
        omegaHaarCompletion_pair_comm p (start p c y),hp,omegaHaarCompletion_pair_add_right,
        hp,omegaHaarCompletion_pair_scale_right,cl104_gWW,mul_one,mul_zero,add_zero,zero_add]

theorem delayed (y t : F) :
    G p c b (prepare p c y t) = A p (G p c b (start p c y)) (S p t (X p g₂ o)) := by
    have hv : B p (X p g₁ o) (Y p g₂ o) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondIn
            (fun h => c.g.outIn (congrArg Child.idx h)) o o
    have hk : B p U₀ (Y p g₂ o) = 𝟘 := cl104_gUW p g₂ c.k c.li o
    have hx : T p g₁ c.k b (Y p g₂ o) = Y p g₂ o := by
        rw [ewBridgeOutletStep,cl104_rot_spectator p g₁ c.k b _ hk hv]
        have hl := ff_lateral_other_cut_fixed p g₁ false c.g.secondIn
            (Ne.symm c.g.outIn) (Ne.symm c.g.inIn) (Y p g₂ o)
        have hw : omegaHaarCompletion_reminimize p (ffBufferRead c.g.first.node c.g.first.arity c.g.secondIn)
            (Y p g₂ o) = Y p g₂ o := ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.secondIn o
        rw [hw] at hl
        exact hl
    unfold CNNA.PaperFO6Concurrent.run prepare
    rw [cl104_step_add p g₁ c.k,cl104_step_scale p g₁ c.k,hx,
        cl104_step_add p g₂ c.k,cl104_step_scale p g₂ c.k,cl104_step_w0 p g₂ c.k c.li]

theorem after_one (y t : F) :
    let z := G p c b (prepare p c y t)
    clean p c z ∧ B p (X p g₁ o) z = 𝟘 ∧ B p (X p g₂ o) z = t ∧
        B p U₀ z = -(q b*(a b+y)) := by
    obtain ⟨hc,ha,hb⟩ := advance_clean p c b _ (initial_reads p c y).1
    have h1 (j : TreeN) : B p (Y p g₁ j) (X p g₂ o) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.inlet c.g.secondOut
            (fun h => c.g.inOut (congrArg Child.idx h)) j o
    have h3 : B p U₀ (X p g₂ o) = 𝟘 := cl104_gUV p g₂ c.k c.lo o
    dsimp only
    rw [delayed]
    constructor
    · intro j
      simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          (hc j).1,(hc j).2,h1,cl104_gWV,mul_zero,add_zero,and_self]
    · simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          ha,hb,orthogonal p c,cl104_gVV,h3,(split p c b y).2.2,mul_one,mul_zero,
          add_zero,zero_add,and_self]

def residual (y t : F) := a b*(a b*(a b+y))+t

theorem after_two (y t : F) :
    B p U₀ (G p c b (G p c b (prepare p c y t))) = -(q b*residual b y t) := by
    obtain ⟨_,ha,hb,hd⟩ := after_one p c b y t
    have hu := (step p c b (G p c b (prepare p c y t))).2.2
    rw [ha,hb,hd,mul_zero,neg_zero,add_zero,mul_neg,mul_neg,
        mul_left_comm (a b) (q b),mul_left_comm (a b) (q b),← neg_add,← left_distrib] at hu
    exact hu

theorem later (y t : F) (n : TreeN) :
    let z := H p c b (G p c b (prepare p c y t)) (s n)
    (left p c z = 𝟘 ↔ residual b y t = 𝟘) ∧ (right p c z = 𝟘 ↔ residual b y t = 𝟘) := by
    have hc := (after_one p c b y t).1
    have hh := fresh p c b _ hc n
    have hn := no_one_sided_tail p c b _ hc n
    dsimp only at hn ⊢
    rw [left,right,hn,hh.1,after_two,beta_zero_iff,positive_cancel _ _ (power_pos b n),and_self]
    constructor
    · intro h
      have ht := congrArg (fun z : F => -z) h
      change -(-(q b*residual b y t)) = -(𝟘 : F) at ht
      rw [neg_neg,neg_zero,beta_zero_iff] at ht
      exact ht
    · intro h
      rw [h,mul_zero,neg_zero]

theorem circle (u : C) (h : r173RotationUnit u) (n : TreeN) :
    let z := prepare p c (a b*u.1) (a b*u.2)
    let w := H p c b (G p c b z) (s n)
    let d := a b*(a b*(𝟙+u.1))+u.2
    E p z = 𝟙+a b*a b ∧ (left p c w = 𝟘 ↔ d = 𝟘) ∧ (right p c w = 𝟘 ↔ d = 𝟘) := by
    change u.1*u.1+u.2*u.2 = 𝟙 at h
    dsimp only
    constructor
    · rw [prepare_energy,add_assoc,mul_mul_mul_comm (a b) u.1,mul_mul_mul_comm (a b) u.2,
          ← left_distrib,h,mul_one]
    · have he : residual b (a b*u.1) (a b*u.2) = a b*(a b*(a b*(𝟙+u.1))+u.2) := by
          rw [residual,left_distrib (a b) (𝟙 : F),mul_one,left_distrib (a b) _ u.2]
      have ht := later p c b (a b*u.1) (a b*u.2) n
      dsimp only at ht
      rw [he,positive_cancel _ _ (native_outlet_amplitude_pos b)] at ht
      exact ht

theorem clock (k m n : TreeN) :
    let u := r240Powers (siblingPhase k) m
    let z := prepare p c (a b*u.1) (a b*u.2)
    let w := H p c b (G p c b z) (s n)
    let d := a b*(a b*(𝟙+u.1))+u.2
    E p z = 𝟙+a b*a b ∧ (left p c w = 𝟘 ↔ d = 𝟘) ∧ (right p c w = 𝟘 ↔ d = 𝟘) :=
    circle p c b _ (power_unit _ (siblingPhase_unit k) m) n

open CNNA.PaperFTwoPortTime
local notation "R" => nativeOutletSurvival

def rest (y t : F) : TreeN → F
    | [] => sq (level p c (G p c b (prepare p c y t))) + sq t
    | _ :: n => rest y t n + sq (level p c (H p c b (G p c b (prepare p c y t)) n))

theorem rest_eq (y t : F) (n : TreeN) :
    rest p c b y t n = (sq (q b)*sq (a b+y)+sq t) +
        dwell p c b (-(a b)+residual b y t) n := by
    induction n with
    | nil =>
        rw [rest,level,(after_one p c b y t).2.2.2,sq_neg,sq_mul,dwell,add_zero]
    | cons h n ih =>
        cases h
        have hu := (future p c b _ (after_one p c b y t).1 n).2.2
        change rest p c b y t n + sq (level p c (H p c b (G p c b (prepare p c y t)) n)) =
            _ + (dwell p c b (-(a b)+residual b y t) n + stored p c b (-(a b)+residual b y t) n)
        rw [ih,add_assoc,level,hu,after_two,sq_mul,sq_neg,sq_mul,stored_value,
            ← add_assoc (a b) (-(a b)),add_neg_cancel,zero_add,mul_left_comm _ (sq (q b))]
        rfl

theorem rest_limit (y t : F) :
    TreeR.ConvergesTo (fun n => (𝟙+R b)*rest p c b y t n)
        ((𝟙+R b)*(sq (q b)*sq (a b+y)+sq t)+sq (residual b y t)) := by
    have hu := time_limit p c b (-(a b)+residual b y t)
    rw [← add_assoc (a b) (-(a b)),add_neg_cancel,zero_add] at hu
    have hv (n : TreeN) : (𝟙+R b)*rest p c b y t n =
        (𝟙+R b)*(sq (q b)*sq (a b+y)+sq t)+(𝟙+R b)*dwell p c b (-(a b)+residual b y t) n := by
        rw [rest_eq,left_distrib]
    rw [show (fun n => (𝟙+R b)*rest p c b y t n) = _ from funext hv]
    exact TreeR.converges_add (omegaRealConverges_constant _) hu

theorem slope (x h : F) (hx : 𝟘 < 𝟙+x) :
    a b*(a b*(𝟙+x))+h*(𝟙+x) = 𝟘 ↔ h = -(a b*a b) := by
    rw [← mul_assoc,← right_distrib,mul_comm _ (𝟙+x),positive_cancel _ _ hx]
    constructor
    · intro he
      exact add_left_cancel (he.trans (add_neg_cancel _).symm)
    · intro he
      rw [he,add_neg_cancel]

theorem from_actual_word {k : TreeN} (i j : Child (r248Arity (s k))) (h : i ≠ j) :
    ∃ gain : F, ∀ z w : C, r173RotationUnit z → r173RotationUnit w → ∀ m n : TreeN,
        let u := r173RotationMul (creal gain) (CNNA.PaperFSiblingWord.actualCross p i j z w m)
        let v := prepare p c (a b*u.1) (a b*u.2)
        let r := H p c b (G p c b v) (s n)
        let d := a b*(a b*(𝟙+u.1))+u.2
        E p v = 𝟙+a b*a b ∧ (left p c r = 𝟘 ↔ d = 𝟘) ∧ (right p c r = 𝟘 ↔ d = 𝟘) := by
    obtain ⟨gain,hg⟩ := CNNA.PaperFSiblingWord.calibrated_orbit p i j h
    refine ⟨gain,fun z w hz hw m n => ?_⟩
    have hu : r173RotationUnit (c106Cross z w) :=
        r173Rotation_mul_unit _ _ hz (r173Rotation_inv_unit w hw)
    have ht := outlet_phase_unit _ _ hu (siblingPhase_unit (s k)) m
    rw [← hg z w m] at ht
    exact circle p c b _ ht n

end CNNA.PaperFTwoPortPhase
