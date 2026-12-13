import Phase3_0178.GenesisMixedRecord

set_option maxHeartbeats 1500000

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "U" => ffLateralLimit
local notation "F" => ffBufferRead
local notation "w" => p3jdSpineWord
private theorem drp_foreign_inlet_disjoint (g : FFLateralSite) (f : TreeN) :
    R251EdgeDisjoint (ffRecordForeign g f) (F g.node g.arity g.inlet) := by
  let c : Child (r248Arity g.arity) := Child.first (TreeN.zero_lt_succ (s g.arity))
  apply r188SeparatedCones_disjoint
  intro x hx
  obtain ⟨t,ht⟩ := hx.1
  have hh : OmegaInCone o (omegaStep o g.node g.out.idx) x := by
    refine ⟨t ++ [c.idx],?_⟩
    rw [← omega_descend_comp]
    exact ht
  exact omega_distinct_child_cones o g.node g.out.idx g.inlet.idx g.separate x ⟨hh,hx.2⟩

private theorem drp_mixed_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    ffRecordMixedStep p g f (A p x y) = A p (ffRecordMixedStep p g f x) (ffRecordMixedStep p g f y) := by
  unfold ffRecordMixedStep
  rw [show omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) (A p x y) =
    A p (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) x)
      (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) y) from
    r247_iter_add_vec p _ _ TreeN.one x y,ff_lateral_limit_add]

private theorem drp_mixed_scale (p : N) (g : FFLateralSite) (f : TreeN) (t : TreeR QStar) (x : H p) :
    ffRecordMixedStep p g f (S p t x) = S p t (ffRecordMixedStep p g f x) := by
  unfold ffRecordMixedStep
  rw [show omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) (S p t x) =
    S p t (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) x) from
    r247_iter_scale p _ _ TreeN.one x t,ff_lateral_limit_scale]

theorem ff_drp_inlet_transport (p : N) (g : FFLateralSite) (f j : TreeN) :
    ffRecordMixedStep p g f (Y p g o) = X p g o ∧
    ffRecordMixedStep p g f (Y p g (s j)) = Y p g j := by
    have hr (k : TreeN) : omegaHaarCompletion_responseStep p (F g.node g.arity g.out)
        (ffRecordForeign g f) (Y p g k) = Y p g k := by
        have hi : P p (F g.node g.arity g.inlet) (Y p g k) = Y p g k :=
            ff_buffer_read_same p g.node g.arity g.inlet k
        have hd : P p (ffRecordForeign g f) (Y p g k) = Z p := by
            rw [← hi]
            exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (drp_foreign_inlet_disjoint g f)
        have hd' : P p (F g.node g.arity g.out) (Y p g k) = Z p := by
            rw [← hi]
            exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
                (ff_tail_arms_disjoint g.node g.arity g.arity g.out g.inlet g.separate o o)
        unfold omegaHaarCompletion_responseStep
        rw [r234_reflection_zero_mode p _ _ hd, r234_reflection_zero_mode p _ _ (by
            rw [omegaHaarCompletion_reminimize_neg, hd']
            apply omegaHaarCompletion_pair_ext p
            intro z
            rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero])]
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]
    unfold ffRecordMixedStep
    rw [hr,hr]
    exact ⟨(ff_lateral_limit_arrows p g j).1,(ff_lateral_limit_arrows p g j).2.2.1⟩

def ffDRPTrain (p : N) (g : FFLateralSite) (j : TreeN) : List (TreeR QStar) → H p
    | [] => Z p
    | a :: xs => A p (S p a (Y p g j)) (ffDRPTrain p g (s j) xs)

private theorem drp_step_zero (p : N) (g : FFLateralSite) (f : TreeN) :
    ffRecordMixedStep p g f (Z p) = Z p := by
    have he := drp_mixed_scale p g f 𝟘 (Z p)
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at he
    exact he

theorem ff_drp_train_advance (p : N) (g : FFLateralSite) (f j : TreeN)
    (xs : List (TreeR QStar)) :
    ffRecordMixedStep p g f (ffDRPTrain p g (s j) xs) = ffDRPTrain p g j xs := by
    induction xs generalizing j with
    | nil => exact drp_step_zero p g f
    | cons a xs ih =>
        rw [ffDRPTrain, ffDRPTrain, drp_mixed_add, drp_mixed_scale,
            (ff_drp_inlet_transport p g f j).2, ih]

theorem ff_drp_train_at_mouth (p : N) (g : FFLateralSite) (f : TreeN)
    (a : TreeR QStar) (xs : List (TreeR QStar)) :
    ffRecordMixedStep p g f (ffDRPTrain p g o (a :: xs)) =
        A p (S p a (X p g o)) (ffDRPTrain p g o xs) := by
    rw [ffDRPTrain, drp_mixed_add, drp_mixed_scale,
        (ff_drp_inlet_transport p g f o).1, ff_drp_train_advance]

def ffDRPNext (g : FFLateralSite) (f : TreeN) (a t : TreeR QStar) : TreeR QStar :=
    a * (-omegaRealTwo) + t * ffRecordSelfAmplitude g f

def ffDRPEmit (g : FFLateralSite) (f : TreeN) (a t : TreeR QStar) : TreeR QStar :=
    a * ffRecordSelfAmplitude g f + t * (omegaRealTwo * ((𝟙 + -ffRecordAngle g f) * ffRecordAngle g f))

theorem ff_drp_port_step (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : TreeR QStar) :
    ffRecordMixedStep p g f (A p (S p a (X p g o)) (S p t (ffRecordTransverse p g f))) =
        A p (S p (ffDRPEmit g f a t) (X p g (s o))) (S p (ffDRPNext g f a t) (ffRecordTransverse p g f)) := by
    rw [drp_mixed_add, drp_mixed_scale, drp_mixed_scale,
        ff_record_mixed_mouth_decomposition p g f hf, ff_record_mixed_shadow_decomposition p g f hf,
        omegaHaarCompletion_scale_add, omegaHaarCompletion_scale_add]
    simp only [omegaHaarCompletion_scale_mul]
    unfold ffDRPNext ffDRPEmit
    rw [omegaHaarCompletion_scale_add_scalar,omegaHaarCompletion_scale_add_scalar,
        omegaHaarCompletion_add_assoc,omegaHaarCompletion_add_assoc]
    congr 1
    rw [← omegaHaarCompletion_add_assoc,← omegaHaarCompletion_add_assoc]
    congr 1
    exact omegaHaarCompletion_add_comm p _ _

def ffDRPBank (p : N) (g : FFLateralSite) (j : TreeN) : List (TreeR QStar) → H p
    | [] => Z p
    | b :: bs => A p (S p b (X p g (s j))) (ffDRPBank p g (s j) bs)

theorem ff_drp_bank_advance (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (j : TreeN) (bs : List (TreeR QStar)) :
    ffRecordMixedStep p g f (ffDRPBank p g j bs) = ffDRPBank p g (s j) bs := by
    induction bs generalizing j with
    | nil => exact drp_step_zero p g f
    | cons b bs ih =>
        rw [ffDRPBank,ffDRPBank,drp_mixed_add,drp_mixed_scale,ff_record_mixed_passes_tail p g f hf,ih]

def ffDRPState (p : N) (g : FFLateralSite) (f : TreeN) (a t : TreeR QStar)
    (xs bs : List (TreeR QStar)) : H p :=
    A p (A p (S p a (X p g o)) (S p t (ffRecordTransverse p g f)))
      (A p (ffDRPTrain p g o xs) (ffDRPBank p g o bs))

theorem ff_drp_autonomous_round (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t a' : TreeR QStar) (xs bs : List (TreeR QStar)) :
    ffRecordMixedStep p g f (ffDRPState p g f a t (a' :: xs) bs) =
        ffDRPState p g f a' (ffDRPNext g f a t) xs (ffDRPEmit g f a t :: bs) := by
    unfold ffDRPState
    rw [drp_mixed_add,drp_mixed_add p g f (ffDRPTrain p g o (a' :: xs)),
        ff_drp_port_step p g f hf,ff_drp_train_at_mouth,ff_drp_bank_advance p g f hf]
    rw [show ffDRPBank p g o (ffDRPEmit g f a t :: bs) = A p (S p (ffDRPEmit g f a t) (X p g (s o))) (ffDRPBank p g (s o) bs) from rfl]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_add_right]
    simp only [add_assoc, add_comm, add_left_comm]

private theorem drp_train_read_zero (p : N) (g : FFLateralSite) (j : TreeN)
    (xs : List (TreeR QStar)) : B p (X p g (s o)) (ffDRPTrain p g j xs) = 𝟘 := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons a xs ih =>
        rw [ffDRPTrain,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            show B p (X p g (s o)) (Y p g j) = 𝟘 from
                ff_buffer_arms_orthogonal p g.node g.arity g.out g.inlet
                    (fun h => g.separate (congrArg Child.idx h)) (s o) j,
            ih,mul_zero,add_zero]

private theorem drp_deep_bank_read_zero (p : N) (g : FFLateralSite) (j : TreeN)
    (bs : List (TreeR QStar)) : B p (X p g (s o)) (ffDRPBank p g (s j) bs) = 𝟘 := by
    induction bs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons b bs ih =>
        have h : s o ≠ s (s j) := by
            intro he
            have hz := TreeN.succ_injective he
            cases hz
        rw [ffDRPBank,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            show B p (X p g (s o)) (X p g (s (s j))) = 𝟘 from
                (ff_buffer_arm_gram p g.node g.arity g.out).2 (s o) (s (s j)) h,
            ih,mul_zero,add_zero]

theorem ff_drp_fixed_readout (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t a' : TreeR QStar) (xs bs : List (TreeR QStar)) :
    B p (X p g (s o)) (ffRecordMixedStep p g f (ffDRPState p g f a t (a' :: xs) bs)) =
        ffDRPEmit g f a t := by
    have hh : B p (X p g (s o)) (ffRecordTransverse p g f) = 𝟘 := by
        have hx := ff_buffer_read_same p g.node g.arity g.out (s o)
        change P p (F g.node g.arity g.out) (X p g (s o)) = X p g (s o) at hx
        rw [← hx,omegaHaarCompletion_reminimize_selfAdjoint,ff_record_foreign_transverse_dark p g f hf,
            omegaHaarCompletion_pair_zero_right]
    have hn : s o ≠ o := by intro h; cases h
    rw [ff_drp_autonomous_round p g f hf]
    unfold ffDRPState
    rw [show ffDRPBank p g o (ffDRPEmit g f a t :: bs) =
        A p (S p (ffDRPEmit g f a t) (X p g (s o))) (ffDRPBank p g (s o) bs) from rfl]
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hh,
        show B p (X p g (s o)) (X p g o) = 𝟘 from (ff_buffer_arm_gram p g.node g.arity g.out).2 (s o) o hn,
        show B p (X p g (s o)) (X p g (s o)) = 𝟙 from (ff_buffer_arm_gram p g.node g.arity g.out).1 (s o),
        drp_train_read_zero,drp_deep_bank_read_zero,mul_zero,mul_one,zero_add,add_zero]

private def drpEighthQ : QStar := eps (K := QStar) (s (s TreeN.one))
def ffDRPCQ : QStar := (𝟙 + 𝟙) * drpEighthQ + -𝟙

def ffDRPDQ : QStar := (𝟙 + 𝟙) * ((𝟙 + -drpEighthQ) * drpEighthQ)

theorem ff_drp_binary_ternary_coeffs (g : FFLateralSite) (hg : g.arity = o) :
    ffRecordSelfAmplitude g TreeN.one = ofQ ffDRPCQ ∧
        omegaRealTwo * ((𝟙 + -ffRecordAngle g TreeN.one) * ffRecordAngle g TreeN.one) = ofQ ffDRPDQ := by
    unfold ffDRPCQ ffDRPDQ
    have ha : ffRecordAngle g TreeN.one = ofQ drpEighthQ := ff_record_binary_ternary_angle g hg
    constructor
    · unfold ffRecordSelfAmplitude omegaRealTwo
      rw [ha]
      change (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) * ofQ drpEighthQ + -ofQ (𝟙 : QStar) = _
      rw [← ofQ_neg,← ofQ_add,← ofQ_mul,← ofQ_add]
    · unfold omegaRealTwo
      rw [ha]
      change (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) * ((ofQ (𝟙 : QStar) + -ofQ drpEighthQ) * ofQ drpEighthQ) = _
      rw [← ofQ_neg,← ofQ_add,← ofQ_add,← ofQ_mul,← ofQ_mul]

theorem ff_drp_same_local_initial (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t t' : TreeR QStar) (xs bs : List (TreeR QStar)) :
    P p (F g.node g.arity g.out) (ffDRPState p g f a t xs bs) =
        P p (F g.node g.arity g.out) (ffDRPState p g f a t' xs bs) := by
    unfold ffDRPState
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        ff_record_foreign_transverse_dark p g f hf,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero]

def ffDRPRun (p : N) (g : FFLateralSite) (f : TreeN) : TreeN → H p → H p
    | [], x => x
    | _ :: n, x => ffDRPRun p g f n (ffRecordMixedStep p g f x)

def ffDRPTerminal (g : FFLateralSite) (f : TreeN) (a t : TreeR QStar)
    (xs bs : List (TreeR QStar)) : TreeR QStar × TreeR QStar × List (TreeR QStar) :=
    match xs with
    | [] => (a,t,bs)
    | a' :: ys => ffDRPTerminal g f a' (ffDRPNext g f a t) ys (ffDRPEmit g f a t :: bs)

theorem ff_drp_run_train (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : TreeR QStar) (xs bs : List (TreeR QStar)) :
    ffDRPRun p g f (LocalStar.countL xs) (ffDRPState p g f a t xs bs) =
        let r := ffDRPTerminal g f a t xs bs
        ffDRPState p g f r.1 r.2.1 [] r.2.2 := by
    induction xs generalizing a t bs with
    | nil => rfl
    | cons a' xs ih =>
        change ffDRPRun p g f (LocalStar.countL xs)
          (ffRecordMixedStep p g f (ffDRPState p g f a t (a' :: xs) bs)) =
          (let r := ffDRPTerminal g f a' (ffDRPNext g f a t) xs (ffDRPEmit g f a t :: bs)
           ffDRPState p g f r.1 r.2.1 [] r.2.2)
        rw [ff_drp_autonomous_round p g f hf]
        exact ih a' (ffDRPNext g f a t) (ffDRPEmit g f a t :: bs)

#print axioms LocalStar.Rootless.ff_drp_inlet_transport
#print axioms LocalStar.Rootless.ff_drp_train_advance
#print axioms LocalStar.Rootless.ff_drp_train_at_mouth
#print axioms LocalStar.Rootless.ff_drp_port_step
#print axioms LocalStar.Rootless.ff_drp_bank_advance
#print axioms LocalStar.Rootless.ff_drp_autonomous_round
#print axioms LocalStar.Rootless.ff_drp_fixed_readout
#print axioms LocalStar.Rootless.ff_drp_binary_ternary_coeffs
#print axioms LocalStar.Rootless.ff_drp_same_local_initial
#print axioms LocalStar.Rootless.ff_drp_run_train

end LocalStar.Rootless
