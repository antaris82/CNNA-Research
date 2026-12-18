import Phase3_0212.C99Core
import Phase3_0212.C103Frame
-- CL-99 (claim c59a2cd65b5d440fb95c18953e456875): accepted candidate file candidates/CL-99/c59a2cd65b5d440fb95c18953e456875/C99Carrier.lean, body verbatim; integrated as native module Phase3_0212.C99Carrier; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps

namespace LocalStar.Rootless

open SComplex

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Q" => QStar
local notation "C" => ffMCSiblingChart
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize

theorem c99_chart_congr (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    {f g : Child (r248Arity k) → Q} (h : ∀ i, InL i L → f i = g i) :
    C o k L f = C o k L g := by
    apply omegaHaarCompletion_pair_ext o
    intro z
    unfold ffMCSiblingChart
    rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
    exact sumRL_congr L (fun i hi => by rw [h i hi])

theorem c99_chart_zero (o : N) (k : TreeN) (L : List (Child (r248Arity k))) :
    C o k L (fun _ => 𝟘) = Z o := by
    apply omegaHaarCompletion_pair_ext o
    intro z
    unfold ffMCSiblingChart
    rw [p3b_finite_linear_sum_pair,omegaHaarCompletion_pair_zero_right]
    apply sumRL_eq_zero
    intro i _
    rw [ofQ_zero,zero_mul]

theorem c99_chart_scale (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (f : Child (r248Arity k) → Q) (a : Q) :
    S o (ofQ a) (C o k L f) = C o k L (fun i => a*f i) := by
    apply omegaHaarCompletion_pair_ext o
    intro z
    unfold ffMCSiblingChart
    rw [omegaHaarCompletion_pair_scale_right,p3b_finite_linear_sum_pair,
        p3b_finite_linear_sum_pair,← sumRL_mul_left]
    apply sumRL_congr
    intro i _
    rw [ofQ_mul,mul_assoc]

theorem c99_chart_add (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (f g : Child (r248Arity k) → Q) :
    A o (C o k L f) (C o k L g) = C o k L (fun i => f i+g i) := by
    apply omegaHaarCompletion_pair_ext o
    intro z
    unfold ffMCSiblingChart
    rw [omegaHaarCompletion_pair_add_right,p3b_finite_linear_sum_pair,
        p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,← sumRL_add]
    apply sumRL_congr
    intro i _
    rw [ofQ_add,right_distrib]

def c99CarrierResidual (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (x : H o) : H o :=
    S o (ofQ (r249P k)) (A o x
      (S o (ofQ (-(r249P k*r249P k))) (P o (r249Base o k) (ffMCSiblingSum o k L x))))

theorem c99_carrier_residual (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → Q) :
    c99CarrierResidual o k L (C o k L f) = S o (ofQ (sumL L f)) (C o k L (fun _ => 𝟙)) := by
    unfold c99CarrierResidual
    rw [ff_mc_sibling_chart_compression,c99_chart_scale,c99_chart_add,c99_chart_scale,c99_chart_scale]
    apply c99_chart_congr
    intro i hi
    rw [mul_one,neg_mul]
    exact ff_ew_record_residual_sum k L hL f i hi

theorem c99_gap (k : TreeN) (L : List (Child (r248Arity k)))
    (h : TreeN.PathLT (Word.depth L) (r248Arity k)) :
    r249P k + -natCast (K := QStar) (Word.depth L) ≠ 𝟘 := by
    intro hn
    have hh : natCast (K := QStar) (Word.depth L) < r249P k := natCast_lt h
    exact (TOField.ne_of_lt hh) (eq_of_add_neg_eq_zero hn).symm

theorem c99_proper_chart_injective (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (hproper : TreeN.PathLT (Word.depth L) (r248Arity k))
    {f g : Child (r248Arity k) → Q} (h : C o k L f = C o k L g) :
    ∀ j, InL j L → f j = g j := by
    have hz : C o k L (fun i => f i + -𝟙*g i) = Z o := by
        rw [← c99_chart_add,← c99_chart_scale,h]
        apply omegaHaarCompletion_pair_ext o
        intro z
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            ofQ_neg,ofQ_one,neg_mul,one_mul,add_neg_cancel,omegaHaarCompletion_pair_zero_right]
    intro j hj
    have e := c103_actual_chart_zero_coefficients o k L hL _ (c99_gap k L hproper) hz j hj
    rw [neg_mul,one_mul] at e
    exact eq_of_add_neg_eq_zero e

theorem c99_proper_collective_ne_zero (o : N) (k : TreeN)
    (L : List (Child (r248Arity k))) (hL : NodupL L)
    (hproper : TreeN.PathLT (Word.depth L) (r248Arity k))
    (j : Child (r248Arity k)) (hj : InL j L) :
    C o k L (fun _ => 𝟙) ≠ Z o := by
    intro hz
    have h := c103_actual_chart_zero_coefficients o k L hL _ (c99_gap k L hproper) hz j hj
    exact LocalStar.ne_zero_of_pos zero_lt_one h

theorem c99_carrier_delta (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (j : Child (r248Arity k)) (hj : InL j L) (a : Q) :
    c99CarrierResidual o k L (C o k L (fun i => pt j i*a)) =
      S o (ofQ a) (C o k L (fun _ => 𝟙)) := by
    rw [c99_carrier_residual o k L hL,c99_delta_sum L hL j hj]

theorem c99_carrier_empty (o : N) (k : TreeN) (f : Child (r248Arity k) → Q) :
    c99CarrierResidual o k [] (C o k [] f) = Z o := by
    rw [c99_carrier_residual o k [] True.intro,sumL_nil,ofQ_zero,omegaHaarCompletion_scale_zero]

theorem c99_carrier_image (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (j : Child (r248Arity k)) (hj : InL j L) (y : H o) :
    (∃ f, c99CarrierResidual o k L (C o k L f) = y) ↔
      (∃ a : Q, S o (ofQ a) (C o k L (fun _ => 𝟙)) = y) := by
    constructor
    · intro ⟨f,h⟩
      exact ⟨sumL L f,(c99_carrier_residual o k L hL f).symm.trans h⟩
    · intro ⟨a,h⟩
      exact ⟨fun i => pt j i*a,(c99_carrier_delta o k L hL j hj a).trans h⟩

theorem c99_carrier_square (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → Q) :
    c99CarrierResidual o k L (c99CarrierResidual o k L (C o k L f)) =
      S o (ofQ (c99Count L)) (c99CarrierResidual o k L (C o k L f)) := by
    rw [c99_carrier_residual o k L hL f,
        c99_chart_scale o k L (fun _ => 𝟙),c99_carrier_residual o k L hL]
    have h : sumL L (fun _ => sumL L f*𝟙) = c99Count L * sumL L f := by
        rw [c99_sum_const,mul_one]
    rw [h,← c99_chart_scale o k L (fun _ => 𝟙) (sumL L f),
        omegaHaarCompletion_scale_mul,← ofQ_mul]

theorem c99_carrier_full (o : N) (k : TreeN) (f : Child (r248Arity k) → Q) :
    c99CarrierResidual o k (Child.enum (r248Arity k)) (C o k (Child.enum (r248Arity k)) f) = Z o := by
    rw [c99_carrier_residual o k _ (Child.nodup_enum _),c103_full_collective_zero,
        omegaHaarCompletion_scale_zeroVector]

theorem c99_full_kernel_constants (o : N) (k : TreeN) (f : Child (r248Arity k) → Q) :
    C o k (Child.enum (r248Arity k)) f = Z o ↔ ∃ a : Q, ∀ i, f i = a := by
    let L := Child.enum (r248Arity k)
    constructor
    · intro h
      refine ⟨inv (r249P k)*sumL L f,?_⟩
      intro i
      have hh := c103_actual_chart_zero_row o k L (Child.nodup_enum _) f i (Child.mem_enum _ i) h
      have he := congrArg (fun x : Q => inv (r249P k)*x) hh
      change inv (r249P k)*(r249P k*f i) = _ at he
      have hp : r249P k ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ k)
      rw [← mul_assoc,inv_mul_cancel' hp,one_mul] at he
      exact he
    · intro ⟨a,ha⟩
      calc
          C o k L f = C o k L (fun _ => a*𝟙) := c99_chart_congr o k L (fun i _ => by rw [ha i,mul_one])
          _ = Z o := by
              rw [← c99_chart_scale o k L (fun _ => 𝟙),c103_full_collective_zero,
                  omegaHaarCompletion_scale_zeroVector]

theorem c99_proper_carrier_kernel (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (hproper : TreeN.PathLT (Word.depth L) (r248Arity k))
    (j : Child (r248Arity k)) (hj : InL j L) (f : Child (r248Arity k) → Q) :
    c99CarrierResidual o k L (C o k L f) = Z o ↔ sumL L f = 𝟘 := by
    rw [c99_carrier_residual o k L hL,c99_chart_scale]
    constructor
    · intro hz
      have e := c103_actual_chart_zero_coefficients o k L hL _ (c99_gap k L hproper) hz j hj
      rwa [mul_one] at e
    · intro h
      have hzero := c99_chart_zero o k L
      have e : C o k L (fun _ => sumL L f*𝟙) = C o k L (fun _ => 𝟘) :=
          c99_chart_congr o k L (fun _ _ => by rw [h,zero_mul])
      exact e.trans hzero

theorem c99_no_singleton_carrier (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (hproper : TreeN.PathLT (Word.depth L) (r248Arity k))
    {i j : Child (r248Arity k)} (hi : InL i L) (hne : i ≠ j)
    (f : Child (r248Arity k) → Q) (hs : sumL L f ≠ 𝟘) (a : Q) :
    c99CarrierResidual o k L (C o k L f) ≠ C o k L (fun t => pt j t*a) := by
    intro he
    rw [c99_carrier_residual o k L hL,c99_chart_scale] at he
    have e := c99_proper_chart_injective o k L hL hproper he i hi
    rw [mul_one,pt_ne hne,zero_mul] at e
    exact hs e

theorem c99_carrier_energy (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → Q) :
    omegaHaarCompletion_energy o (c99CarrierResidual o k L (C o k L f)) =
      ofQ ((sumL L f*sumL L f) *
        (c99Count L*(inv (r249M k)*(r249P k + -c99Count L)))) := by
    rw [c99_carrier_residual o k L hL,omegaHaarCompletion_energy_scale,
        ff_mc_sibling_chart_energy o k L hL,← ofQ_mul,← ofQ_mul]
    have hs : sumL L (fun _ => (𝟙 : Q)) = c99Count L := by
        rw [c99_sum_const,mul_one]
    rw [hs,mul_one,one_mul,c99_sum_const]

theorem c99_proper_contrast_witness (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (hproper : TreeN.PathLT (Word.depth L) (r248Arity k))
    {i j : Child (r248Arity k)} (hi : InL i L) (hj : InL j L) (hne : i ≠ j) :
    ∃ f : Child (r248Arity k) → Q, sumL L f = 𝟘 ∧ C o k L f ≠ Z o := by
    let f : Child (r248Arity k) → Q := fun t => pt i t + -pt j t
    have sum_pt (a : Child (r248Arity k)) (ha : InL a L) : sumL L (pt a) = 𝟙 := by
        have h := c99_delta_sum L hL a ha 𝟙
        have hh : sumL L (fun t => pt a t*𝟙) = sumL L (pt a) :=
            sumL_congr (fun t _ => mul_one (pt a t))
        exact hh.symm.trans h
    refine ⟨f,?_,?_⟩
    · change sumL L (fun t => pt i t + -pt j t) = 𝟘
      rw [sumL_sub,sum_pt i hi,sum_pt j hj,add_neg_cancel]
    · intro hz
      have e := c103_actual_chart_zero_coefficients o k L hL _ (c99_gap k L hproper) hz i hi
      change pt i i + -pt j i = 𝟘 at e
      rw [pt_self,pt_ne hne,neg_zero,add_zero] at e
      exact LocalStar.ne_zero_of_pos zero_lt_one e

theorem c99_chart_full_order (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (hcover : ∀ i, InL i L) (f : Child (r248Arity k) → Q) :
    C o k L f = C o k (Child.enum (r248Arity k)) f := by
    apply omegaHaarCompletion_pair_ext o
    intro z
    unfold ffMCSiblingChart
    rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
    apply sumRL_perm hL (Child.nodup_enum _)
    intro i
    exact ⟨fun _ => Child.mem_enum _ i,fun _ => hcover i⟩

theorem c99_carrier_full_any_order (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (hcover : ∀ i, InL i L) (f : Child (r248Arity k) → Q) :
    c99CarrierResidual o k L (C o k L f) = Z o := by
    rw [c99_carrier_residual o k L hL,c99_chart_full_order o k L hL hcover,
        c103_full_collective_zero,omegaHaarCompletion_scale_zeroVector]

end LocalStar.Rootless
