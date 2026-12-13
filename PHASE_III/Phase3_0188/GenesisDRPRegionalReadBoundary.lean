import Phase3_0188.GenesisDRPSiblingBoxes
import Phase3_0187.GenesisDRPBeforeRead
import Phase3_0174.GenesisLocalComplexCut
import Phase3_0118.RegionalAccess
import LocalStar.BarycentricRealFlow

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open LocalStar.SComplex

local notation "o" => TreeN.zero
local notation "i1" => TreeN.succ o
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "Rf" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "En" => omegaHaarCompletion_energy
local notation "c" => ffRecordSelfAmplitude
local notation "X" => ffLateralOut
local notation "U" => p3psWord

theorem ff_drp_noncross_word_read (p : N) (j : OmegaHaarAnchorIndex)
    (cuts : List OmegaHaarAnchorIndex)
    (h : ∀ a, a ∈ cuts → p3accBoundaryAlphabet j a) (x : H p) :
    P p j (U p cuts x) = U p cuts (P p j x) := by
    induction cuts generalizing x with
    | nil => rfl
    | cons a cuts ih =>
        change P p j (U p cuts (Rf p a x)) = U p cuts (Rf p a (P p j x))
        rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
            (p3acc_boundary_reflection_commute_iff p j a).mpr (h a (List.mem_cons_self ..))]

theorem ff_drp_sibling_noncross_blind (p : N) (cuts : List OmegaHaarAnchorIndex)
    (h : ∀ a, a ∈ cuts → p3accBoundaryAlphabet (ffDRPSiblingCut p false) a)
    (a b d : F) :
    P p (ffDRPSiblingCut p false) (U p cuts (ffDRPSiblingState p a b)) =
      P p (ffDRPSiblingCut p false) (U p cuts (ffDRPSiblingState p a d)) := by
    rw [ff_drp_noncross_word_read p _ cuts h,ff_drp_noncross_word_read p _ cuts h,
        (ff_drp_sibling_initial_cuts p a b).1,(ff_drp_sibling_initial_cuts p a d).1]

theorem ff_drp_box_signed_coordinate (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : Bool) :
    B p (X p g i1) (ffDRPBoxRead p g false (ffDRPBoxFront p g f b)) =
      if b then c g f else -(c g f) := by
    cases b
    · have h : ffDRPBoxFront p g f false = ffDRPBank p g o [-(c g f),-(c g f)] := by
        unfold ffDRPBoxFront
        simp only [Bool.false_eq_true,ite_false,ff_drp_before_read_front p g f hf,
            neg_zero,add_zero,mul_one]
      rw [h,(ff_drp_box_read_pair p g _ _).1,omegaHaarCompletion_pair_scale_right,
          ff_lateral_out_unit,mul_one] <;> rfl
    · have h : ffDRPBoxFront p g f true = ffDRPBank p g o [c g f,-(c g f)] := by
        unfold ffDRPBoxFront
        simp only [ite_true,ff_drp_before_read_front p g f hf,zero_add,mul_one,mul_neg,neg_neg]
      rw [h,(ff_drp_box_read_pair p g _ _).1,omegaHaarCompletion_pair_scale_right,
          ff_lateral_out_unit,mul_one] <;> rfl

theorem ff_drp_box_signed_prediction (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (b : Bool) :
    let t := c g f
    let v := B p (X p g i1) (ffDRPBoxRead p g false (ffDRPBoxFront p g f b))
    t*t + -(t*v) = En p (P p (ffDRPRegisterCut g false)
        (ffDRPWriteRegisters p g (ffDRPBoxFront p g f b))) := by
    dsimp only
    obtain ⟨h0,h1,_,_⟩ := ff_drp_box_common_gate_reads p g h f hf
    rw [ff_drp_box_signed_coordinate p g f hf]
    cases b
    · change c g f*c g f + -(c g f*(-(c g f))) = _
      rw [h0,mul_neg,neg_neg,left_distrib] <;> simp only [mul_one]
    · change c g f*c g f + -(c g f*c g f) = _
      rw [h1,add_neg_cancel]

theorem ff_drp_two_value_error_sum (q z : F) :
    q ≤ absR (q + -z) + absR z := by
    have h := absR_sub_triangle q z (𝟘 : F)
    simp only [neg_zero,add_zero] at h
    exact TreeR.le_trans (le_absR q) h

theorem ff_drp_two_value_error_budget (q z e : F)
    (h0 : absR z ≤ e) (h1 : absR (q + -z) ≤ e) : q ≤ e+e :=
    TreeR.le_trans (ff_drp_two_value_error_sum q z) (TreeR.add_le_add h1 h0)

theorem ff_drp_two_value_midpoint (m : F) (hm : 𝟘 ≤ m) :
    absR m = m ∧ absR ((m+m) + -m) = m := by
    refine ⟨absR_of_nonneg hm,?_⟩
    rw [add_assoc,add_neg_cancel,add_zero,absR_of_nonneg hm]

theorem ff_drp_box_even_prediction_budget (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) {α β : Type}
    (q0 : H p → α) (q1 : H p → β)
    (even0 : ∀ x, q0 (S p (-𝟙) x) = q0 x)
    (even1 : ∀ x, q1 (S p (-𝟙) x) = q1 x) (predict : α → β → F) (ε : F) :
    let y := fun b => predict (q0 (ffDRPBoxRead p g false (ffDRPBoxFront p g f b)))
        (q1 (ffDRPBoxRead p g true (ffDRPBoxFront p g f b)))
    let v := fun b => En p (P p (ffDRPRegisterCut g false)
        (ffDRPWriteRegisters p g (ffDRPBoxFront p g f b)))
    absR (v false + -(y false)) ≤ ε → absR (v true + -(y true)) ≤ ε →
        c g f*c g f*(𝟙+𝟙) ≤ ε+ε := by
    dsimp only
    intro he0 he1
    have hh : predict (q0 (ffDRPBoxRead p g false (ffDRPBoxFront p g f false)))
        (q1 (ffDRPBoxRead p g true (ffDRPBoxFront p g f false))) =
        predict (q0 (ffDRPBoxRead p g false (ffDRPBoxFront p g f true)))
        (q1 (ffDRPBoxRead p g true (ffDRPBoxFront p g f true))) := by
        rw [ff_drp_box_single_even_blind p g f hf false q0 even0,
            ff_drp_box_single_even_blind p g f hf true q1 even1]
    obtain ⟨hb,hd,_,_⟩ := ff_drp_box_common_gate_reads p g h f hf
    rw [hb] at he0
    rw [hd,zero_add,absR_neg,← hh] at he1
    exact ff_drp_two_value_error_budget _ _ _ he1 he0

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_noncross_word_read
#print axioms LocalStar.Rootless.ff_drp_sibling_noncross_blind
#print axioms LocalStar.Rootless.ff_drp_box_signed_coordinate
#print axioms LocalStar.Rootless.ff_drp_box_signed_prediction
#print axioms LocalStar.Rootless.ff_drp_two_value_error_sum
#print axioms LocalStar.Rootless.ff_drp_two_value_error_budget
#print axioms LocalStar.Rootless.ff_drp_two_value_midpoint
#print axioms LocalStar.Rootless.ff_drp_box_even_prediction_budget
