import Phase3_0052.EdgeTail
import Phase3_0053.FiniteDensity

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem p3bc_scaled_square_bound (s a z d : TreeR QStar)
    (hs : (s*s)*d = 𝟙) (hz : z*z ≤ (a*d)*(a*d)) :
    (s*z)*(s*z) ≤ (a*a)*d := by
  have h := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg s) hz
  rw [← mul_mul_mul_comm s z s z] at h
  have he : (s*s)*((a*d)*(a*d)) = (a*a)*d := by
    rw [mul_mul_mul_comm a d a d,mul_left_comm (s*s) (a*a) (d*d),← mul_assoc (s*s) d d,hs,one_mul]
  rw [he] at h
  exact h

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "t" => omegaSelectedWordNode TreeN.zero o (x::ρ)
local notation "Y" => p3dStage o b (x::ρ)
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "C" => p3bbProfileC b (x::ρ)
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "d" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))

theorem p3bc_word_admitted (w : Word TreeN) (n : TreeN) (hn : TreeN.PathLE (ArityEmbedding.bound w) n) :
    ∀ j, InL j w → TreeN.PathLT j (r248Arity (b+n)) := by
  intro j hj
  apply TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound hj)
  apply TreeN.le_trans hn
  apply TreeN.le_trans _ (TreeN.le_of_lt (TreeN.lt_succ_self _))
  apply TreeN.le_trans _ (TreeN.le_of_lt (TreeN.lt_succ_self _))
  rw [TreeN.add_comm b n]
  exact TreeN.le_add n b

theorem p3bc_inner_edge_weight (w : Word TreeN) (c n : TreeN)
    (hn : TreeN.PathLE (ArityEmbedding.bound (c::w)) n) :
    let a : QStar := natCast (TreeN.succ (Word.depth w)) * inv C
    r164EdgeCoord o (U n) (omegaDescend TreeN.zero t w,c) *
      r164EdgeCoord o (U n) (omegaDescend TreeN.zero t w,c) ≤ TreeR.ofQ (a*a) * d n := by
  let k := TreeN.succ (Word.depth w)
  let a : QStar := natCast k * inv C
  let v := omegaNoteDecay (TreeN.succ (b+n)) k
  let v' := omegaNoteDecay (TreeN.succ (b+TreeN.succ n)) k
  let g := inv (r249M (b+n)) + -inv (r249P (b+n))
  let s := p3fUnitScale b (x::ρ) n
  let e : OmegaOrientedEdge TreeN.zero := (omegaDescend TreeN.zero t w,c)
  let dq := p3fIncrementQ b (x::ρ) n
  have hp := p3bb_profileC_pos b x ρ
  have hd : dq = (C*C)*g := by
    dsimp only [dq,g]
    rw [p3bb_increment_factor,TreeN.add_succ] <;> rfl
  have hg := p3bb_arity_reciprocal_gap (b+n)
  have hv := p3bb_decay_lipschitz (TreeN.succ (b+n)) (TreeN.succ (b+TreeN.succ n))
    (TreeN.PathLE.succ_le _ _ (TreeN.add_le_add_left b (TreeN.le_succ n))) k
  have hg' : inv (omegaNoteArity (TreeN.succ (b+n))) + -inv (omegaNoteArity (TreeN.succ (b+TreeN.succ n))) ≤ g := by
    rw [TreeN.add_succ]
    exact hg
  have hv0 : (𝟘 : QStar) ≤ v + -v' := hv.1
  have hv1 : v + -v' ≤ natCast k * g :=
    TOField.le_trans hv.2 (TOField.mul_le_mul_of_nonneg_left (TOField.natCast_nonneg k) hg')
  have ha : a*dq = C*(natCast k*g) := by
    rw [hd]
    change (natCast k * inv C)*((C*C)*g) = _
    rw [← mul_assoc,mul_mul_mul_comm (natCast k) (inv C) C C,inv_mul_cancel' (LocalStar.ne_zero_of_pos hp),mul_one,mul_comm (natCast k) C,mul_assoc]
  have hz0 : (𝟘 : QStar) ≤ C*(v + -v') := TOField.mul_nonneg (TOField.le_of_lt hp) hv0
  have hz1 : C*(v + -v') ≤ a*dq := by
    rw [ha]
    exact TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hp) hv1
  have hsquare : (C*(v + -v'))*(C*(v + -v')) ≤ (a*dq)*(a*dq) :=
    TOField.le_trans (TOField.mul_le_mul_of_nonneg_left hz0 hz1)
      (TOField.mul_le_mul_of_nonneg_right (TOField.le_trans hz0 hz1) hz1)
  have hq : TreeR.ofQ (C*(v + -v')) * TreeR.ofQ (C*(v + -v')) ≤
      (TreeR.ofQ a * TreeR.ofQ dq)*(TreeR.ofQ a * TreeR.ofQ dq) := by
    rw [← TreeR.ofQ_mul (C*(v + -v')) (C*(v + -v')),← TreeR.ofQ_mul a dq,← TreeR.ofQ_mul (a*dq) (a*dq)]
    exact TreeR.ofQ_le_ofQ hsquare
  have hread : r164EdgeCoord o (U n) e = -(s * TreeR.ofQ (C*(v + -v'))) := by
    rw [p3ax_unit_edge_read o b x ρ n e]
    change s*(r164EdgeCoord o (Y (TreeN.succ n)) e + -r164EdgeCoord o (Y n) e) = _
    rw [p3bb_stable_edge_profile o b x ρ (TreeN.succ n) w c
      (p3bc_word_admitted b (c::w) _ (TreeN.le_trans hn (TreeN.le_succ n))),
      p3bb_stable_edge_profile o b x ρ n w c (p3bc_word_admitted b (c::w) _ hn)]
    rw [neg_add,add_add_add_comm,add_neg_cancel,zero_add]
    have heq : TreeR.ofQ (C*v') + -TreeR.ofQ (C*v) = -TreeR.ofQ (C*(v + -v')) := by
      rw [← TreeR.ofQ_neg (C*v),← TreeR.ofQ_add,← TreeR.ofQ_neg (C*(v + -v'))]
      apply congrArg TreeR.ofQ
      rw [left_distrib,mul_neg,neg_add,neg_neg,add_comm]
    change s*(TreeR.ofQ (C*v') + -TreeR.ofQ (C*v)) = _
    rw [heq,mul_neg]
  change r164EdgeCoord o (U n) e * r164EdgeCoord o (U n) e ≤ TreeR.ofQ (a*a) * TreeR.ofQ dq
  rw [hread,neg_mul_neg,TreeR.ofQ_mul]
  exact p3bc_scaled_square_bound s (TreeR.ofQ a) (TreeR.ofQ (C*(v + -v'))) (TreeR.ofQ dq)
    (p3f_unit_scale_certificate b x ρ n) hq

theorem p3bc_outer_edge_zero (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ OmegaInCone TreeN.zero t e.1) (n : TreeN) : r164EdgeCoord o (U n) e = 𝟘 := by
  apply p3ay_unit_omission_upper o b x ρ n e
  intro m hm
  obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero t (r248Arity (b+TreeN.succ n)) m e hm
  apply he
  exact ⟨ArityEmbedding.wordOmega w,(congrArg Prod.fst hw).symm⟩

theorem p3bc_edge_weight_exists (e : OmegaOrientedEdge TreeN.zero) :
    ∃ K : QStar, 𝟘 ≤ K ∧ ∃ N : TreeN, ∀ n, TreeN.PathLE N n →
      r164EdgeCoord o (U n) e*r164EdgeCoord o (U n) e ≤ TreeR.ofQ K * d n := by
  letI : Decidable (OmegaInCone TreeN.zero t e.1) := omegaConeDecidable t e.1
  by_cases he : OmegaInCone TreeN.zero t e.1
  · obtain ⟨w,hw⟩ := he
    let a : QStar := natCast (TreeN.succ (Word.depth w))*inv C
    refine ⟨a*a,LocalStar.mul_self_nonneg a,ArityEmbedding.bound (e.2::w),?_⟩
    intro n hn
    have heq : (omegaDescend TreeN.zero t w,e.2) = e := Prod.ext hw rfl
    rw [← heq]
    exact p3bc_inner_edge_weight o b x ρ w e.2 n hn
  · refine ⟨𝟘,TOField.le_refl _,TreeN.zero,?_⟩
    intro n _
    rw [p3bc_outer_edge_zero o b x ρ e he n,TreeR.ofQ_zero,zero_mul,zero_mul] <;> exact TreeR.le_refl _

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bc_word_admitted
#print axioms LocalStar.Rootless.p3bc_inner_edge_weight
#print axioms LocalStar.Rootless.p3bc_outer_edge_zero
#print axioms LocalStar.Rootless.p3bc_edge_weight_exists
