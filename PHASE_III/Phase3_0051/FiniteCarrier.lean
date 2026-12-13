import Phase3_0051.RootProbes

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "t" => omegaSelectedWordNode TreeN.zero o (x::ρ)
local notation "Y" => p3dStage o b (x::ρ)
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "s" => p3fUnitScale b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "R" => p3hPairRealize o b x ρ
local notation "H" => P3hPairSpace o b x ρ
local notation "q" => p3baArity b
local notation "C" => (r249NormSq b (Word.depth (x::ρ)) * (natCast (TreeN.succ b) * inv (natCast (r248Arity b))))

theorem p3ba_limit_scaled_coeff (i : TreeN) : s i * E (U i) L = 𝟙 := by
  rw [p3j_limit_increment_coefficient]
  unfold p3fUnitIncrement
  rw [omegaHaarCompletion_pair_scale_left,p3f_increment_pair_rational,← mul_assoc]
  exact p3f_unit_scale_certificate b x ρ i

theorem p3ba_tail_constant (F : List (OmegaOrientedEdge TreeN.zero)) (A : H) (hF : r178FiniteSupported o F (R A)) :
    ∃ n : TreeN, ∃ r : TreeR QStar, ∀ i, TreeN.PathLE n i → s i * E (U i) (R A) = r := by
  let n := ArityEmbedding.bound (mapL Prod.snd F)
  refine ⟨n,s n * E (U n) (R A),?_⟩
  intro i hi
  obtain ⟨k,rfl⟩ := TreeN.exists_of_le hi
  clear hi
  induction k with
  | nil => exact congrArg (fun m => s m * E (U m) (R A)) (TreeN.add_zero n)
  | cons u k ih =>
    cases u
    change s (n+TreeN.succ k) * E (U (n+TreeN.succ k)) (R A) = _
    rw [TreeN.add_succ,← p3ba_probe_tail_step o b x ρ F A hF (n+k) (TreeN.le_add n k)]
    exact ih

theorem p3ba_tail_representation (A : H) (n : TreeN) (r : TreeR QStar)
    (hr : ∀ i, TreeN.PathLE n i → s i * E (U i) (R A) = r) :
    R A = omegaHaarCompletion_add o (p3gFiniteProjection o b (x::ρ) (p3gPrefix n) (R A))
      (omegaHaarCompletion_scale o r (omegaHaarCompletion_difference o L (Y n))) := by
  obtain ⟨B,hB⟩ := p3j_limit_in_pair_image o b x ρ
  have ht : ∀ i, TreeN.PathLE n i → p3iPairCoefficient o b x ρ A i = r * p3iPairCoefficient o b x ρ B i := by
    intro i hi
    change E (U i) (R A) = r * E (U i) (R B)
    rw [hB]
    calc
      _ = (s i * E (U i) (R A)) * E (U i) L := by
        rw [mul_comm (s i) (E (U i) (R A)),mul_assoc,p3ba_limit_scaled_coeff,mul_one]
      _ = _ := by rw [hr i hi]
  have he := p3ay_tail_reduction o b x ρ A B n r ht
  rw [hB,show p3gFiniteProjection o b (x::ρ) (p3gPrefix n) L = Y n from p3j_limit_prefix_stage o b x ρ n] at he
  exact he

theorem p3ba_prefix_omitted (n : TreeN) (X : R174Vector o) (e : OmegaOrientedEdge TreeN.zero)
    (he : r185OmitRegion e (r249Deep o b (b+n) (x::ρ))) :
    r164EdgeCoord o (p3gFiniteProjection o b (x::ρ) (p3gPrefix n) X) e = 𝟘 := by
  unfold r164EdgeCoord p3gFiniteProjection
  rw [omegaHaarCompletion_pair_comm o _ (r163EdgeUnit o e),p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_eq_zero
  intro i hi
  rw [omegaHaarCompletion_pair_comm o (r163EdgeUnit o e) (U i)]
  change E (U i) X * r164EdgeCoord o (U i) e = 𝟘
  rw [p3ay_unit_omission_upper o b x ρ i e (p3ay_omission_down o b x ρ (TreeN.succ i) n
    (TreeN.succ_le_of_lt ((p3g_prefix_mem n i).mp hi)) e he),mul_zero]

end

def p3baRepeatWord {α : Type} (c : α) : TreeN → Word α
  | [] => []
  | _::n => c::p3baRepeatWord c n

theorem p3ba_repeat_depth {α : Type} (c : α) (n : TreeN) : Word.depth (p3baRepeatWord c n) = n := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change TreeN.succ (Word.depth (p3baRepeatWord c n)) = TreeN.succ n
    rw [ih]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "t" => omegaSelectedWordNode TreeN.zero o (x::ρ)
local notation "Y" => p3dStage o b (x::ρ)
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "s" => p3fUnitScale b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "R" => p3hPairRealize o b x ρ
local notation "H" => P3hPairSpace o b x ρ
local notation "q" => p3baArity b
local notation "P" => p3gFiniteProjection o b (x::ρ)
local notation "N" => r249NormSq b (Word.depth (x::ρ))

theorem p3ba_exit_pivot (n : TreeN) (F : List (OmegaOrientedEdge TreeN.zero)) (X : R174Vector o)
    (hF : r178FiniteSupported o F X) :
    ∃ e : OmegaOrientedEdge TreeN.zero, ∃ v : QStar, v ≠ 𝟘 ∧ r164EdgeCoord o X e = 𝟘 ∧
      r164EdgeCoord o L e = 𝟘 ∧ r185OmitRegion e (r249Deep o b (b+n) (x::ρ)) ∧
      r164EdgeCoord o (Y (TreeN.succ n)) e = TreeR.ofQ v := by
  let c : Child (r248Arity (b+TreeN.succ n)) := ⟨q n,p3ba_arity_strict b n (TreeN.succ n) (TreeN.lt_succ_self n)⟩
  let w := c::p3baRepeatWord c (omegaFiniteGradientCylinderDepth t F)
  let e : OmegaOrientedEdge TreeN.zero := (omegaSelectedWordNode TreeN.zero t w,c.idx)
  let v : QStar := N * ((natCast (TreeN.succ b) * inv (natCast (r248Arity b))) *
    omegaNoteDecay (TreeN.succ (b+TreeN.succ n)) (TreeN.succ (Word.depth w)))
  have hw : InL (q n) (ArityEmbedding.wordOmega w) := Or.inl rfl
  have hb : TreeN.PathLE (r248Arity b) (q n) := by
    have he := p3ba_arity_mono b TreeN.zero n (TreeN.zero_le n)
    unfold p3baArity at he
    rw [TreeN.add_zero] at he
    exact he
  have hf : (omegaSectorScan (r248Arity b) (ArityEmbedding.wordOmega w)).1 = false := by
    cases hs : (omegaSectorScan (r248Arity b) (ArityEmbedding.wordOmega w)).1 with
    | false => rfl
    | true => exact False.elim (TreeN.not_lt_of_le hb ((omegaSectorScan_active_iff _ _).mp hs _ hw))
  refine ⟨e,v,?_,?_,?_,?_,?_⟩
  · unfold v
    exact TField.mul_ne_zero' (LocalStar.ne_zero_of_pos (r249C_norm_pos b x ρ))
      (TField.mul_ne_zero' (LocalStar.ne_zero_of_pos (TOField.mul_pos (TOField.natCast_pos (TreeN.zero_lt_succ b))
        (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ _))))) (omegaNoteDecay_ne_zero _ _))
  · apply p3az_deep_support_bound o t F X hF _ w c
    change TreeN.PathLE (omegaFiniteGradientCylinderDepth t F) (TreeN.succ (Word.depth (p3baRepeatWord c (omegaFiniteGradientCylinderDepth t F))))
    rw [p3ba_repeat_depth]
    exact TreeN.le_succ _
  · exact p3ba_limit_exit_zero o b x ρ (ArityEmbedding.wordOmega w) c.idx hf
  · exact p3ba_branch_omitted o b x ρ (b+n) (ArityEmbedding.wordOmega w) c.idx (q n) hw (TreeN.lt_irrefl _)
  · exact p3az_exit_edge_closed o b (b+TreeN.succ n) (TreeN.le_add b _) (x::ρ) w c hf

theorem p3ba_tail_descend (F : List (OmegaOrientedEdge TreeN.zero)) (A : H) (hF : r178FiniteSupported o F (R A))
    (n : TreeN) (r : TreeR QStar)
    (hr : ∀ i, TreeN.PathLE (TreeN.succ n) i → s i * E (U i) (R A) = r) : s n * E (U n) (R A) = r := by
  obtain ⟨e,v,hv,hX,hL,ho,hY⟩ := p3ba_exit_pivot o b x ρ n F (R A) hF
  have h0 : r164EdgeCoord o (Y n) e = 𝟘 := by
    rw [r164EdgeCoord_drop]
    exact omegaHaarCompletion_reminimize_omittedEdge_zero o _ _ _ ho
  have hU : r164EdgeCoord o (U n) e = s n * TreeR.ofQ v := by
    rw [p3ax_unit_edge_read]
    change s n * (r164EdgeCoord o (Y (TreeN.succ n)) e + -r164EdgeCoord o (Y n) e) = _
    rw [hY,h0,neg_zero,add_zero]
  have hp := p3ba_prefix_omitted o b x ρ n (R A) e ho
  have hh := congrArg (fun X => r164EdgeCoord o X e) (p3ba_tail_representation o b x ρ A (TreeN.succ n) r hr)
  rw [hX] at hh
  change (𝟘 : TreeR QStar) = r164EdgeCoord o (omegaHaarCompletion_add o
    (omegaHaarCompletion_add o (omegaHaarCompletion_scale o (E (U n) (R A)) (U n)) (P (p3gPrefix n) (R A)))
    (omegaHaarCompletion_scale o r (omegaHaarCompletion_difference o L (Y (TreeN.succ n))))) e at hh
  unfold r164EdgeCoord at hh hU hp hL hY
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_difference_left,hU,hp,hL,hY,add_zero,zero_add,mul_neg] at hh
  have hz : TreeR.ofQ v * (s n * E (U n) (R A) + -r) = 𝟘 := by
    rw [left_distrib,mul_neg,mul_comm (TreeR.ofQ v) r,mul_comm (TreeR.ofQ v) (s n * E (U n) (R A)),
      mul_comm (s n) (E (U n) (R A)),mul_assoc]
    exact hh.symm
  exact CRing.eq_of_add_neg_eq_zero (p3az_rational_scalar_cancel v hv _ hz)

theorem p3ba_tail_all (F : List (OmegaOrientedEdge TreeN.zero)) (A : H) (hF : r178FiniteSupported o F (R A))
    (n : TreeN) (r : TreeR QStar) (hr : ∀ i, TreeN.PathLE n i → s i * E (U i) (R A) = r) :
    ∀ i, s i * E (U i) (R A) = r := by
  induction n with
  | nil => intro i; exact hr i (TreeN.zero_le i)
  | cons u n ih =>
    cases u
    apply ih
    intro i hi
    rcases TreeN.eq_or_lt_of_le hi with he | hl
    · subst i
      exact p3ba_tail_descend o b x ρ F A hF n r hr
    · exact hr i (TreeN.succ_le_of_lt hl)

theorem p3ba_realized_finite_zero (F : List (OmegaOrientedEdge TreeN.zero)) (A : H) (hF : r178FiniteSupported o F (R A)) :
    R A = omegaHaarCompletion_zero o := by
  obtain ⟨n,r,hr⟩ := p3ba_tail_constant o b x ρ F A hF
  have ha := p3ba_tail_all o b x ρ F A hF n r hr
  have hX := p3ba_tail_representation o b x ρ A TreeN.zero r (fun i _ => ha i)
  rw [p3az_stage_zero] at hX
  change R A = omegaHaarCompletion_add o (omegaHaarCompletion_zero o)
    (omegaHaarCompletion_scale o r (omegaHaarCompletion_difference o L (omegaHaarCompletion_zero o))) at hX
  have hd : omegaHaarCompletion_difference o L (omegaHaarCompletion_zero o) = L := by
    apply omegaHaarCompletion_pair_ext o
    intro Z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  rw [hd,omegaHaarCompletion_add_comm,omegaHaarCompletion_add_zero] at hX
  let w := p3baRepeatWord x (omegaFiniteGradientCylinderDepth t F)
  let e : OmegaOrientedEdge TreeN.zero := (omegaSelectedWordNode TreeN.zero t w,x.idx)
  let v : QStar := N * -((natCast (TreeN.succ b) * inv (natCast (r248Arity b))) * omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth w)))
  have hE : r164EdgeCoord o (R A) e = 𝟘 := by
    apply p3az_deep_support_bound o t F (R A) hF _ w x
    unfold w
    rw [p3ba_repeat_depth]
    exact TreeN.le_refl _
  have hL : r164EdgeCoord o L e = TreeR.ofQ v := p3ba_limit_pure_edge o b x ρ w x
  have hv : v ≠ 𝟘 := by
    unfold v
    apply TField.mul_ne_zero' (LocalStar.ne_zero_of_pos (r249C_norm_pos b x ρ))
    intro hz
    have hh := congrArg (fun z : QStar => -z) hz
    rw [neg_neg,neg_zero] at hh
    exact TField.mul_ne_zero' (LocalStar.ne_zero_of_pos (TOField.mul_pos (TOField.natCast_pos (TreeN.zero_lt_succ b))
      (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ _))))) (omegaNoteDecay_ne_zero _ _) hh
  rw [hX] at hE
  unfold r164EdgeCoord at hE hL
  rw [omegaHaarCompletion_pair_scale_left,hL,mul_comm] at hE
  have hr0 := p3az_rational_scalar_cancel v hv r hE
  rw [hX,hr0,omegaHaarCompletion_scale_zero]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ba_limit_scaled_coeff
#print axioms LocalStar.Rootless.p3ba_tail_constant
#print axioms LocalStar.Rootless.p3ba_tail_representation
#print axioms LocalStar.Rootless.p3ba_prefix_omitted
#print axioms LocalStar.Rootless.p3baRepeatWord
#print axioms LocalStar.Rootless.p3ba_repeat_depth
#print axioms LocalStar.Rootless.p3ba_exit_pivot
#print axioms LocalStar.Rootless.p3ba_tail_descend
#print axioms LocalStar.Rootless.p3ba_tail_all
#print axioms LocalStar.Rootless.p3ba_realized_finite_zero
