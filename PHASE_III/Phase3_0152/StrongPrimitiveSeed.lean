import Phase3_0104.BinaryAtoms
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252C_ReflectionInjectivity
import RESEARCH_R244_BINARY_Q.R244C_FamilyNull

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "ip" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "b₀" => TreeN.zero
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "e" => fun o => p3daBinaryMode o []

theorem p3ss_root_child_le (o : N) (c : Child (r248Arity b₀)) :
    OmegaHaarAnchorLE (r249Deep o b₀ b₀ [c]) (r249Base o b₀) :=
    ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[c],rfl⟩⟩

theorem p3ss_root_children_disjoint (o : N) :
    R251EdgeDisjoint (r249Deep o b₀ b₀ [c₀]) (r249Deep o b₀ b₀ [c₁]) := by
    have hn : (c₀).idx ≠ (c₁).idx := by decide +kernel
    apply r251_disjoint_of_no_reach
    · intro h
      obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
      exact hn (r252C_sibling o (c₀).idx (c₁).idx (ArityEmbedding.wordOmega w) [] hw)
    · intro h
      obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
      exact hn (r252C_sibling o (c₁).idx (c₀).idx (ArityEmbedding.wordOmega w) [] hw).symm

def p3ssMirror (o : N) (x : H o) : H o :=
    R o (r249Base o b₀) (R o (r249Deep o b₀ b₀ [c₀]) (R o (r249Deep o b₀ b₀ [c₁]) x))

private theorem p3ss_mirror_scalar_cert :
    polyCheck ((PE.one + PE.one) *
          ((PE.one + PE.one) * (-(PE.var TreeN.one)) +
             (-((PE.one + PE.one) * (PE.var TreeN.two) + (-(PE.var TreeN.zero))))) +
        (-((PE.one + PE.one) * (-(PE.var TreeN.one)) +
             (-((PE.one + PE.one) * (PE.var TreeN.two) + (-(PE.var (TreeN.succ TreeN.two)))))))) 
      ((PE.one + PE.one) * (((PE.var TreeN.zero) + (-(PE.var TreeN.one))) + (-(PE.var TreeN.two))) +
        (-(PE.var (TreeN.succ TreeN.two)))) = true := by
    decide +kernel

theorem p3ss_root_mirror (o : N) (x : H o) :
    p3ssMirror o x = D o (S o (omegaRealTwo * ip o x (e o)) (e o)) x := by
    let a := r249Base o b₀
    let q := r249Deep o b₀ b₀ [c₀]
    let t := r249Deep o b₀ b₀ [c₁]
    change R o a (R o q (R o t x)) = _
    have h₀ : P o q (R o t x) = D o (Z o) (P o q x) := by
        unfold omegaHaarCompletion_reflection
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_disjoint_zero o q t x (p3ss_root_children_disjoint o),
            omegaHaarCompletion_scale_zeroVector]
    have h₁ (y : H o) : P o a (R o q y) = D o (S o omegaRealTwo (P o q y)) (P o a y) := by
        unfold omegaHaarCompletion_reflection
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_nested_up o q a (p3ss_root_child_le o c₀)]
    have h₂ : P o a (R o t x) = D o (S o omegaRealTwo (P o t x)) (P o a x) := by
        unfold omegaHaarCompletion_reflection
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_nested_up o t a (p3ss_root_child_le o c₁)]
    apply omegaHaarCompletion_pair_ext o
    intro z
    have hr := cnna_binary_shell_rank_one o [] x
    change D o (D o (P o a x) (P o q x)) (P o t x) = S o (ip o x (e o)) (e o) at hr
    rw [omegaHaarCompletion_pair_difference_right,← omegaHaarCompletion_scale_mul,← hr,
        omegaHaarCompletion_pair_scale_right]
    simp only [omegaHaarCompletion_pair_reflection_right,h₁,h₂,h₀,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_zero_right,zero_add]
    change (𝟙 + 𝟙) * _ + _ = (𝟙 + 𝟙) * _ + _
    exact polyCheck_sound (ρ := lookup [ip o z (P o a x),ip o z (P o q x),ip o z (P o t x),ip o z x])
        p3ss_mirror_scalar_cert

def p3ssBinaryCoeff (c : Child (r248Arity b₀)) (s : R248Word b₀) : QStar :=
    r249Coeff b₀ (r249Amplitude b₀ c₀) c s

theorem p3ss_crossed_root_weight (o : N) (d : TreeN) (c : Child (r248Arity b₀)) (s : R248Word b₀) :
    ip o (e o) (P o (r249Deep o b₀ d (appL s [c])) (e o)) =
      TreeR.ofQ (r248CEnergy b₀ d * (p3ssBinaryCoeff c s * p3ssBinaryCoeff c s)) := by
    have h := r249C_block_ancestor o b₀ d (TreeN.zero_le d) s c [] (r249Amplitude b₀ c₀)
        (r249_amp_balanced b₀ c₀)
    rw [appL_nil] at h
    change omegaHaarAngle o (r249Base o b₀) (r249Deep o b₀ d (appL s [c])) (e o) = _ ∧
        ip o (e o) (r249Eta o b₀ (appL s [c])) = _ at h
    have he := h.1
    unfold omegaHaarAngle at he
    rw [p3da_binary_mode_fixed] at he
    have hb := congrArg (ip o (e o)) he
    change ip o (e o) (P o (r249Base o b₀) (P o (r249Deep o b₀ d (appL s [c])) (e o))) = _ at hb
    rw [← omegaHaarCompletion_reminimize_selfAdjoint o (r249Base o b₀),p3da_binary_mode_fixed,
        omegaHaarCompletion_pair_scale_right,h.2,← TreeR.ofQ_mul,← TreeR.ofQ_mul] at hb
    rw [hb]
    apply congrArg TreeR.ofQ
    unfold p3ssBinaryCoeff
    rw [mul_comm (r249Coeff b₀ (r249Amplitude b₀ c₀) c s) (r248CEnergy b₀ d),mul_assoc]

theorem p3ss_crossed_reflection_overlap (o : N) (d : TreeN)
    (c : Child (r248Arity b₀)) (s : R248Word b₀) :
    ip o (e o) (R o (r249Deep o b₀ d (appL s [c])) (e o)) =
      (𝟙 + 𝟙) * TreeR.ofQ (r248CEnergy b₀ d * (p3ssBinaryCoeff c s * p3ssBinaryCoeff c s)) + -𝟙 := by
    rw [omegaHaarCompletion_pair_reflection_right,p3ss_crossed_root_weight,p3da_binary_mode_unit]
    rfl

theorem p3ss_half_inverse : inv (omegaNoteArity (TreeN.succ b₀)) = r242HalfQ := by
    rfl

theorem p3ss_binary_decay (n : TreeN) :
    (𝟘 : QStar) < omegaNoteDecay (TreeN.succ b₀) n ∧ omegaNoteDecay (TreeN.succ b₀) n ≤ 𝟙 := by
    induction n with
    | nil =>
        change (𝟘 : QStar) < 𝟙 ∧ 𝟙 ≤ 𝟙
        exact ⟨TOField.zero_lt_one, TOField.le_refl _⟩
    | cons h n ih =>
        cases h
        change (𝟘 : QStar) < inv (omegaNoteArity (TreeN.succ b₀)) * omegaNoteDecay (TreeN.succ b₀) n ∧
            inv (omegaNoteArity (TreeN.succ b₀)) * omegaNoteDecay (TreeN.succ b₀) n ≤ 𝟙
        rw [p3ss_half_inverse]
        refine ⟨TOField.mul_pos (eps_pos _) ih.1,?_⟩
        have h := TOField.mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) TreeN.one) ih.2
        rw [mul_one] at h
        exact TOField.le_trans h (eps_le_one _)

theorem p3ss_binary_coeff_sq (c : Child (r248Arity b₀)) (s : R248Word b₀) :
    p3ssBinaryCoeff c s * p3ssBinaryCoeff c s =
      omegaNoteDecay (TreeN.succ b₀) (Word.depth s) * omegaNoteDecay (TreeN.succ b₀) (Word.depth s) := by
    unfold p3ssBinaryCoeff r249Coeff
    by_cases h : c = c₀
    · subst c
      rw [r249_amp_selected,one_mul]
    · have h₁ : inv (r249M b₀) = (𝟙 : QStar) := by
        change inv (natCast (K := QStar) TreeN.one) = 𝟙
        rw [TOField.natCast_one,TOField.inv_one]
      rw [r249_amp_other b₀ c₀ c h,h₁,neg_mul,one_mul,neg_mul_neg]

theorem p3ss_quarter_double : r242QuarterQ + r242QuarterQ = r242HalfQ := by
    rw [← r242_half_sq,← right_distrib,r242_half_twice,one_mul]

theorem p3ss_binary_strict_quarter (d : TreeN) (hd : TreeN.PathLT b₀ d) :
    (𝟘 : QStar) < r248CEnergy b₀ d ∧ r248CEnergy b₀ d < r242QuarterQ := by
    refine ⟨r249C_energy_pos b₀ d hd,?_⟩
    cases d with
    | nil => cases hd
    | cons j d =>
        cases j
        change r248CEnergy b₀ (TreeN.succ d) < _
        rw [r248C_energy_binary]
        apply TOField.lt_of_le_of_ne (r244_lambda_le_quarter d)
        intro he
        have h₁ := r244_boundary_balance d
        rw [he,p3ss_quarter_double] at h₁
        have h₂ : r242HalfQ < r242HalfQ + r228QConstant d := TOField.lt_add_of_pos_right (r244_const_pos d)
        rw [add_comm r242HalfQ, h₁] at h₂
        exact TOField.lt_irrefl _ h₂

theorem p3ss_crossed_root_bounds (d : TreeN) (hd : TreeN.PathLT b₀ d)
    (c : Child (r248Arity b₀)) (s : R248Word b₀) :
    let a := r248CEnergy b₀ d * (p3ssBinaryCoeff c s * p3ssBinaryCoeff c s)
    (𝟘 : QStar) < a ∧ a < r242QuarterQ := by
    dsimp only
    rw [p3ss_binary_coeff_sq]
    obtain ⟨h₁,h₂⟩ := p3ss_binary_decay (Word.depth s)
    obtain ⟨h₃,h₄⟩ := p3ss_binary_strict_quarter d hd
    refine ⟨TOField.mul_pos h₃ (TOField.mul_pos h₁ h₁),?_⟩
    have hs := TOField.mul_le_mul (TOField.le_of_lt h₁) h₂ (TOField.le_of_lt h₁) h₂
    rw [one_mul] at hs
    have ht := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt h₃) hs
    rw [mul_one] at ht
    exact TOField.lt_of_le_of_lt ht h₄

theorem p3ss_zero_of_pathLE (n : TreeN) (h : TreeN.PathLE n b₀) : n = b₀ := by
    cases h
    rfl

theorem p3ss_seed_cut_cases (o : N) (a : OmegaHaarAnchorIndex) :
    P o a (e o) = e o ∨ P o a (e o) = Z o ∨
      ∃ (d : TreeN) (c : Child (r248Arity b₀)) (s : R248Word b₀),
        TreeN.PathLT b₀ d ∧ a = r249Deep o b₀ d (appL s [c]) := by
    rcases r251_sector_cases (r249Base o b₀) a with h | h | h | h | h
    · left
      have he := omegaHaarCompletion_reminimize_nested_up o (r249Base o b₀) a h (e o)
      rw [p3da_binary_mode_fixed] at he
      exact he
    · obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h.2
      have ha : a = r249Deep o b₀ b₀ w := by
        cases a with
        | mk v n =>
          have hn : n = b₀ := p3ss_zero_of_pathLE n h.1
          subst n
          exact congrArg (fun x => OmegaHaarAnchorIndex.mk x b₀) hw.symm
      rw [ha]
      rcases r228_word_empty_or_suffix w with h₀ | ⟨s,c,hs⟩
      · rw [h₀]
        exact Or.inl (p3da_binary_mode_fixed o [])
      · right
        left
        rw [hs, ← appL_nil (appL s [c])]
        exact p3da_binary_project_above o s c []
    · right
      left
      have hh := omegaHaarCompletion_reminimize_disjoint_zero o a (r249Base o b₀) (e o)
          (fun w => (h w).elim Or.inr Or.inl)
      rw [p3da_binary_mode_fixed] at hh
      exact hh
    · obtain ⟨u,b,d,c,ρ,hlt,heq,rfl⟩ := h
      cases heq
      rcases r228_word_empty_or_suffix (c::ρ : R248Word b₀) with h₀ | ⟨s,j,hs⟩
      · cases h₀
      · exact Or.inr (Or.inr ⟨d,j,s,hlt,congrArg (r249Deep o b₀ d) hs⟩)
    · obtain ⟨u,b,d,c,ρ,hlt,_,he⟩ := h
      have hz := congrArg OmegaHaarAnchorIndex.b he
      change b₀ = d at hz
      subst d
      exact (TreeN.not_lt_zero b hlt).elim

theorem p3ss_half_minus_one : r242HalfQ + -(𝟙 : QStar) = -r242HalfQ := by
    conv => lhs; arg 2; arg 1; rw [← r242_half_twice]
    rw [neg_add,← add_assoc,add_neg_cancel,zero_add]

theorem p3ss_seed_overlap_cases (o : N) (a : OmegaHaarAnchorIndex) :
    ip o (e o) (R o a (e o)) = 𝟙 ∨ ip o (e o) (R o a (e o)) = -𝟙 ∨
      ∃ r : QStar, ip o (e o) (R o a (e o)) = TreeR.ofQ r ∧
        -(𝟙 : QStar) < r ∧ r < -r242HalfQ := by
    rcases p3ss_seed_cut_cases o a with h | h | ⟨d,c,s,hd,rfl⟩
    · left
      rw [omegaHaarCompletion_pair_reflection_right,h,p3da_binary_mode_unit,mul_one]
      change (𝟙 + 𝟙) + -𝟙 = (𝟙 : TreeR QStar)
      rw [add_assoc,add_neg_cancel,add_zero]
    · right
      left
      rw [omegaHaarCompletion_pair_reflection_right,h,omegaHaarCompletion_pair_zero_right,
          p3da_binary_mode_unit,mul_zero,zero_add]
    · right
      right
      let w := r248CEnergy b₀ d * (p3ssBinaryCoeff c s * p3ssBinaryCoeff c s)
      refine ⟨w + w + -𝟙,?_,?_,?_⟩
      · rw [p3ss_crossed_reflection_overlap]
        change (𝟙 + 𝟙) * TreeR.ofQ w + -𝟙 = TreeR.ofQ (w + w + -𝟙)
        rw [right_distrib,one_mul,TreeR.ofQ_add,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one]
      · have hb : (𝟘 : QStar) < w := (p3ss_crossed_root_bounds d hd c s).1
        have h := TOField.add_lt_add_right (-𝟙 : QStar)
            (TOField.add_lt_add_of_le_of_lt (TOField.le_of_lt hb) hb)
        rw [add_zero,zero_add] at h
        exact h
      · have hb : w < r242QuarterQ := (p3ss_crossed_root_bounds d hd c s).2
        have h := TOField.add_lt_add_right (-𝟙 : QStar)
            (TOField.add_lt_add_of_le_of_lt (TOField.le_of_lt hb) hb)
        rw [p3ss_quarter_double,p3ss_half_minus_one] at h
        exact h

theorem p3ss_ternary_root_weight (o : N) :
    ip o (e o) (P o (r249Deep o b₀ (TreeN.succ b₀) [c₀]) (e o)) =
      TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one))) := by
    change ip o (e o) (P o (r249Deep o b₀ (TreeN.succ b₀) (appL [] [c₀])) (e o)) = _
    rw [p3ss_crossed_root_weight,r248C_energy_binary,r244C_lambda_q3,p3ss_binary_coeff_sq]
    change TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one)) * (𝟙 * 𝟙)) = _
    rw [one_mul,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ss_root_child_le
#print axioms LocalStar.Rootless.p3ss_root_children_disjoint
#print axioms LocalStar.Rootless.p3ss_root_mirror
#print axioms LocalStar.Rootless.p3ss_crossed_root_weight
#print axioms LocalStar.Rootless.p3ss_crossed_reflection_overlap
#print axioms LocalStar.Rootless.p3ss_half_inverse
#print axioms LocalStar.Rootless.p3ss_binary_decay
#print axioms LocalStar.Rootless.p3ss_binary_coeff_sq
#print axioms LocalStar.Rootless.p3ss_quarter_double
#print axioms LocalStar.Rootless.p3ss_binary_strict_quarter
#print axioms LocalStar.Rootless.p3ss_crossed_root_bounds
#print axioms LocalStar.Rootless.p3ss_zero_of_pathLE
#print axioms LocalStar.Rootless.p3ss_seed_cut_cases
#print axioms LocalStar.Rootless.p3ss_half_minus_one
#print axioms LocalStar.Rootless.p3ss_seed_overlap_cases
#print axioms LocalStar.Rootless.p3ss_ternary_root_weight
