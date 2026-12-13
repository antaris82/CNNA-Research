import Phase3_0104.BinaryAtoms
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry

open CSR CRing TreeR TField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "c₀" => p3daBinaryChild
local notation "b₀" => TreeN.zero

theorem p3ex_probe_from_parent (o : N) (b d : TreeN) (h : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (w : R248Word b) :
    P o (r249Deep o b d (c::w)) (r249Eval o b w c) = r249Profile o b d h (c::w) := by
    have hh := r249_Q_ancestor o b d h [] c w (r249Amplitude b c) (r249_amp_balanced b c)
    rw [r249_coeff_nil,r249_amp_selected,TreeR.ofQ_one,omegaHaarCompletion_scale_one] at hh
    exact hh

theorem p3ex_partner_nesting (o : N) (b d f : TreeN) (hd : TreeN.PathLE b d)
    (hf : TreeN.PathLE b f) (hdf : TreeN.PathLE d f) (c : Child (r248Arity b)) (w : R248Word b) :
    P o (r249Deep o b d (c::w)) (r249Profile o b f hf (c::w)) = r249Profile o b d hd (c::w) := by
    have hle : OmegaHaarAnchorLE (r249Deep o b d (c::w)) (r249Deep o b f (c::w)) :=
        ⟨hdf,OmegaSelectedWordReach.origin⟩
    rw [← p3ex_probe_from_parent o b f hf c w,
        omegaHaarCompletion_reminimize_nested_down o _ _ hle,p3ex_probe_from_parent o b d hd c w]

theorem p3ex_partner_gram (o : N) (b d f : TreeN) (hd : TreeN.PathLE b d)
    (hf : TreeN.PathLE b f) (hdf : TreeN.PathLE d f) (c : Child (r248Arity b)) (w : R248Word b) :
    ip o (r249Profile o b d hd (c::w)) (r249Profile o b f hf (c::w)) =
        TreeR.ofQ (r248CEnergy b d) := by
    calc
      _ = ip o (P o (r249Deep o b d (c::w)) (r249Profile o b d hd (c::w)))
            (r249Profile o b f hf (c::w)) := by rw [r249_profile_fixed]
      _ = ip o (r249Profile o b d hd (c::w))
            (P o (r249Deep o b d (c::w)) (r249Profile o b f hf (c::w))) :=
          omegaHaarCompletion_reminimize_selfAdjoint o _ _ _
      _ = _ := by rw [p3ex_partner_nesting o b d f hd hf hdf,r249_profile_self]

theorem p3ex_partner_base (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (w : R248Word b) :
    P o (r249Base o b) (r249Profile o b d hd (c::w)) =
        S o (TreeR.ofQ (r248CEnergy b d)) (r249Eta o b (c::w)) :=
    r249_profile_projection o b d hd [] c w

theorem p3ex_other_profile_zero (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (π : R248Word b) (a : OmegaHaarAnchorIndex)
    (h : R251EdgeDisjoint a (r249Deep o b d π)) :
    P o a (r249Profile o b d hd π) = Z o := by
    have hh := omegaHaarCompletion_reminimize_disjoint_zero o a (r249Deep o b d π)
        (r249Profile o b d hd π) h
    rw [r249_profile_fixed] at hh
    exact hh

theorem p3ex_fork_disjoint (o : N) (b d f : TreeN)
    (c j k : Child (r248Arity b)) (w : R248Word b) (hj : j ≠ k) :
    R251EdgeDisjoint (r249Deep o b d (c::j::w)) (r249Deep o b f (c::k::w)) := by
    intro edge
    let a := omegaSelectedWordNode TreeN.zero o (j::w)
    letI := omegaConeDecidable a edge.1
    by_cases h : OmegaInCone TreeN.zero a edge.1
    · right
      intro n hn
      have hh : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o (k::w))
          (r249Deep o b f (c::k::w)).root :=
        (omegaSelectedCone_iff_suffix TreeN.zero o (k::w) (c::k::w)).mpr ⟨[c],rfl⟩
      exact r249C_sibling_disjoint o b j k w hj edge.1 h
        (omegaConfluentCone_trans _ _ _ hh (r227_cut_parent_in_cone _ _ _ edge hn))
    · left
      intro n hn
      have hh : OmegaInCone TreeN.zero a (r249Deep o b d (c::j::w)).root :=
        (omegaSelectedCone_iff_suffix TreeN.zero o (j::w) (c::j::w)).mpr ⟨[c],rfl⟩
      exact h (omegaConfluentCone_trans _ _ _ hh (r227_cut_parent_in_cone _ _ _ edge hn))

theorem p3ex_other_binary_branch_zero (o : N) (d : TreeN)
    (j k : Child (r248Arity b₀)) (hj : j ≠ k) :
    P o (r249Deep o b₀ d [c₀,j]) (p3daBinaryMode o [k]) = Z o := by
    have hh : R251EdgeDisjoint (r249Deep o b₀ d [c₀,j]) (r249Deep o b₀ b₀ [k]) := by
      intro edge
      let a := omegaSelectedWordNode TreeN.zero o [j]
      letI := omegaConeDecidable a edge.1
      by_cases h : OmegaInCone TreeN.zero a edge.1
      · right
        intro n hn
        exact r249C_sibling_disjoint o b₀ j k [] hj edge.1 h
          (r227_cut_parent_in_cone _ _ _ edge hn)
      · left
        intro n hn
        have hanc : OmegaInCone TreeN.zero a (r249Deep o b₀ d [c₀,j]).root :=
          (omegaSelectedCone_iff_suffix TreeN.zero o [j] [c₀,j]).mpr ⟨[c₀],rfl⟩
        exact h (omegaConfluentCone_trans _ _ _ hanc (r227_cut_parent_in_cone _ _ _ edge hn))
    have hfix := r249C_block_below o b₀ b₀ (TreeN.le_refl _) [k] []
        (r249Amplitude b₀ c₀) (r249_amp_balanced b₀ c₀)
    have h := omegaHaarCompletion_reminimize_disjoint_zero o _ _ (p3daBinaryMode o [k]) hh
    have hn : OmegaHaarAngleMode o (r249Base o b₀) (r249Deep o b₀ b₀ [k]) 𝟙 (p3daBinaryMode o [k]) :=
        ⟨p3da_binary_mode_fixed o [k],hfix.1⟩
    have hhf := r247_mode_one_Q_fixed o _ _ _ hn
    change P o (r249Deep o b₀ b₀ [k]) (p3daBinaryMode o [k]) = p3daBinaryMode o [k] at hhf
    rw [hhf] at h
    exact h

theorem p3ex_binary_root_read (o : N) (d : TreeN) (j : Child (r248Arity b₀)) :
    P o (r249Deep o b₀ d [c₀,j]) (p3daBinaryMode o []) =
      S o (TreeR.ofQ (r249Coeff b₀ (r249Amplitude b₀ c₀) j [c₀]))
          (r249Profile o b₀ d (TreeN.zero_le _) [c₀,j]) :=
    r249_Q_ancestor o b₀ d (TreeN.zero_le _) [c₀] j [] _ (r249_amp_balanced b₀ c₀)

theorem p3ex_binary_child_read (o : N) (d : TreeN) (j : Child (r248Arity b₀)) :
    P o (r249Deep o b₀ d [c₀,j]) (p3daBinaryMode o [j]) =
      r249Profile o b₀ d (TreeN.zero_le _) [c₀,j] :=
    p3ex_probe_from_parent o b₀ d (TreeN.zero_le _) c₀ [j]

theorem p3ex_quaternary_profile_energy :
    r248CEnergy b₀ TreeN.two = (inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ
        (TreeN.succ (TreeN.succ TreeN.one)))))) : QStar) := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl

local notation "c₁" => cnnaBinaryOne
local notation "e" => p3daBinaryMode
local notation "q4" => TreeN.two
local notation "qL" => fun o => r249Deep o b₀ q4 [c₀,c₀]
local notation "qR" => fun o => r249Deep o b₀ q4 [c₀,c₁]
local notation "sL" => fun o => r249Deep o b₀ b₀ [c₀]
local notation "sR" => fun o => r249Deep o b₀ b₀ [c₁]
local notation "L" => fun o => r249Profile o b₀ q4 (TreeN.zero_le _) [c₀,c₀]
local notation "U" => fun o => r249Profile o b₀ q4 (TreeN.zero_le _) [c₀,c₁]
local notation "halfQ" => (inv (𝟙+𝟙) : QStar)
local notation "kQ" => r248CEnergy b₀ q4

private theorem p3ex_binary_root_coeff_left :
    r249Coeff b₀ (r249Amplitude b₀ c₀) c₀ [c₀] = halfQ := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl

private theorem p3ex_binary_root_coeff_right :
    r249Coeff b₀ (r249Amplitude b₀ c₀) c₁ [c₀] = -halfQ := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl

private theorem p3ex_binary_distinct : c₀ ≠ c₁ := by
    intro h
    cases congrArg Child.idx h

theorem p3ex_quat_left_rows (o : N) :
    P o (qL o) (e o []) = S o (TreeR.ofQ halfQ) (L o) ∧
    P o (qL o) (e o [c₀]) = L o ∧ P o (qL o) (e o [c₁]) = Z o ∧
    P o (qL o) (L o) = L o ∧ P o (qL o) (U o) = Z o := by
    refine ⟨?_,p3ex_binary_child_read o q4 c₀,
        p3ex_other_binary_branch_zero o q4 c₀ c₁ p3ex_binary_distinct,
        r249_profile_fixed o _ _ _ _,?_⟩
    · rw [p3ex_binary_root_read,p3ex_binary_root_coeff_left]
    · exact p3ex_other_profile_zero o _ _ _ _ _
        (p3ex_fork_disjoint o _ _ _ c₀ c₀ c₁ [] p3ex_binary_distinct)

theorem p3ex_quat_right_rows (o : N) :
    P o (qR o) (e o []) = S o (TreeR.ofQ (-halfQ)) (U o) ∧
    P o (qR o) (e o [c₀]) = Z o ∧ P o (qR o) (e o [c₁]) = U o ∧
    P o (qR o) (L o) = Z o ∧ P o (qR o) (U o) = U o := by
    refine ⟨?_,p3ex_other_binary_branch_zero o q4 c₁ c₀ (Ne.symm p3ex_binary_distinct),
        p3ex_binary_child_read o q4 c₁,?_,r249_profile_fixed o _ _ _ _⟩
    · rw [p3ex_binary_root_read,p3ex_binary_root_coeff_right]
    · exact p3ex_other_profile_zero o _ _ _ _ _
        (p3ex_fork_disjoint o _ _ _ c₀ c₁ c₀ [] (Ne.symm p3ex_binary_distinct))

theorem p3ex_binary_eta (o : N) (j : Child (r248Arity b₀)) :
    r249Eta o b₀ [c₀,j] =
        A o (S o (TreeR.ofQ (inv (r249P b₀)) * TreeR.ofQ (r249Amplitude b₀ j b₀)) (e o []))
            (e o [j]) := by
    rw [r249_eta_cons,r249_eta_cons]
    change A o (S o (TreeR.ofQ (inv (r249P b₀))) (A o (S o (TreeR.ofQ (inv (r249P b₀))) (Z o))
        (r249Eval o b₀ [] j))) (e o [j]) = _
    rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    change A o (S o (TreeR.ofQ (inv (r249P b₀))) (r249Block o b₀ [] (r249Amplitude b₀ j))) _ = _
    rw [p3da_binary_block_line o [] _ (r249_amp_balanced b₀ j),omegaHaarCompletion_scale_mul]

theorem p3ex_base_rows (o : N) :
    P o (r249Base o b₀) (L o) =
       A o (S o (TreeR.ofQ (kQ*halfQ)) (e o [])) (S o (TreeR.ofQ kQ) (e o [c₀])) ∧
    P o (r249Base o b₀) (U o) =
       A o (S o (TreeR.ofQ (kQ*(-halfQ))) (e o [])) (S o (TreeR.ofQ kQ) (e o [c₁])) := by
    have hl : inv (r249P b₀)*r249Amplitude b₀ c₀ b₀ = halfQ := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    have hr : inv (r249P b₀)*r249Amplitude b₀ c₁ b₀ = -halfQ := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    constructor
    · rw [p3ex_partner_base,p3ex_binary_eta,← TreeR.ofQ_mul,hl,
          omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,← TreeR.ofQ_mul]
    · rw [p3ex_partner_base,p3ex_binary_eta,← TreeR.ofQ_mul,hr,
          omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,← TreeR.ofQ_mul]

theorem p3ex_binary_subcut_root_zero (o : N) (j : Child (r248Arity b₀)) :
    P o (r249Deep o b₀ b₀ [j]) (e o []) = Z o := by
    have h := r249C_ancestor_action_diag o b₀ [] j [] _ (r249_amp_balanced b₀ c₀)
    have hm : OmegaHaarAngleMode o (r249Base o b₀) (r249Deep o b₀ b₀ [j]) 𝟘 (e o []) :=
        ⟨p3da_binary_mode_fixed o [],h.trans (omegaHaarCompletion_scale_zero o _).symm⟩
    exact r247_mode_zero_Q_zero o _ _ _ hm

theorem p3ex_binary_subcut_child_fixed (o : N) (j : Child (r248Arity b₀)) :
    P o (r249Deep o b₀ b₀ [j]) (e o [j]) = e o [j] := by
    have h := r249C_block_below o b₀ b₀ (TreeN.le_refl _) [j] []
        (r249Amplitude b₀ c₀) (r249_amp_balanced b₀ c₀)
    exact r247_mode_one_Q_fixed o _ _ _ ⟨p3da_binary_mode_fixed o [j],h.1⟩

theorem p3ex_binary_subcut_other_child (o : N) (j k : Child (r248Arity b₀)) (hj : j ≠ k) :
    P o (r249Deep o b₀ b₀ [j]) (e o [k]) = Z o := by
    have hd : R251EdgeDisjoint (r249Deep o b₀ b₀ [j]) (r249Deep o b₀ b₀ [k]) := by
        intro edge
        let a := omegaSelectedWordNode TreeN.zero o [j]
        letI := omegaConeDecidable a edge.1
        by_cases h : OmegaInCone TreeN.zero a edge.1
        · exact Or.inr (fun n hn => r249C_sibling_disjoint o b₀ j k [] hj edge.1 h
            (r227_cut_parent_in_cone _ _ _ edge hn))
        · exact Or.inl (fun n hn => h (r227_cut_parent_in_cone _ _ _ edge hn))
    have h := omegaHaarCompletion_reminimize_disjoint_zero o _ _ (e o [k]) hd
    rw [p3ex_binary_subcut_child_fixed] at h
    exact h

theorem p3ex_subcut_profiles (o : N) :
    P o (sL o) (L o) = S o (TreeR.ofQ kQ) (e o [c₀]) ∧ P o (sL o) (U o) = Z o ∧
    P o (sR o) (L o) = Z o ∧ P o (sR o) (U o) = S o (TreeR.ofQ kQ) (e o [c₁]) := by
    have hL : OmegaHaarAnchorLE (sL o) (r249Base o b₀) :=
        ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[c₀],rfl⟩⟩
    have hR : OmegaHaarAnchorLE (sR o) (r249Base o b₀) :=
        ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[c₁],rfl⟩⟩
    obtain ⟨hl,hr⟩ := p3ex_base_rows o
    constructor
    · rw [← omegaHaarCompletion_reminimize_nested_down o _ _ hL,hl,
          omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_reminimize_scale,p3ex_binary_subcut_root_zero,
          p3ex_binary_subcut_child_fixed,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    constructor
    · rw [← omegaHaarCompletion_reminimize_nested_down o _ _ hL,hr,
          omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_reminimize_scale,p3ex_binary_subcut_root_zero,
          p3ex_binary_subcut_other_child o c₀ c₁ p3ex_binary_distinct,
          omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    constructor
    · rw [← omegaHaarCompletion_reminimize_nested_down o _ _ hR,hl,
          omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_reminimize_scale,p3ex_binary_subcut_root_zero,
          p3ex_binary_subcut_other_child o c₁ c₀ (Ne.symm p3ex_binary_distinct),
          omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    · rw [← omegaHaarCompletion_reminimize_nested_down o _ _ hR,hr,
          omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_reminimize_scale,p3ex_binary_subcut_root_zero,
          p3ex_binary_subcut_child_fixed,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ex_probe_from_parent
#print axioms LocalStar.Rootless.p3ex_partner_nesting
#print axioms LocalStar.Rootless.p3ex_partner_gram
#print axioms LocalStar.Rootless.p3ex_partner_base
#print axioms LocalStar.Rootless.p3ex_other_profile_zero
#print axioms LocalStar.Rootless.p3ex_fork_disjoint
#print axioms LocalStar.Rootless.p3ex_other_binary_branch_zero

#print axioms LocalStar.Rootless.p3ex_binary_root_read
#print axioms LocalStar.Rootless.p3ex_binary_child_read
#print axioms LocalStar.Rootless.p3ex_quaternary_profile_energy

#print axioms LocalStar.Rootless.p3ex_quat_left_rows
#print axioms LocalStar.Rootless.p3ex_quat_right_rows
#print axioms LocalStar.Rootless.p3ex_binary_eta
#print axioms LocalStar.Rootless.p3ex_base_rows
#print axioms LocalStar.Rootless.p3ex_binary_subcut_root_zero
#print axioms LocalStar.Rootless.p3ex_binary_subcut_child_fixed
#print axioms LocalStar.Rootless.p3ex_binary_subcut_other_child
#print axioms LocalStar.Rootless.p3ex_subcut_profiles
