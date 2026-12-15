import Phase3_0141.HoldingInvariance
import Phase3_0132.ForwardBoundary
-- CL-50 (claim 4129f7b82d7d404689edf81e38f8d82c): accepted candidate HoldingShell.lean, body verbatim; integrated as native module Phase3_0212.HoldingShell.

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "O" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "N" => omegaHaarCompletion_neg
local notation "J" => omegaHaarCompletion_rebase
local notation "R" => omegaHaarCompletion_reflection
local notation "sp" => (fun z : TreeZ => (OmegaNode.spine z : O))
local notation "cu" => (fun z : TreeZ => OmegaHaarAnchorIndex.mk (sp z) TreeN.zero)
local notation "de" => (fun z : TreeZ => OmegaHaarAnchorIndex.mk (sp ((z+TreeZ.oneZ)+TreeZ.oneZ))
  (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
local notation "T" => (fun g => p3selTransport (-TreeZ.oneZ) g)
local notation "W" => (fun g z => p3dbFive g (cu z) (de z))
local notation "M" => p3daBinaryMode
local notation "hroot" => (fun g z => J (sp z) g (M (sp z) []))
local notation "C" => Child (r248Arity TreeN.zero)
local notation "p1" => p3daBinaryChild
local notation "q" => (TreeR.ofQ p3bhSinQ)

def p58Shell (g : O) (z : TreeZ) (x : H g) : H g :=
  D g (P g (cu z) x) (P g (cu (z+TreeZ.oneZ)) x)

def p58Step (g : O) (z : TreeZ) (x : H g) : H g := T g (W g z x)

private theorem next_not_le (z : TreeZ) : ¬ TreeZ.LE (z + TreeZ.oneZ) z := by
  intro h
  have hh : TreeZ.LE (𝟘 : TreeZ) 𝟙 := by
    rw [← TreeZ.ofN_zero, ← TreeZ.ofN_one]
    exact TreeZ.ofN_le_ofN (TreeN.zero_le TreeN.one)
  have hz := TreeZ.add_le_add_left z hh
  rw [add_zero] at hz
  have he := TreeZ.le_antisymm h hz
  have he' : z + (𝟙 : TreeZ) = z + 𝟘 := by rw [add_zero]; exact he
  exact TreeZ.zero_ne_one (CRing.add_left_cancel he').symm

private theorem next2_not_le (z : TreeZ) : ¬ TreeZ.LE ((z+TreeZ.oneZ)+TreeZ.oneZ) z := by
  intro h
  have hh : TreeZ.LE (𝟘 : TreeZ) 𝟙 := by
    rw [← TreeZ.ofN_zero, ← TreeZ.ofN_one]
    exact TreeZ.ofN_le_ofN (TreeN.zero_le TreeN.one)
  have hz := TreeZ.add_le_add_left (z+TreeZ.oneZ) hh
  rw [add_zero] at hz
  exact next_not_le z (TreeZ.le_trans hz h)

private theorem side_slot (z : TreeZ) (c : C) (hc : c.idx ≠ TreeN.zero)
    (u : R248Word TreeN.zero) :
    ∃ w, omegaSelectedWordNode TreeN.zero (sp z) (appL u [c]) =
      OmegaNode.side z c.idx hc w := by
  rw [omegaSelectedWordNode_appL]
  have hs : omegaSelectedWordNode TreeN.zero (sp z) [c] = OmegaNode.side z c.idx hc [] := by
    rw [omegaSelectedWordNode_cons,omegaSelectedWordNode_nil]
    cases c with
    | mk i hi =>
      cases i with
      | nil => exact False.elim (hc rfl)
      | cons i is => rfl
  rw [hs]
  unfold omegaSelectedWordNode
  exact ⟨_, p3sel_side_descend_base z c.idx hc [] (ArityEmbedding.wordOmega u)⟩

private theorem side_zero (z t : TreeZ) (d : TreeN) (c : C) (hc : c.idx ≠ TreeN.zero)
    (u : R248Word TreeN.zero) (ht : ¬ TreeZ.LE t z) :
    P (sp z) ⟨sp t,d⟩ (M (sp z) (appL u [c])) = Z (sp z) := by
  let a := r249Deep (sp z) TreeN.zero TreeN.zero (appL u [c])
  have hf : P (sp z) a (M (sp z) (appL u [c])) = M (sp z) (appL u [c]) :=
    p3da_binary_project_below (sp z) [] (appL u [c])
  obtain ⟨w,hw⟩ := side_slot z c hc u
  have ha : a = ⟨.side z c.idx hc w,TreeN.zero⟩ := by
    change OmegaHaarAnchorIndex.mk (omegaSelectedWordNode TreeN.zero (sp z) (appL u [c])) TreeN.zero = _
    rw [hw]
  rw [← hf]
  rw [ha]
  exact omegaHaarCompletion_reminimize_disjoint_zero (sp z) _ _ _
    (p3ej_forward_side_disjoint t z c.idx hc w TreeN.zero d ht)

private theorem side_word (z : TreeZ) (x : H (sp z))
    (hf : P (sp z) (cu z) x = x) (hz : P (sp z) (de z) x = Z (sp z)) :
    W (sp z) z x = N (sp z) x := by
  have a := r234_reflection_fixed (sp z) (cu z) x hf
  have aa : R (sp z) (cu z) (N (sp z) x) = N (sp z) x :=
    r234_reflection_fixed (sp z) (cu z) _ (by rw [omegaHaarCompletion_reminimize_neg,hf])
  have b := r234_reflection_zero_mode (sp z) (de z) x hz
  have bb : R (sp z) (de z) (N (sp z) x) = x := by
    rw [← b,omegaHaarCompletion_reflection_involution]
  unfold p3dbFive
  dsimp only
  rw [b,aa,bb,a,b]

private theorem split_word (w : R248Word TreeN.zero) :
    w = [] ∨ ∃ (u : R248Word TreeN.zero) (c : C), w = appL u [c] := by
  induction w with
  | nil => exact Or.inl rfl
  | cons a w ih =>
    rcases ih with rfl | ⟨u,c,hu⟩
    · exact Or.inr ⟨[],a,rfl⟩
    · exact Or.inr ⟨a::u,c,by rw [hu]; rfl⟩

private theorem root_above (z : TreeZ) :
    P (sp z) (cu (z+TreeZ.oneZ)) (M (sp z) []) = Z (sp z) :=
  p3da_binary_project_above (sp z) [] p1 []

private theorem transport_neg (k : TreeZ) (g : O) (x : H g) :
    p3selTransport k g (N g x) = N g (p3selTransport k g x) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective g
  apply omegaPinnedReal_ext
  intro v
  rw [p3sel_transport_at,omegaHaarCompletion_neg_pinned,omegaHaarCompletion_neg_pinned]
  dsimp only [omegaPinnedRealNeg]
  rw [p3sel_transport_at,neg_add,neg_neg]

private theorem minus_cov (g : O) (z : TreeZ) (x : H g) :
    T g (p58Shell g z x) = p58Shell g (z+TreeZ.oneZ) (T g x) := by
  unfold p58Shell omegaHaarCompletion_difference
  dsimp only
  rw [p3sel_transport_add,transport_neg,p3sel_transport_covariant,p3sel_transport_covariant,CRing.neg_neg]
  rfl


theorem p58_shell_self_adjoint (g : O) (z : TreeZ) (x y : H g) :
    B g (p58Shell g z x) y = B g x (p58Shell g z y) := by
  unfold p58Shell
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]

private theorem shell_fixed (g : O) (z : TreeZ) (x : H g) :
    P g (cu z) (p58Shell g z x) = p58Shell g z x := by
  unfold p58Shell
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_nested_up g _ _ (p3dz_spine_step_order z TreeN.zero)]

theorem p58_shell_downstream_zero (g : O) (z : TreeZ) (x : H g) :
    P g (cu (z+TreeZ.oneZ)) (p58Shell g z x) = Z g := by
  unfold p58Shell
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_nested_down g _ _ (p3dz_spine_step_order z TreeN.zero)]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

theorem p58_shell_idempotent (g : O) (z : TreeZ) (x : H g) :
    p58Shell g z (p58Shell g z x) = p58Shell g z x := by
  change D g (P g (cu z) (p58Shell g z x)) (P g (cu (z+TreeZ.oneZ)) (p58Shell g z x)) = p58Shell g z x
  rw [shell_fixed,p58_shell_downstream_zero]
  unfold omegaHaarCompletion_difference
  have hh := omegaHaarCompletion_add_neg_cancel g (Z g)
  rw [omegaHaarCompletion_zero_add] at hh
  rw [hh,omegaHaarCompletion_add_zero]

private theorem word_pair (g : O) (z : TreeZ) (x y : H g) :
    B g (W g z x) y = B g x (W g z y) := by
  have h := p3db_five_pair g (cu z) (de z) x (W g z y)
  dsimp only at h
  rw [p3db_five_involution] at h
  exact h

private theorem compression_before_transport (z : TreeZ) (x : H (sp z))
    (hx : P (sp z) (cu (z+TreeZ.oneZ)) x = x) :
    p58Shell (sp z) z (W (sp z) z x) =
      S (sp z) (q * B (sp z) x (M (sp z) [p1])) (M (sp z) []) := by
  let g := sp z
  let A := p58Shell g z (W g z x)
  let r := q * B g x (M g [p1])
  let Y := S g r (M g [])
  have hY : P g (cu z) Y = Y := by
    dsimp only [Y,g]
    rw [omegaHaarCompletion_reminimize_scale,p3da_binary_mode_fixed]
  apply (omegaHaarCompletion_difference_zero_iff g A Y).mp
  apply p3da_binary_modes_total g
  · rw [omegaHaarCompletion_reminimize_difference,shell_fixed,hY]
  · intro w
    have hh : B g A (M g w) = B g Y (M g w) := by
      change B g (p58Shell g z (W g z x)) (M g w) = B g (S g r (M g [])) (M g w)
      rw [p58_shell_self_adjoint,word_pair,omegaHaarCompletion_pair_scale_left]
      rcases split_word w with rfl | ⟨u,c,rfl⟩
      · have hk : p58Shell g z (M g []) = M g [] := by
          unfold p58Shell
          rw [p3da_binary_mode_fixed,root_above]
          unfold omegaHaarCompletion_difference
          have h := omegaHaarCompletion_add_neg_cancel g (Z g)
          rw [omegaHaarCompletion_zero_add] at h
          rw [h,omegaHaarCompletion_add_zero]
        have hw : W g z (M g []) = r169Frame g (M g []) (M g [p1]) (TreeR.ofQ (-p3bhCosQ)) q :=
          p3er_witness_forward g
        rw [hk,hw,r169Frame_pair_right,p3da_binary_mode_unit,mul_one]
        have hp : B g x (M g []) = 𝟘 := by
          rw [← hx,omegaHaarCompletion_reminimize_selfAdjoint,root_above,
            omegaHaarCompletion_pair_zero_right]
        rw [hp,mul_zero,zero_add]
      · have hne : ([] : R248Word TreeN.zero) ≠ appL u [c] := by
          cases u <;> intro h <;> cases h
        rw [p3da_binary_mode_orth g _ _ hne,mul_zero]
        by_cases hc : c.idx = TreeN.zero
        · have he : c = p1 := Child.ext hc
          subst c
          have hh : P g (cu (z+TreeZ.oneZ)) (M g (appL u [p1])) = M g (appL u [p1]) :=
            p3da_binary_project_below g u [p1]
          have hk : p58Shell g z (M g (appL u [p1])) = Z g := by
            unfold p58Shell
            rw [p3da_binary_mode_fixed,hh]
            exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl
          rw [hk]
          have hp : P g (cu ((z+TreeZ.oneZ)+TreeZ.oneZ)) (Z g) = Z g := omegaHaarCompletion_reminimize_zero _ _
          have hw : W g z (Z g) = Z g := p3et_downstream_word_fixed g z _ hp
          rw [hw,omegaHaarCompletion_pair_zero_right]
        · have hp : P g (cu (z+TreeZ.oneZ)) (M g (appL u [c])) = Z g :=
            side_zero z (z+TreeZ.oneZ) TreeN.zero c hc u (next_not_le z)
          have hd : P g (de z) (M g (appL u [c])) = Z g :=
            side_zero z ((z+TreeZ.oneZ)+TreeZ.oneZ) _ c hc u (next2_not_le z)
          have hk : p58Shell g z (M g (appL u [c])) = M g (appL u [c]) := by
            unfold p58Shell
            rw [p3da_binary_mode_fixed,hp]
            unfold omegaHaarCompletion_difference
            have hz := omegaHaarCompletion_add_neg_cancel g (Z g)
            rw [omegaHaarCompletion_zero_add] at hz
            rw [hz,omegaHaarCompletion_add_zero]
          rw [hk,side_word z _ (p3da_binary_mode_fixed g _) hd,
            omegaHaarCompletion_pair_neg_right]
          have hy : B g x (M g (appL u [c])) = 𝟘 := by
            rw [← hx,omegaHaarCompletion_reminimize_selfAdjoint,hp,
              omegaHaarCompletion_pair_zero_right]
          rw [hy,neg_zero]
    rw [omegaHaarCompletion_pair_difference_left,hh,add_neg_cancel]


private theorem shell_rebase (g f : O) (z : TreeZ) (x : H g) :
    p58Shell f z (J g f x) = J g f (p58Shell g z x) := by
  unfold p58Shell
  rw [← omegaHaarCompletion_reminimize_rebase,← omegaHaarCompletion_reminimize_rebase,
    omegaHaarCompletion_rebase_difference]

theorem p58_full_shell_rank_one (g : O) (z : TreeZ) (x : H g)
    (hx : P g (cu (z+TreeZ.oneZ)) x = x) :
    p58Shell g (z+TreeZ.oneZ) (p58Step g z x) =
      S g (q * B g x (hroot g (z+TreeZ.oneZ))) (hroot g (z+TreeZ.oneZ)) := by
  let f := sp z
  let y := J g f x
  have hy : P f (cu (z+TreeZ.oneZ)) y = y := by
    dsimp only [y]
    rw [← omegaHaarCompletion_reminimize_rebase,hx]
  have hw : W g z x = J f g (W f z y) := (p3es_five_global f g (cu z) (de z) x).symm
  have hm : J f g (M f [p1]) = hroot g (z+TreeZ.oneZ) :=
    (p3de_rebased_binary_mode f g [p1]).symm
  have hj : J f g y = x := by
    dsimp only [y]
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
  have hp := r252_rebase_pair f g y (M f [p1])
  rw [hj,hm] at hp
  have ht : T g (J f g (M f [])) = hroot g (z+TreeZ.oneZ) := by
    have hh := p3es_root_transport (-TreeZ.oneZ) g f
    rw [CRing.neg_neg] at hh
    exact hh
  unfold p58Step
  rw [← minus_cov,hw,shell_rebase,compression_before_transport z y hy,
    omegaHaarCompletion_rebase_scale,← hp]
  dsimp only
  rw [p3sel_transport_scale]
  exact congrArg (S g _) ht

theorem p58_shell_root_fixed (g : O) (z : TreeZ) :
    p58Shell g z (hroot g z) = hroot g z := by
  have h0 : P g (cu z) (hroot g z) = hroot g z := p3et_root_mode_fixed g (sp z)
  have hz : J (sp z) g (Z (sp z)) = Z g := by
    apply omegaHaarCompletion_pair_ext g
    intro x
    have hh := r252_rebase_pair (sp z) g (J g (sp z) x) (Z (sp z))
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,
      omegaHaarCompletion_pair_zero_right] at hh
    exact hh.trans (omegaHaarCompletion_pair_zero_right g x).symm
  have h1 : P g (cu (z+TreeZ.oneZ)) (hroot g z) = Z g := by
    dsimp only
    rw [← omegaHaarCompletion_reminimize_rebase,root_above,hz]
  unfold p58Shell
  rw [h0,h1]
  unfold omegaHaarCompletion_difference
  have hh := omegaHaarCompletion_add_neg_cancel g (Z g)
  rw [omegaHaarCompletion_zero_add] at hh
  rw [hh,omegaHaarCompletion_add_zero]

theorem p58_shell_root_unit (g : O) (z : TreeZ) :
    B g (hroot g z) (hroot g z) = 𝟙 := by
  dsimp only
  rw [r252_rebase_pair,p3da_binary_mode_unit]

theorem p58_step_pair (g : O) (z : TreeZ) (x y : H g) :
    B g (p58Step g z x) (p58Step g z y) = B g x y := by
  unfold p58Step
  dsimp only
  rw [p3sel_transport_pair,p3db_five_pair]

theorem p58_shell_invariant_outer (g : O) (z : TreeZ) (x : H g)
    (hx : P g (cu (z+TreeZ.oneZ)) x = x) :
    P g (cu (z+TreeZ.oneZ)) (p58Step g z x) = p58Step g z x :=
  p3et_holding_cut_invariant g z x hx

theorem p58_invariant_downstream (g : O) (z : TreeZ) (x : H g)
    (hx : P g (cu ((z+TreeZ.oneZ)+TreeZ.oneZ)) x = x) :
    P g (cu ((z+TreeZ.oneZ)+TreeZ.oneZ)) (p58Step g z x) = p58Step g z x :=
  p3et_downstream_cut_invariant g z x hx

theorem p58_shell_no_return (g : O) (z : TreeZ) (x : H g)
    (hx : P g (cu ((z+TreeZ.oneZ)+TreeZ.oneZ)) x = x) :
    p58Shell g (z+TreeZ.oneZ) (p58Step g z x) = Z g := by
  have h := p58_invariant_downstream g z x hx
  have hf := omegaHaarCompletion_reminimize_nested_up g _ _
    (p3dz_spine_step_order (z+TreeZ.oneZ) TreeN.zero) (p58Step g z x)
  rw [h] at hf
  unfold p58Shell
  rw [hf,h]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

theorem p58_shell_one_step (g : O) (z : TreeZ) (x : H g)
    (hx : P g (cu (z+TreeZ.oneZ)) x = x) :
    p58Shell g (z+TreeZ.oneZ) (p58Step g z x) =
      p58Shell g (z+TreeZ.oneZ) (p58Step g z (p58Shell g (z+TreeZ.oneZ) x)) := by
  rw [p58_full_shell_rank_one g z x hx,
    p58_full_shell_rank_one g z _ (shell_fixed g _ _),p58_shell_self_adjoint,p58_shell_root_fixed]

theorem p58_shell_autonomous_orbit (g : O) (z : TreeZ) (x : H g)
    (hx : P g (cu (z+TreeZ.oneZ)) x = x) (n : TreeN) :
    p58Shell g (z+TreeZ.oneZ) (p3dotCaptureOrbit g (p58Step g z) x n) =
      p3dotCaptureOrbit g (fun y => p58Shell g (z+TreeZ.oneZ) (p58Step g z y))
        (p58Shell g (z+TreeZ.oneZ) x) n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    let y := p3dotCaptureOrbit g (p58Step g z) x n
    have hy : P g (cu (z+TreeZ.oneZ)) y = y := by
      cases n with
      | nil => exact hx
      | cons c n =>
        cases c
        exact p3dot_capture_forward_fixed g (cu (z+TreeZ.oneZ)) (p58Step g z)
          (p58_shell_invariant_outer g z) x (p58_shell_invariant_outer g z x hx) n
    change p58Shell g (z+TreeZ.oneZ) (p58Step g z y) =
      p58Shell g (z+TreeZ.oneZ) (p58Step g z
        (p3dotCaptureOrbit g (fun a => p58Shell g (z+TreeZ.oneZ) (p58Step g z a))
          (p58Shell g (z+TreeZ.oneZ) x) n))
    rw [p58_shell_one_step g z y hy,ih]

local notation "E" => omegaHaarCompletion_energy

theorem p58_shell_bank_balance (g : O) (z : TreeZ) (x : H g)
    (hx : P g (cu (z+TreeZ.oneZ)) x = x) (n : TreeN) :
    E g (P g (cu ((z+TreeZ.oneZ)+TreeZ.oneZ)) (p3dotCaptureOrbit g (p58Step g z) x n)) +
    E g (p58Shell g (z+TreeZ.oneZ) (p3dotCaptureOrbit g (p58Step g z) x n)) = E g x := by
  let y := p3dotCaptureOrbit g (p58Step g z) x n
  have hy : P g (cu (z+TreeZ.oneZ)) y = y := by
    cases n with
    | nil => exact hx
    | cons c n =>
      cases c
      exact p3dot_capture_forward_fixed g (cu (z+TreeZ.oneZ)) (p58Step g z)
        (p58_shell_invariant_outer g z) x (p58_shell_invariant_outer g z x hx) n
  have he := omegaHaarCompletion_reminimize_pythagoras g (cu ((z+TreeZ.oneZ)+TreeZ.oneZ)) y
  have hp := p3dot_capture_orbit_pair g (p58Step g z) (p58_step_pair g z) x x n
  rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at hp
  change _ + E g (D g (P g (cu (z+TreeZ.oneZ)) y)
    (P g (cu ((z+TreeZ.oneZ)+TreeZ.oneZ)) y)) = E g x
  rw [hy]
  exact he.symm.trans hp


theorem p58_shell_first_energy (g : O) (z : TreeZ) (x : H g)
    (hx : P g (cu (z+TreeZ.oneZ)) x = x) :
    E g (p58Shell g (z+TreeZ.oneZ) (p58Step g z x)) =
      (q*q) * (B g x (hroot g (z+TreeZ.oneZ)) * B g x (hroot g (z+TreeZ.oneZ))) := by
  rw [p58_full_shell_rank_one g z x hx,omegaHaarCompletion_energy_scale,
    ← omegaHaarCompletion_pair_self,p58_shell_root_unit,mul_one,mul_mul_mul_comm]

theorem p58_shell_retained_energy_ratio (g : O) (z : TreeZ) (x : H g)
    (hx : P g (cu (z+TreeZ.oneZ)) x = x) :
    E g (p58Shell g (z+TreeZ.oneZ) (p58Step g z (p58Step g z x))) =
      (q*q) * E g (p58Shell g (z+TreeZ.oneZ) (p58Step g z x)) := by
  rw [p58_shell_one_step g z _ (p58_shell_invariant_outer g z x hx),
    p58_shell_first_energy g z _ (shell_fixed g _ _),
    p58_full_shell_rank_one g z x hx,omegaHaarCompletion_pair_scale_left,p58_shell_root_unit,mul_one,
    omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,p58_shell_root_unit,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p58Shell
#print axioms LocalStar.Rootless.p58Step
#print axioms LocalStar.Rootless.p58_full_shell_rank_one
#print axioms LocalStar.Rootless.p58_shell_root_fixed
#print axioms LocalStar.Rootless.p58_shell_root_unit
#print axioms LocalStar.Rootless.p58_step_pair
#print axioms LocalStar.Rootless.p58_shell_invariant_outer
#print axioms LocalStar.Rootless.p58_invariant_downstream
#print axioms LocalStar.Rootless.p58_shell_no_return
#print axioms LocalStar.Rootless.p58_shell_one_step
#print axioms LocalStar.Rootless.p58_shell_autonomous_orbit
#print axioms LocalStar.Rootless.p58_shell_bank_balance
#print axioms LocalStar.Rootless.p58_shell_first_energy
#print axioms LocalStar.Rootless.p58_shell_retained_energy_ratio
#print axioms LocalStar.Rootless.p58_shell_self_adjoint
#print axioms LocalStar.Rootless.p58_shell_downstream_zero
#print axioms LocalStar.Rootless.p58_shell_idempotent
