import Phase3_0219.CL217RegionalRigidity
import Phase3_0104.BinaryAtoms
import Rootless_Global.G598HaarHalfAnglePlane

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless.SectorRead
open Energy

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "F" => TreeR QStar
local notation "I" => OmegaHaarAnchorIndex
local notation "W" => R248Word TreeN.zero
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "A" => omegaHaarCompletion_add p
local notation "N" => omegaHaarCompletion_neg p
local notation "D" => omegaHaarCompletion_difference p
local notation "Z" => omegaHaarCompletion_zero p
local notation "e" => p3daBinaryMode p
local notation "d" => r249Deep p TreeN.zero TreeN.zero
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def read (a : I) (x : H) : F := E (P a x)

def shell (w : W) (x : H) : F :=
    read p (d w) x + -read p (d (c₀ :: w)) x + -read p (d (c₁ :: w)) x

private theorem double_cancel {x y : F} (h : x + x = y + y) : x = y := by
    rw [← omegaRealTwo_mul_eq_add, ← omegaRealTwo_mul_eq_add] at h
    have hh := congrArg (fun z : F => TreeR.ofQ (eps (K := QStar) TreeN.one) * z) h
    rw [← mul_assoc, r165Half_two, one_mul, ← mul_assoc, r165Half_two, one_mul] at hh
    exact hh

private theorem self_opposite {x : F} (h : x = -x) : x = 𝟘 := by
    apply double_cancel
    exact (congrArg (fun y : F => x + y) h).trans ((add_neg_cancel x).trans (zero_add _).symm)

theorem read_pair (a : I) (x : H) : read p a x = B x (P a x) := by
    unfold read
    rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_reminimize_selfAdjoint,
        omegaHaarCompletion_reminimize_idem]

theorem shell_square (w : W) (x : H) : shell p w x = B x (e w) * B x (e w) := by
    calc
        _ = B x (cnnaBinaryShell p w x) := by
            unfold shell cnnaBinaryShell
            rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
                read_pair, read_pair, read_pair]
        _ = _ := by
            rw [cnna_binary_shell_rank_one, omegaHaarCompletion_pair_scale_right]

theorem quarter_orthogonal (J : H → H) (hj : ∀ x, J (J x) = N x)
        (hp : ∀ x y, B (J x) (J y) = B x y) (x : H) : B (J x) x = 𝟘 := by
    apply self_opposite
    have h := hp (J x) x
    rw [hj, omegaHaarCompletion_pair_neg_left, omegaHaarCompletion_pair_comm p x (J x)] at h
    exact h.symm

theorem shell_contrast (J : H → H) (hj : ∀ x, J (J x) = N x)
        (hp : ∀ x y, B (J x) (J y) = B x y) (w : W) :
        shell p w (e w) = 𝟙 ∧ shell p w (J (e w)) = 𝟘 := by
    constructor
    · rw [shell_square, p3da_binary_mode_unit, one_mul]
    · rw [shell_square, quarter_orthogonal p J hj hp, zero_mul]

theorem parent_and_children (w : W) :
        read p (d w) (e w) = 𝟙 ∧
        read p (d (c₀ :: w)) (e w) = 𝟘 ∧ read p (d (c₁ :: w)) (e w) = 𝟘 := by
    have root : P (d w) (e w) = e w := p3da_binary_project_below p [] w
    have child (c : Child (r248Arity TreeN.zero)) : P (d (c :: w)) (e w) = Z :=
        p3da_binary_project_above p [] c w
    constructor
    · rw [read_pair, root, p3da_binary_mode_unit]
    constructor
    · rw [read_pair, child, omegaHaarCompletion_pair_zero_right]
    · rw [read_pair, child, omegaHaarCompletion_pair_zero_right]

theorem three_read_bound (J : H → H) (hj : ∀ x, J (J x) = N x)
        (hp : ∀ x y, B (J x) (J y) = B x y) (w : W) (δ : F)
        (h : ∀ a : I, a = d w ∨ a = d (c₀ :: w) ∨ a = d (c₁ :: w) →
            read p a (e w) ≤ read p a (J (e w)) + δ ∧
            read p a (J (e w)) ≤ read p a (e w) + δ) :
        𝟙 ≤ (δ + δ) + δ := by
    have hm := (h _ (Or.inl rfl)).1
    have hl := (h _ (Or.inr (Or.inl rfl))).2
    have hr := (h _ (Or.inr (Or.inr rfl))).2
    obtain ⟨hb, h₀, h₁⟩ := parent_and_children p w
    rw [hb] at hm
    rw [h₀, zero_add] at hl
    rw [h₁, zero_add] at hr
    have hs := (shell_contrast p J hj hp w).2
    unfold shell at hs
    rw [add_assoc, ← neg_add] at hs
    rw [eq_of_add_neg_eq_zero hs] at hm
    exact TreeR.le_trans hm (TreeR.add_le_add_right δ (TreeR.add_le_add hl hr))

def invariantApprox (J : H → H) (x : H) (f : H → F) (δ : F) : Prop :=
    ∃ r : F, (f x ≤ r + δ ∧ r ≤ f x + δ) ∧ (f (J x) ≤ r + δ ∧ r ≤ f (J x) + δ)

theorem shell_error_bound (J : H → H) (hj : ∀ x, J (J x) = N x)
        (hp : ∀ x y, B (J x) (J y) = B x y) (w : W) (δ : F)
        (h : invariantApprox p J (e w) (shell p w) δ) : 𝟙 ≤ δ + δ := by
    obtain ⟨r, ⟨hm, _⟩, ⟨_, hz⟩⟩ := h
    obtain ⟨h₁, h₀⟩ := shell_contrast p J hj hp w
    rw [h₁] at hm
    rw [h₀, zero_add] at hz
    exact TreeR.le_trans hm (TreeR.add_le_add_right δ hz)

theorem three_read_error_bound (J : H → H) (hj : ∀ x, J (J x) = N x)
        (hp : ∀ x y, B (J x) (J y) = B x y) (w : W) (δ : F)
        (h : ∀ a : I, a = d w ∨ a = d (c₀ :: w) ∨ a = d (c₁ :: w) →
            invariantApprox p J (e w) (read p a) δ) :
        𝟙 ≤ ((δ + δ) + (δ + δ)) + (δ + δ) := by
    apply three_read_bound p J hj hp w (δ + δ)
    intro a ha
    obtain ⟨r, ⟨hm, hn⟩, ⟨hy, hz⟩⟩ := h a ha
    constructor
    · rw [← add_assoc]
      exact TreeR.le_trans hm (TreeR.add_le_add_right δ hz)
    · rw [← add_assoc]
      exact TreeR.le_trans hy (TreeR.add_le_add_right δ hn)

private theorem difference_cancel (x y : H) : A (D x y) y = x := by
    unfold omegaHaarCompletion_difference
    rw [omegaHaarCompletion_add_assoc, omegaHaarCompletion_add_comm p (N y) y,
        omegaHaarCompletion_add_neg_cancel, omegaHaarCompletion_add_zero]

private theorem difference_zero (x : H) : D x Z = x := by
    have h := difference_cancel p x Z
    rw [omegaHaarCompletion_add_zero] at h
    exact h

private theorem centered_difference (x y z : H) : D (D x z) (D y z) = D x y := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
        CRing.sub_sub_sub_cancel]

private theorem difference_polarization (x y : H) :
        E (D x y) = (E x + E y) + -(B x y + B x y) := by
    rw [← omegaHaarCompletion_pair_self p (D x y), omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_comm p y x, neg_add, neg_neg, add_comm (-(B x y)) (E y),
        add_add_add_comm, neg_add]

private theorem polarized (x y u v : H) (hx : E x = E u) (hy : E y = E v)
        (hd : E (D x y) = E (D u v)) : B x y = B u v := by
    rw [difference_polarization, difference_polarization, hx, hy] at hd
    have h := congrArg (fun z : F => -z) (CRing.add_left_cancel hd)
    rw [neg_neg, neg_neg] at h
    exact double_cancel h

def preservesDistances (T : H → H) : Prop :=
    ∀ a x y, read p a (D (T x) (T y)) = read p a (D x y)

theorem centered_sign (T : H → H) (h : preservesDistances p T) :
        (∀ x, D (T x) (T Z) = x) ∨ (∀ x, D (T x) (T Z) = N x) := by
    apply RegionalRigidity.common_sign p (fun x => D (T x) (T Z))
    intro a x y
    have hx (v : H) : read p a (D (T v) (T Z)) = read p a v := by
        rw [h a v Z, difference_zero]
    apply polarized p _ _ _ _ (hx x) (hx y)
    rw [← omegaHaarCompletion_reminimize_difference, ← omegaHaarCompletion_reminimize_difference,
        centered_difference]
    exact h a x y

theorem affine_sign (T : H → H) (h : preservesDistances p T) :
        (∀ x, T x = A x (T Z)) ∨ (∀ x, T x = A (N x) (T Z)) := by
    rcases centered_sign p T h with hi | hn
    · left
      intro x
      exact (difference_cancel p (T x) (T Z)).symm.trans (congrArg (fun y => A y (T Z)) (hi x))
    · right
      intro x
      exact (difference_cancel p (T x) (T Z)).symm.trans (congrArg (fun y => A y (T Z)) (hn x))

private theorem opposite_difference (x y : H) : D (N x) (N y) = N (D x y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_difference_right, neg_add]

theorem difference_sign (T : H → H) (h : preservesDistances p T) :
        (∀ x y, D (T x) (T y) = D x y) ∨ (∀ x y, D (T x) (T y) = N (D x y)) := by
    rcases centered_sign p T h with hi | hn
    · left
      intro x y
      rw [← centered_difference p (T x) (T y) (T Z), hi x, hi y]
    · right
      intro x y
      rw [← centered_difference p (T x) (T y) (T Z), hn x, hn y, opposite_difference]

theorem affine_iff (T : H → H) : preservesDistances p T ↔
        (∀ x, T x = A x (T Z)) ∨ (∀ x, T x = A (N x) (T Z)) := by
    refine ⟨affine_sign p T, ?_⟩
    have translate (x y z : H) : D (A x z) (A y z) = D x y := by
        apply omegaHaarCompletion_pair_ext p
        intro u
        rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_difference_right,
            neg_add, add_add_add_comm, add_neg_cancel, add_zero]
    rintro (hi | hn) a x y
    · rw [hi x, hi y, translate]
    · rw [hn x, hn y, translate, opposite_difference, read_pair, read_pair,
          omegaHaarCompletion_reminimize_neg, omegaHaarCompletion_pair_neg_left,
          omegaHaarCompletion_pair_neg_right, neg_neg]

theorem additive_sign (T : H → H) (ha : ∀ x y, T (A x y) = A (T x) (T y))
        (h : ∀ a x, read p a (T x) = read p a x) :
        (∀ x, T x = x) ∨ (∀ x, T x = N x) := by
    have hd (x y : H) : D (T x) (T y) = T (D x y) := by
        have hxy := ha (D x y) y
        rw [difference_cancel] at hxy
        rw [hxy]
        unfold omegaHaarCompletion_difference
        rw [omegaHaarCompletion_add_assoc, omegaHaarCompletion_add_neg_cancel,
            omegaHaarCompletion_add_zero]
    have hz : T Z = Z := by
        have hh := hd Z Z
        rw [(omegaHaarCompletion_difference_zero_iff p (T Z) (T Z)).mpr rfl,
            difference_zero] at hh
        exact hh.symm
    have ht : preservesDistances p T := by
        intro a x y
        rw [hd, h]
    have hh := centered_sign p T ht
    rw [hz] at hh
    rcases hh with hi | hn
    · left
      intro x
      exact (difference_zero p (T x)).symm.trans (hi x)
    · right
      intro x
      exact (difference_zero p (T x)).symm.trans (hn x)

private theorem mode_not_opposite (w : W) : e w ≠ N (e w) := by
    intro he
    have hh := congrArg (B (e w)) he
    rw [omegaHaarCompletion_pair_neg_right, p3da_binary_mode_unit] at hh
    have ho : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
    rw [self_opposite hh] at ho
    exact TreeR.lt_irrefl _ ho

private theorem unit_alignment (w : W) (x : H) (hx : E x = 𝟙) (s : F)
        (hs : s * s = 𝟙) (hc : B x (e w) = s) :
        x = omegaHaarCompletion_scale p s (e w) := by
    have he : E (e w) = 𝟙 := (omegaHaarCompletion_pair_self p _).symm.trans (p3da_binary_mode_unit p w)
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    rw [omegaHaarCompletion_pair_self, difference_polarization, hx,
        omegaHaarCompletion_energy_scale, he, mul_one, omegaHaarCompletion_pair_scale_right,
        hc, hs, add_neg_cancel]

theorem mode_fiber (w : W) (x : H) (h : ∀ a, read p a x = read p a (e w)) :
        x = e w ∨ x = N (e w) := by
    let s := B x (e w)
    have hs : s * s = 𝟙 := by
        change B x (e w) * B x (e w) = 𝟙
        have he : shell p w x = shell p w (e w) := by
            unfold shell
            rw [h, h, h]
        rw [shell_square, shell_square, p3da_binary_mode_unit, one_mul] at he
        exact he
    have hi : x = omegaHaarCompletion_scale p s (e w) := by
        apply RegionalRigidity.read_ext p
        intro a
        obtain ⟨b, ha, hb⟩ := omegaHaarAnchorLE_common a (r249Base p TreeN.zero)
        have hf : P b (e w) = e w := by
            have hh := omegaHaarCompletion_reminimize_nested_up p _ _ hb (e w)
            rw [p3da_binary_mode_fixed] at hh
            exact hh
        have hx := h b
        unfold read at hx
        rw [hf, ← omegaHaarCompletion_pair_self p (e w), p3da_binary_mode_unit] at hx
        have hc : B (P b x) (e w) = s := by
            rw [omegaHaarCompletion_reminimize_selfAdjoint, hf]
        rw [← omegaHaarCompletion_reminimize_nested_down p a b ha x, unit_alignment p w _ hx s hs hc]
    rcases p3x_sq_one_cases s hs with hp | hn
    · left
      rw [hi, hp, omegaHaarCompletion_scale_one]
    · right
      rw [hi, hn, r177Scale_negOne]

theorem no_quarter_at_mode (J : H → H) (hj : ∀ x, J (J x) = N x) (w : W) :
        ¬ ∀ a, read p a (J (e w)) = read p a (e w) := by
    intro h
    apply mode_not_opposite p w
    rcases mode_fiber p w _ h with hi | hn
    · exact hi.symm.trans ((congrArg J hi).symm.trans (hj (e w)))
    · have hfix : J (J (e w)) = J (e w) := (hj (e w)).trans hn.symm
      have hh := (hj (J (e w))).symm.trans ((congrArg J hfix).trans (hj (e w)))
      rw [hn] at hh
      have hnn : N (N (e w)) = e w := by
          apply omegaHaarCompletion_pair_ext p
          intro z
          rw [omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_neg_right, neg_neg]
      exact hnn.symm.trans hh

theorem no_quarter (J : H → H) (hj : ∀ x, J (J x) = N x) :
        ¬ ∀ a x, read p a (J x) = read p a x :=
    fun h => no_quarter_at_mode p J hj [] (fun a => h a (e []))

theorem no_quarter_distance (J : H → H) (hj : ∀ x, J (J x) = N x) :
        ¬ preservesDistances p J := by
    intro h
    have hi (x y : H) : D (J (J x)) (J (J y)) = D x y := by
        rcases difference_sign p J h with hid | hn
        · rw [hid, hid]
        · rw [hn, hn]
          apply omegaHaarCompletion_pair_ext p
          intro z
          rw [omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_neg_right, neg_neg]
    have hu := hi (e []) Z
    rw [hj, hj, opposite_difference, difference_zero] at hu
    exact mode_not_opposite p [] hu.symm

end LocalStar.Rootless.SectorRead

#print axioms LocalStar.Rootless.SectorRead.read_pair
#print axioms LocalStar.Rootless.SectorRead.shell_square
#print axioms LocalStar.Rootless.SectorRead.quarter_orthogonal
#print axioms LocalStar.Rootless.SectorRead.shell_contrast
#print axioms LocalStar.Rootless.SectorRead.parent_and_children
#print axioms LocalStar.Rootless.SectorRead.three_read_bound
#print axioms LocalStar.Rootless.SectorRead.shell_error_bound
#print axioms LocalStar.Rootless.SectorRead.three_read_error_bound
#print axioms LocalStar.Rootless.SectorRead.centered_sign
#print axioms LocalStar.Rootless.SectorRead.affine_sign
#print axioms LocalStar.Rootless.SectorRead.additive_sign
#print axioms LocalStar.Rootless.SectorRead.no_quarter
#print axioms LocalStar.Rootless.SectorRead.difference_sign
#print axioms LocalStar.Rootless.SectorRead.affine_iff
#print axioms LocalStar.Rootless.SectorRead.no_quarter_distance
#print axioms LocalStar.Rootless.SectorRead.mode_fiber
#print axioms LocalStar.Rootless.SectorRead.no_quarter_at_mode
