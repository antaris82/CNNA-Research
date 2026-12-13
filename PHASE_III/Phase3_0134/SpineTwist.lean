import Phase3_0133.DirectedCapture

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "R" => omegaHaarCompletion_reflection g
local notation "B" => omegaHaarCompletion_pair g
local notation "E" => omegaHaarCompletion_energy g
local notation "Z" => omegaHaarCompletion_zero g
local notation "N" => omegaHaarCompletion_neg g
local notation "S" => omegaHaarCompletion_scale g
local notation "T" => (fun t => p3selTransport t g)
local notation "orb" => p3dotCaptureOrbit g
local notation "a" => (fun (z : TreeZ) (b : TreeN) => OmegaHaarAnchorIndex.mk (OmegaNode.spine z) b)
local notation "q" => (fun (s : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero) =>
  OmegaHaarAnchorIndex.mk (OmegaNode.side s c hc []) TreeN.zero)

theorem p3dot_side_spine_projection_commute (z s : TreeZ) (b c : TreeN)
    (hc : c ≠ TreeN.zero) (x : H) :
    P (a z b) (P (q s c hc) x) = P (q s c hc) (P (a z b) x) := by
  have hout : ¬ OmegaInCone TreeN.zero (.side s c hc []) (.spine z) := by
    rintro ⟨w,hw⟩
    rw [p3sel_side_descend_base] at hw
    cases hw
  rcases p3dr_outside_binary_cases (q s c hc) (a z b) rfl hout with h | h
  · rw [omegaHaarCompletion_reminimize_nested_up g _ _ h,
      omegaHaarCompletion_reminimize_nested_down g _ _ h]
  · rw [omegaHaarCompletion_reminimize_disjoint_zero g _ _ _ (fun e => (h e).symm),
      omegaHaarCompletion_reminimize_disjoint_zero g _ _ _ h]

theorem p3dot_side_spine_reflection_commute (z s : TreeZ) (b c : TreeN)
    (hc : c ≠ TreeN.zero) (x : H) :
    P (a z b) (R (q s c hc) x) = R (q s c hc) (P (a z b) x) :=
  ((p3acc_boundary_reflection_commute_iff g _ _).mpr
    ((p3acc_boundary_sector_commute_iff g _ _).mp
      (p3dot_side_spine_projection_commute g z s b c hc))) x

def p3dotTwistedTranslation (t : TreeZ) (r : OmegaHaarAnchorIndex) (x : H) : H :=
  T t (R r x)

local notation "F" => p3dotTwistedTranslation g

theorem p3dot_twist_isometry (t : TreeZ) (r : OmegaHaarAnchorIndex) (x y : H) :
    B (F t r x) (F t r y) = B x y := by
  unfold p3dotTwistedTranslation
  rw [p3sel_transport_pair, omegaHaarCompletion_reflection_pair]

private theorem pullSpine (t z : TreeZ) (b : TreeN) (x : H) :
    P (a z b) (T t x) = T t (P (a (z+t) b) x) := by
  have h := p3sel_transport_covariant t g (a (z+t) b) x
  change T t (P (a (z+t) b) x) = P (a ((z+t)+ -t) b) (T t x) at h
  rw [add_assoc,add_neg_cancel,add_zero] at h
  exact h.symm

theorem p3dot_twist_covariant_spine (t z s : TreeZ) (b c : TreeN)
    (hc : c ≠ TreeN.zero) (x : H) :
    P (a z b) (F t (q s c hc) x) = F t (q s c hc) (P (a (z+t) b) x) := by
  unfold p3dotTwistedTranslation
  rw [pullSpine, p3dot_side_spine_reflection_commute]

theorem p3dot_twist_all_spine_pair (t s : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero)
    (n : TreeN) (z : TreeZ) (b : TreeN) (x y : H) :
    B (P (a z b) (orb (F t (q s c hc)) x n)) (P (a z b) (orb (F t (q s c hc)) y n)) =
      B (P (a z b) (orb (T t) x n)) (P (a z b) (orb (T t) y n)) := by
  induction n generalizing z with
  | nil => rfl
  | cons u n ih =>
    cases u
    change B (P (a z b) (F t (q s c hc) (orb (F t (q s c hc)) x n)))
      (P (a z b) (F t (q s c hc) (orb (F t (q s c hc)) y n))) =
      B (P (a z b) (T t (orb (T t) x n))) (P (a z b) (T t (orb (T t) y n)))
    rw [p3dot_twist_covariant_spine, p3dot_twist_covariant_spine, p3dot_twist_isometry,
      pullSpine, pullSpine, p3sel_transport_pair]
    exact ih (z+t)

theorem p3dot_twist_all_spine_energy (t s : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero)
    (n : TreeN) (z : TreeZ) (b : TreeN) (x : H) :
    E (P (a z b) (orb (F t (q s c hc)) x n)) =
      E (P (a z b) (orb (T t) x n)) := by
  rw [← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self]
  exact p3dot_twist_all_spine_pair g t s c hc n z b x x

theorem p3dot_twist_signed_witnesses (t s s' : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero)
    (hne : s ≠ s') :
    ∃ x y : H, E x = 𝟙 ∧ E y = 𝟙 ∧
      F t (q s c hc) x = T t x ∧ F t (q s c hc) y = N (T t y) := by
  let x := p3dotCaptureBank g (.side s c hc []) TreeN.zero
  let y := p3dotCaptureBank g (.side s' c hc []) TreeN.zero
  have h1 : P (q s c hc) x = x := p3ek_capture_bank_binary_fixed g _ _
  have h0 : P (q s' c hc) y = y := p3ek_capture_bank_binary_fixed g _ _
  have h2 : P (q s c hc) y = Z := by
    rw [← h0, p3ejHost_side_base_zero g s s' c c hc hc [] [] TreeN.zero TreeN.zero hne]
  refine ⟨x,y,p3dot_capture_bank_unit g _ _,p3dot_capture_bank_unit g _ _,?_,?_⟩
  · unfold p3dotTwistedTranslation
    rw [r234_reflection_fixed g _ _ h1]
  · unfold p3dotTwistedTranslation
    rw [(p3acc_reflection_neg_iff g _ _).mpr h2]
    apply omegaHaarCompletion_pair_ext g
    intro w
    have hpush (z : H) : B w (T t z) = B (T (-t) w) z := by
      have hh := p3sel_transport_pair t g (T (-t) w) z
      rw [p3sel_transport_right_inverse] at hh
      exact hh
    rw [hpush, omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_neg_right, hpush]

theorem p3dot_twist_not_scalar (t s s' : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero)
    (hne : s ≠ s') : ¬ ∃ k : TreeR QStar, ∀ x : H, F t (q s c hc) x = S k (T t x) := by
  rintro ⟨k,hk⟩
  obtain ⟨x,y,hx,hy,hpos,hneg⟩ := p3dot_twist_signed_witnesses g t s s' c hc hne
  have bx : B (T t x) (T t x) = 𝟙 := by
    rw [p3sel_transport_pair, omegaHaarCompletion_pair_self, hx]
  have by' : B (T t y) (T t y) = 𝟙 := by
    rw [p3sel_transport_pair, omegaHaarCompletion_pair_self, hy]
  have h1 := congrArg (B (T t x)) ((hk x).symm.trans hpos)
  rw [omegaHaarCompletion_pair_scale_right, bx, mul_one] at h1
  have h2 := congrArg (B (T t y)) ((hk y).symm.trans hneg)
  rw [omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_neg_right, by', mul_one] at h2
  have h : (𝟙 : QStar) = -𝟙 := by
    apply TreeR.ofQ_injective
    rw [TreeR.ofQ_one, TreeR.ofQ_neg, TreeR.ofQ_one]
    exact h1.symm.trans h2
  exact of_decide_eq_false (inst := decEqK _ _) rfl h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dot_side_spine_projection_commute
#print axioms LocalStar.Rootless.p3dot_side_spine_reflection_commute
#print axioms LocalStar.Rootless.p3dot_twist_isometry
#print axioms LocalStar.Rootless.p3dot_twist_covariant_spine
#print axioms LocalStar.Rootless.p3dot_twist_all_spine_pair
#print axioms LocalStar.Rootless.p3dot_twist_all_spine_energy
#print axioms LocalStar.Rootless.p3dot_twist_signed_witnesses

#print axioms LocalStar.Rootless.p3dot_twist_not_scalar
