import Phase3_0193.GenesisDRPRecordPullback

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "W" => ffDRPProtectedRounds
local notation "X" => ffDRPSourceOnly
local notation "ord" => (s (s TreeN.two))

private def v₀ : PE := PE.var o
private def v₁ : PE := PE.var (s o)
private def v₂ : PE := PE.var (s (s o))
private def double : PE := PE.one + PE.one

private theorem matching_cert :
    polyCheck (v₀*((v₁ + -v₂) + -(v₂ + -v₁)) + -(v₀*((double*(PE.one + -v₀))*v₁)))
      ((v₀*v₀*v₁ + -(v₀*v₂)) + -(v₀*(v₂ + -(v₀*v₁)))) = true := by decide +kernel

theorem ff_drp_exclusive_distance_defect (p : N) (cut : OmegaHaarAnchorIndex)
    (x y : H p) (t : F) (hy : P p cut y = y)
    (he : E p x = E p y) (ht : E p (P p cut x) = (t*t)*E p x) :
    t*E p (D p x y) + -(t*(((𝟙+𝟙)*(𝟙 + -t))*E p x)) =
      E p (D p (P p cut x) (S p t y)) := by
    have hc : B p (P p cut x) y = B p x y := by
        rw [omegaHaarCompletion_reminimize_selfAdjoint,hy]
    have hc' : B p y (P p cut x) = B p x y :=
        (omegaHaarCompletion_pair_comm p y (P p cut x)).trans hc
    simp only [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,hc,hc',omegaHaarCompletion_pair_comm p y x]
    rw [omegaHaarCompletion_pair_self p x,omegaHaarCompletion_pair_self p y,
        omegaHaarCompletion_pair_self p (P p cut x), ← he, ht]
    exact polyCheck_sound (ρ := lookup [t,E p x,B p x y]) matching_cert

theorem ff_drp_exclusive_distance_lower (p : N) (cut : OmegaHaarAnchorIndex)
    (x y : H p) (t : F) (hp : 𝟘 < t) (hy : P p cut y = y)
    (he : E p x = E p y) (ht : E p (P p cut x) = (t*t)*E p x) :
    (((𝟙+𝟙)*(𝟙 + -t))*E p x) ≤ E p (D p x y) := by
    have hn : 𝟘 ≤ t*E p (D p x y) + -(t*(((𝟙+𝟙)*(𝟙 + -t))*E p x)) := by
        rw [ff_drp_exclusive_distance_defect p cut x y t hy he ht]
        exact omegaHaarCompletion_energy_nonneg p _
    have hl : t*(((𝟙+𝟙)*(𝟙 + -t))*E p x) ≤ t*E p (D p x y) :=
        (TreeR.nonneg_iff _).1 hn
    apply TreeR.le_of_not_lt
    intro h
    exact (TreeR.not_lt_of_le hl) (TreeR.mul_lt_mul_of_pos_left hp h)

theorem ff_drp_exclusive_distance_attained (p : N) (cut : OmegaHaarAnchorIndex)
    (x y : H p) (t : F) (hp : 𝟘 < t) (hy : P p cut y = y)
    (he : E p x = E p y) (ha : P p cut x = S p t y) :
    E p (D p x y) = ((𝟙+𝟙)*(𝟙 + -t))*E p x := by
    have ht : E p (P p cut x) = (t*t)*E p x := by
        rw [ha,omegaHaarCompletion_energy_scale,he]
    have hs : D p (P p cut x) (S p t y) = omegaHaarCompletion_zero p := by
        rw [ha]
        exact omegaHaarCompletion_add_neg_cancel p _
    have hh := ff_drp_exclusive_distance_defect p cut x y t hy he ht
    rw [hs, ← omegaHaarCompletion_pair_self p (omegaHaarCompletion_zero p),
        omegaHaarCompletion_pair_zero_right] at hh
    have hm : t*E p (D p x y) = t*(((𝟙+𝟙)*(𝟙 + -t))*E p x) := by
        apply CRing.add_right_cancel (c := -(t*(((𝟙+𝟙)*(𝟙 + -t))*E p x)))
        rw [hh,add_neg_cancel]
    have hne : t ≠ 𝟘 := by
        intro h
        rw [h] at hp
        exact (TreeR.not_lt_of_le (TreeR.le_refl (𝟘 : F))) hp
    exact TreeR.mul_left_cancel_of_ne hne hm

theorem ff_drp_record_rounds_scale_from_adjoint (p : N) (g : FFLateralSite) (f n : TreeN)
    (r : F) (x : H p) : W p g f (S p r x) n = S p r (W p g f x n) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_comm p y (W p g f (S p r x) n),
        ff_drp_protected_rounds_native_adjoint,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p y (W p g f x n),
        ff_drp_protected_rounds_native_adjoint]

private theorem left_axis_scale (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (t : F) :
    X p g f t 𝟘 = S p t (X p g f 𝟙 𝟘) := by
    rw [ff_drp_source_span p g h f hf t 𝟘,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

private theorem right_axis_scale (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (t : F) :
    X p g f 𝟘 t = S p t (X p g f 𝟘 𝟙) := by
    rw [ff_drp_source_span p g h f hf 𝟘 t,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

private theorem source_shell_energy (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : F) (hab : a*a+b*b = 𝟙) (n : TreeN) :
    E p (W p g f (X p g f a b) n) = ffDRPRecordGain g f := by
    rw [ff_drp_protected_rounds_energy p g h,ff_drp_calibrated_source_energy p g h f hf,
        ← left_distrib,hab,mul_one]

theorem ff_drp_actual_exclusive_shell_lr (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : F) (hab : a*a+b*b = 𝟙)
    (ha : 𝟘 < a) (hb : 𝟘 < b) (n : TreeN) (c : Bool) :
    let x := W p g f (X p g f a b) (ord+n)
    let cut := ffDRPRegisterCut g c
    let t := if c then b else a
    let e := ((𝟙+𝟙)*(𝟙 + -t))*ffDRPRecordGain g f
    (∀ y : H p, P p cut y = y → E p y = E p x → e ≤ E p (D p x y)) ∧
    ∃ y : H p, P p cut y = y ∧ E p y = E p x ∧ E p (D p x y) = e := by
    let x := W p g f (X p g f a b) (ord+n)
    have hx : E p x = ffDRPRecordGain g f := source_shell_energy p g h f hf a b hab (ord+n)
    obtain ⟨hl,hr⟩ := ff_drp_register_projection_calibrated_source p g h f hf a b n
    change P p (ffDRPRegisterCut g false) x = W p g f (X p g f a 𝟘) (ord+n) at hl
    change P p (ffDRPRegisterCut g true) x = W p g f (X p g f 𝟘 b) (ord+n) at hr
    have work (cut : OmegaHaarAnchorIndex) (t : F) (hp : 𝟘 < t) (y : H p)
        (hy : P p cut y = y) (he : E p y = E p x) (ht : P p cut x = S p t y) :
        (∀ z : H p, P p cut z = z → E p z = E p x →
          ((𝟙+𝟙)*(𝟙 + -t))*ffDRPRecordGain g f ≤ E p (D p x z)) ∧
        ∃ z : H p, P p cut z = z ∧ E p z = E p x ∧
          E p (D p x z) = ((𝟙+𝟙)*(𝟙 + -t))*ffDRPRecordGain g f := by
        rw [← hx]
        have ht' : E p (P p cut x) = (t*t)*E p x := by
            rw [ht,omegaHaarCompletion_energy_scale,he]
        exact ⟨fun z hz hE => ff_drp_exclusive_distance_lower p cut x z t hp hz hE.symm ht',
          ⟨y,hy,he,ff_drp_exclusive_distance_attained p cut x y t hp hy he.symm ht⟩⟩
    cases c with
    | false =>
        let y := W p g f (X p g f 𝟙 𝟘) (ord+n)
        have hy : P p (ffDRPRegisterCut g false) y = y :=
            (ff_drp_register_projection_calibrated_source p g h f hf 𝟙 𝟘 n).1
        have hE : E p y = E p x := by
            rw [hx]
            exact source_shell_energy p g h f hf 𝟙 𝟘 (by rw [mul_one,mul_zero,add_zero]) (ord+n)
        have hs : P p (ffDRPRegisterCut g false) x = S p a y := by
            rw [hl,left_axis_scale p g h f hf,ff_drp_record_rounds_scale_from_adjoint]
        exact work _ a ha y hy hE hs
    | true =>
        let y := W p g f (X p g f 𝟘 𝟙) (ord+n)
        have hy : P p (ffDRPRegisterCut g true) y = y :=
            (ff_drp_register_projection_calibrated_source p g h f hf 𝟘 𝟙 n).2
        have hE : E p y = E p x := by
            rw [hx]
            exact source_shell_energy p g h f hf 𝟘 𝟙 (by rw [mul_one,mul_zero,zero_add]) (ord+n)
        have hs : P p (ffDRPRegisterCut g true) x = S p b y := by
            rw [hr,right_axis_scale p g h f hf,ff_drp_record_rounds_scale_from_adjoint]
        exact work _ b hb y hy hE hs

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_exclusive_distance_defect
#print axioms LocalStar.Rootless.ff_drp_exclusive_distance_lower
#print axioms LocalStar.Rootless.ff_drp_exclusive_distance_attained
#print axioms LocalStar.Rootless.ff_drp_record_rounds_scale_from_adjoint
#print axioms LocalStar.Rootless.ff_drp_actual_exclusive_shell_lr
