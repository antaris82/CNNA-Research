import Phase3_0189.GenesisDRPRateIdentifiability

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "N" => OmegaNode o
local notation "Q" => ffDRPQuad
local notation "d" => omegaRealTwo

private theorem drp_square_nonneg (a : F) : (𝟘 : F) ≤ a*a := by
    apply (TreeR.nonneg_iff _).2
    induction a using TreeR.ind_mkR with
    | h c =>
        apply TreeR.rnonneg_mk
        exact seqNonneg_of_eventually_nonneg o (fun n _ => mul_self_nonneg (c.seq n))

private theorem drp_real_mul_nn {a b : F} (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) : 𝟘 ≤ a*b :=
    (TreeR.nonneg_iff _).2 (TreeR.rnonneg_mul ((TreeR.nonneg_iff _).1 ha) ((TreeR.nonneg_iff _).1 hb))

private theorem drp_real_add_nn {a b : F} (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) : 𝟘 ≤ a+b :=
    (TreeR.nonneg_iff _).2 (TreeR.rnonneg_add ((TreeR.nonneg_iff _).1 ha) ((TreeR.nonneg_iff _).1 hb))

private theorem drp_order_cancel {a x y : F} (hp : 𝟘 < a) (h : a*x ≤ a*y) : x ≤ y := by
    apply TreeR.le_of_not_lt
    intro hn
    exact TreeR.not_lt_of_le h (TreeR.mul_lt_mul_of_pos_left hp hn)

private theorem drp_strict_two : (𝟘 : F) < d := by
    unfold omegaRealTwo
    have hh := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
    rw [zero_add] at hh
    exact TreeR.lt_trans TreeR.zero_lt_one hh

private def x₀ : PE := PE.var o
private def x₁ : PE := PE.var (s o)
private def x₂ : PE := PE.var (s (s o))
private def x₃ : PE := PE.var (s (s (s o)))
private def x₄ : PE := PE.var (s (s (s (s o))))
private def dE : PE := PE.one + PE.one
private def qE (k l m a b : PE) : PE := k*(a*a)+l*(a*b)+m*(b*b)

private theorem dark_cross_cert :
    polyCheck (qE x₀ x₁ PE.zero x₁ (-(x₀+PE.one))) (-(x₁*x₁)) = true := by decide +kernel

theorem ff_drp_quadratic_dark_cross_zero (k l : F)
    (h : 𝟘 ≤ Q k l 𝟘 l (-(k+𝟙))) : l = 𝟘 := by
    have he : Q k l 𝟘 l (-(k+𝟙)) = -(l*l) :=
        polyCheck_sound (ρ := lookup [k,l]) dark_cross_cert
    rw [he] at h
    have hz : l*l = 𝟘 :=
        TreeR.rnonneg_antisymm ((TreeR.nonneg_iff _).1 (drp_square_nonneg l)) ((TreeR.nonneg_iff _).1 h)
    apply TreeR.eq_of_not_not_eq
    intro hn
    exact TreeR.mul_ne_zero' hn hn hz

theorem ff_drp_positive_one_dark_rigid (k l m : F) (R : F → F → F)
    (hq : ∀ a b, R a b = Q k l m a b) (hpos : ∀ a b, 𝟘 ≤ R a b)
    (hd : R 𝟘 𝟙 = 𝟘) (a b : F) : R a b = R 𝟙 𝟘 * (a*a) := by
    have hm : m = 𝟘 := by
        rw [hq,ffDRPQuad] at hd
        simp only [mul_zero,zero_add,mul_one] at hd
        exact hd
    have hh := hpos l (-(k+𝟙))
    rw [hq,hm] at hh
    have hl := ff_drp_quadratic_dark_cross_zero k l hh
    rw [hq a b,hq 𝟙 𝟘,hm,hl]
    simp only [ffDRPQuad,mul_zero,zero_mul,mul_one,add_zero]

private theorem drp_quad_swap (k l m a b : F) : Q k l m b a = Q m l k a b := by
    unfold ffDRPQuad
    rw [mul_comm b a,add_comm (k*(b*b)) (l*(a*b)),add_assoc,add_comm (k*(b*b)),
        ← add_assoc,add_comm (l*(a*b))]

theorem ff_drp_two_calibrated_rates_unique (k₀ l₀ m₀ k₁ l₁ m₁ γ : F)
    (L R : F → F → F)
    (hqL : ∀ a b, L a b = Q k₀ l₀ m₀ a b) (hqR : ∀ a b, R a b = Q k₁ l₁ m₁ a b)
    (hposL : ∀ a b, 𝟘 ≤ L a b) (hposR : ∀ a b, 𝟘 ≤ R a b)
    (hcalL : L 𝟙 𝟘 = γ ∧ L 𝟘 𝟙 = 𝟘)
    (hcalR : R 𝟙 𝟘 = 𝟘 ∧ R 𝟘 𝟙 = γ) (a b : F) :
    L a b = γ*(a*a) ∧ R a b = γ*(b*b) ∧ L a b+R a b = γ*(a*a+b*b) := by
    have hl := ff_drp_positive_one_dark_rigid k₀ l₀ m₀ L hqL hposL hcalL.2 a b
    rw [hcalL.1] at hl
    have hr := ff_drp_positive_one_dark_rigid m₁ l₁ k₁ (fun a b => R b a)
        (fun a b => (hqR b a).trans (drp_quad_swap k₁ l₁ m₁ a b))
        (fun a b => hposR b a) hcalR.1 b a
    change R a b = R 𝟘 𝟙*(b*b) at hr
    rw [hcalR.2] at hr
    refine ⟨hl,hr,?_⟩
    rw [hl,hr,left_distrib]

theorem ff_drp_quadratic_rate_candidate (γ : F) (hγ : 𝟘 ≤ γ) (a b : F) :
    𝟘 ≤ Q γ 𝟘 𝟘 a b ∧ 𝟘 ≤ Q 𝟘 𝟘 γ a b ∧
      Q γ 𝟘 𝟘 𝟙 𝟘 = γ ∧ Q γ 𝟘 𝟘 𝟘 𝟙 = 𝟘 ∧
      Q 𝟘 𝟘 γ 𝟙 𝟘 = 𝟘 ∧ Q 𝟘 𝟘 γ 𝟘 𝟙 = γ := by
    simp only [ffDRPQuad,mul_zero,zero_mul,zero_add,add_zero,mul_one]
    exact ⟨drp_real_mul_nn hγ (drp_square_nonneg a),drp_real_mul_nn hγ (drp_square_nonneg b),
        trivial,trivial,trivial,trivial⟩

private theorem drp_discriminant_cert :
    polyCheck (qE x₀ x₁ x₂ (-x₁) (dE*x₀))
      (x₀*((dE*dE)*x₀*x₂ + -(x₁*x₁))) = true := by decide +kernel

theorem ff_drp_calibration_leak_bounds_cross (k l m : F) (hk : 𝟘 < k)
    (hn : 𝟘 ≤ Q k l m (-l) (d*k)) :
    l*l ≤ (d*d)*k*m := by
    have he : Q k l m (-l) (d*k) = k*((d*d)*k*m + -(l*l)) :=
        polyCheck_sound (ρ := lookup [k,l,m]) drp_discriminant_cert
    rw [he,← mul_zero k] at hn
    apply (TreeR.nonneg_iff _).1
    exact drp_order_cancel hk hn

private theorem drp_complete_square_cert :
    polyCheck (((dE*dE)*x₀)*qE x₀ x₁ x₂ x₃ x₄)
      (((dE*x₀*x₃+x₁*x₄)*(dE*x₀*x₃+x₁*x₄)) + (((dE*dE)*x₀*x₂ + -(x₁*x₁))*(x₄*x₄))) =
      true := by decide +kernel

theorem ff_drp_positive_rate_iff_discriminant (k l m : F) (hk : 𝟘 < k) :
    (∀ a b, 𝟘 ≤ Q k l m a b) ↔ l*l ≤ (d*d)*k*m := by
    constructor
    · intro he
      exact ff_drp_calibration_leak_bounds_cross k l m hk (he _ _)
    · intro h a b
      have hp := TreeR.mul_pos (TreeR.mul_pos drp_strict_two drp_strict_two) hk
      apply drp_order_cancel hp
      rw [mul_zero]
      have he : ((d*d)*k)*Q k l m a b =
          (d*k*a+l*b)*(d*k*a+l*b) + (((d*d)*k*m + -(l*l))*(b*b)) :=
          polyCheck_sound (ρ := lookup [k,l,m,a,b]) drp_complete_square_cert
      rw [he]
      exact drp_real_add_nn (drp_square_nonneg _)
        (drp_real_mul_nn ((TreeR.nonneg_iff _).2 h) (drp_square_nonneg _))

theorem ff_drp_rate_equals_native_record_weight (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (γ : F) (k₀ l₀ m₀ k₁ l₁ m₁ : F)
    (L R : F → F → F)
    (hqL : ∀ a b, L a b = Q k₀ l₀ m₀ a b) (hqR : ∀ a b, R a b = Q k₁ l₁ m₁ a b)
    (hposL : ∀ a b, 𝟘 ≤ L a b) (hposR : ∀ a b, 𝟘 ≤ R a b)
    (hcalL : L 𝟙 𝟘 = γ ∧ L 𝟘 𝟙 = 𝟘)
    (hcalR : R 𝟙 𝟘 = 𝟘 ∧ R 𝟘 𝟙 = γ) (a b : F) (n : TreeN) :
    let G := ffDRPRecordGain g f
    G * L a b = γ * ffDRPRecordE p g f a b n false ∧
    G * R a b = γ * ffDRPRecordE p g f a b n true := by
    dsimp only
    obtain ⟨hl,hr,_⟩ := ff_drp_two_calibrated_rates_unique k₀ l₀ m₀ k₁ l₁ m₁ γ
        L R hqL hqR hposL hposR hcalL hcalR a b
    obtain ⟨he₀,he₁⟩ := ff_drp_source_calibrated_register_energy p g h f hf a b n
    change ffDRPRecordE p g f a b n false = ffDRPRecordGain g f*(a*a) at he₀
    change ffDRPRecordE p g f a b n true = ffDRPRecordGain g f*(b*b) at he₁
    rw [hl,hr,he₀,he₁,mul_left_comm (ffDRPRecordGain g f) γ,
        mul_left_comm (ffDRPRecordGain g f) γ]
    exact ⟨rfl,rfl⟩

def ffDRPWeightedSum (r : F → F → F) : List (F × F × F) → F
    | [] => 𝟘
    | (t,a,b)::xs => t*r a b + ffDRPWeightedSum r xs

private theorem drp_weighted_calibration (G γ : F) (R S : F → F → F)
    (h : ∀ a b, G*R a b = γ*S a b) (xs : List (F × F × F)) :
    G*ffDRPWeightedSum R xs = γ*ffDRPWeightedSum S xs := by
    induction xs with
    | nil => rw [ffDRPWeightedSum,ffDRPWeightedSum,mul_zero,mul_zero]
    | cons hd xs ih =>
        obtain ⟨t,a,b⟩ := hd
        rw [ffDRPWeightedSum,ffDRPWeightedSum,left_distrib,left_distrib,ih,
            mul_left_comm G t,mul_left_comm γ t,h]

theorem ff_drp_weighted_rate_equals_native_record_weight (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (γ : F) (k₀ l₀ m₀ k₁ l₁ m₁ : F)
    (L R : F → F → F)
    (hqL : ∀ a b, L a b = Q k₀ l₀ m₀ a b) (hqR : ∀ a b, R a b = Q k₁ l₁ m₁ a b)
    (hposL : ∀ a b, 𝟘 ≤ L a b) (hposR : ∀ a b, 𝟘 ≤ R a b)
    (hcalL : L 𝟙 𝟘 = γ ∧ L 𝟘 𝟙 = 𝟘)
    (hcalR : R 𝟙 𝟘 = 𝟘 ∧ R 𝟘 𝟙 = γ) (xs : List (F × F × F)) (n : TreeN) :
    let G := ffDRPRecordGain g f
    G * ffDRPWeightedSum L xs = γ * ffDRPWeightedSum (fun a b => ffDRPRecordE p g f a b n false) xs ∧
    G * ffDRPWeightedSum R xs = γ * ffDRPWeightedSum (fun a b => ffDRPRecordE p g f a b n true) xs := by
    let H := fun a b => ff_drp_rate_equals_native_record_weight p g h f hf γ k₀ l₀ m₀ k₁ l₁ m₁
        L R hqL hqR hposL hposR hcalL hcalR a b n
    exact ⟨drp_weighted_calibration _ _ _ _ (fun a b => (H a b).1) xs,
        drp_weighted_calibration _ _ _ _ (fun a b => (H a b).2) xs⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_quadratic_dark_cross_zero
#print axioms LocalStar.Rootless.ff_drp_positive_one_dark_rigid
#print axioms LocalStar.Rootless.ff_drp_two_calibrated_rates_unique
#print axioms LocalStar.Rootless.ff_drp_calibration_leak_bounds_cross
#print axioms LocalStar.Rootless.ff_drp_positive_rate_iff_discriminant
#print axioms LocalStar.Rootless.ff_drp_rate_equals_native_record_weight

#print axioms LocalStar.Rootless.ff_drp_quadratic_rate_candidate

#print axioms LocalStar.Rootless.ff_drp_weighted_rate_equals_native_record_weight
