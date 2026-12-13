import Phase3_0200.FoilEnergyNative
import Phase3_0198.GenesisDRPRecordLogic

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "F" => TreeR QStar

theorem ff_foil_tap_zero_eq_zero (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    ffFoilEnergyTap p b c TreeN.zero x y = 𝟘 ↔ x = 𝟘 := by
  rw [ff_foil_energy_tap_zero]
  constructor
  · intro h
    exact TreeR.eq_of_not_not_eq (fun hx => TreeR.mul_ne_zero' hx hx h)
  · intro h
    rw [h,zero_mul]

theorem ff_foil_tap_zero_positive (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    𝟘 < ffFoilEnergyTap p b c TreeN.zero x y ↔ TreeR.RApart x 𝟘 := by
  rw [ff_foil_energy_tap_zero]
  constructor
  · intro h
    exact TreeR.apart_of_apart_mul_left (Or.inr h)
  · intro h
    cases h with
    | inl hn =>
      have hp : (𝟘 : F) < -x := by
        change TreeR.RPos (𝟘 + -x) at hn
        rw [zero_add] at hn
        exact (TreeR.pos_iff (-x)).2 hn
      rw [← CRing.neg_mul_neg x x]
      exact TreeR.mul_pos hp hp
    | inr hp => exact TreeR.mul_pos hp hp

theorem ff_foil_tap_zero_lpo (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    (∀ x y : F, ffFoilEnergyTap p b c TreeN.zero x y = 𝟘 ∨
      𝟘 < ffFoilEnergyTap p b c TreeN.zero x y) ↔ TreeR.LPO := by
  apply Iff.trans _ (TreeR.zeroOrApart_iff_lpo (K := QStar))
  constructor
  · intro h x
    exact Or.elim (h x 𝟘) (fun hz => Or.inl ((ff_foil_tap_zero_eq_zero p b c x 𝟘).mp hz))
      (fun hp => Or.inr ((ff_foil_tap_zero_positive p b c x 𝟘).mp hp))
  · intro h x y
    exact Or.elim (h x) (fun hz => Or.inl ((ff_foil_tap_zero_eq_zero p b c x y).mpr hz))
      (fun hp => Or.inr ((ff_foil_tap_zero_positive p b c x y).mpr hp))

theorem ff_foil_tap_record_predicates (p : N) (b : TreeN) (c : Child (r248Arity b))
    (g : FFLateralSite) (h : g.arity = TreeN.zero) (n : TreeN) (x y : F) :
    (ffFoilEnergyTap p b c TreeN.zero x y = 𝟘 ↔ ffDRPLogicalRecord p g n x = 𝟘) ∧
    (𝟘 < ffFoilEnergyTap p b c TreeN.zero x y ↔ 𝟘 < ffDRPLogicalRecord p g n x) :=
  ⟨(ff_foil_tap_zero_eq_zero p b c x y).trans (ff_logic_record_zero_iff p g h n x).symm,
    (ff_foil_tap_zero_positive p b c x y).trans (ff_logic_record_positive_iff p g h n x).symm⟩

theorem ff_foil_tap_record_decision_equiv (p : N) (b : TreeN) (c : Child (r248Arity b))
    (g : FFLateralSite) (h : g.arity = TreeN.zero) (n : TreeN) :
    (∀ x y : F, ffFoilEnergyTap p b c TreeN.zero x y = 𝟘 ∨
      𝟘 < ffFoilEnergyTap p b c TreeN.zero x y) ↔
    (∀ x : F, ffDRPLogicalRecord p g n x = 𝟘 ∨ 𝟘 < ffDRPLogicalRecord p g n x) :=
  (ff_foil_tap_zero_lpo p b c).trans (ff_logic_record_lpo p g h n).symm

theorem ff_foil_tap_no_finite_dark_certificate (p : N) (b : TreeN) (c : Child (r248Arity b))
    (k : TreeN) (read : (TreeN → QStar) → Bool)
    (hpref : ∀ s, (∀ i, TreeN.PathLE i k → s i = 𝟘) → read s = read (fun _ => 𝟘))
    (correct : ∀ t, read (TreeR.markovSeq (K := QStar) t) = true ↔
      𝟘 < ffFoilEnergyTap p b c TreeN.zero (TreeR.markovReal QStar t) 𝟘) : False := by
  let late := ffLogicSingleHit (TreeN.succ k)
  let none : TreeN → Bool := fun _ => false
  have hz : ∀ i, TreeN.PathLE i k → TreeR.markovSeq (K := QStar) late i = 𝟘 := by
    intro i hi
    exact ff_logic_delayed_prefix _ _ (TreeN.lt_of_le_of_lt hi (TreeN.lt_succ_self k))
  have hp : 𝟘 < ffFoilEnergyTap p b c TreeN.zero (TreeR.markovReal QStar late) 𝟘 := by
    rw [ff_foil_tap_zero_positive,ff_logic_delayed_exact]
    exact Or.inr (TreeR.zero_lt_ofQ_eps _)
  have hr : read (TreeR.markovSeq (K := QStar) late) = read (TreeR.markovSeq (K := QStar) none) :=
    hpref _ hz
  have htrue := (correct late).mpr hp
  rw [hr] at htrue
  have hfalse := (correct none).mp htrue
  rw [TreeR.markovReal_eq_zero_of_none (fun _ => rfl),ff_foil_energy_tap_zero,zero_mul] at hfalse
  exact TreeR.lt_irrefl _ hfalse

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_tap_zero_eq_zero
#print axioms LocalStar.Rootless.ff_foil_tap_zero_positive
#print axioms LocalStar.Rootless.ff_foil_tap_zero_lpo
#print axioms LocalStar.Rootless.ff_foil_tap_record_predicates
#print axioms LocalStar.Rootless.ff_foil_tap_record_decision_equiv
#print axioms LocalStar.Rootless.ff_foil_tap_no_finite_dark_certificate
