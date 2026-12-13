import Phase3_0190.GenesisFoilSelectionNoGo
import TreeAnalysis.RayDecisionPrinciples
import Rootless_Global.G311FirstHitCertificateEquivalence
import Rootless_Global.G711HaarSectorMeasureCompatibility
import Phase3_0189.GenesisFoilSelection

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

variable {K : Type} [TOField K]

theorem ff_foil_logical_zero_apart_dense (x : TreeR K) :
    ¬ ¬ (x = 𝟘 ∨ TreeR.RApart x 𝟘) := by
  intro h
  have ha : ¬ TreeR.RApart x 𝟘 := fun hx => h (Or.inr hx)
  exact h (Or.inl (TreeR.eq_of_not_apart ha))

theorem ff_foil_logical_dne_zero_apart_iff_lpo :
    (∀ x : TreeR K, (¬ ¬ (x = 𝟘 ∨ TreeR.RApart x 𝟘)) →
      (x = 𝟘 ∨ TreeR.RApart x 𝟘)) ↔ TreeR.LPO := by
  constructor
  · intro h
    apply TreeR.lpo_of_zeroOrApart (K := K)
    intro x
    exact h x (ff_foil_logical_zero_apart_dense x)
  · intro h x _
    exact TreeR.zeroOrApart_of_lpo (K := K) h x

theorem ff_foil_logical_zero_decision_iff_wlpo :
    (∀ x : TreeR K, x = 𝟘 ∨ x ≠ 𝟘) ↔ TreeR.WLPO := by
  constructor
  · intro h p
    cases h (TreeR.markovReal K p) with
    | inl hz => exact Or.inl (TreeR.none_of_markovReal_eq_zero hz)
    | inr hn => exact Or.inr (fun hs => hn (TreeR.markovReal_eq_zero_of_none hs))
  · intro hw x
    obtain ⟨s,hs,e⟩ := TreeR.exists_regular_rep x
    subst e
    cases hw (TreeR.gapTest s) with
    | inl h => exact Or.inl (TreeR.eq_zero_of_no_gap hs h)
    | inr hn =>
      apply Or.inr
      intro hz
      apply hn
      intro n
      apply TreeR.bool_false_of_ne_true
      intro ht
      exact (TreeR.ne_of_apart (TreeR.apart_of_gap hs ht)) hz

theorem ff_foil_logical_exclusive_dense_iff (L R : Prop) :
    (¬ ¬ FFDRPExactlyOne L R) ↔ (¬ (L ∧ R) ∧ ¬ (¬ L ∧ ¬ R)) := by
  constructor
  · intro h
    constructor
    · intro hb
      apply h
      intro he
      cases he with
      | inl hl => exact hl.2 hb.2
      | inr hr => exact hr.2 hb.1
    · intro hn
      apply h
      intro he
      cases he with
      | inl hl => exact hn.1 hl.1
      | inr hr => exact hn.2 hr.1
  · intro h hn
    have hl : ¬ L := fun l => hn (Or.inl ⟨l,fun r => h.1 ⟨l,r⟩⟩)
    have hr : ¬ R := fun r => hn (Or.inr ⟨r,fun l => h.1 ⟨l,r⟩⟩)
    exact h.2 ⟨hl,hr⟩

theorem ff_foil_logical_exclusive_of_decided (L R : Prop)
    (hd : L ∨ ¬ L) (hx : ¬ ¬ FFDRPExactlyOne L R)
    (hr : ¬ ¬ R → R) : FFDRPExactlyOne L R := by
  have hh := (ff_foil_logical_exclusive_dense_iff L R).mp hx
  cases hd with
  | inl hl => exact Or.inl ⟨hl,fun r => hh.1 ⟨hl,r⟩⟩
  | inr hn => exact Or.inr ⟨hr (fun nr => hh.2 ⟨hn,nr⟩),hn⟩

theorem ff_foil_logical_preserved_both_no_exclusive (L R Ltop Rtop : Prop)
    (hl : L) (hr : R) (hL : L → Ltop) (hR : R → Rtop) :
    ¬ FFDRPExactlyOne Ltop Rtop := by
  intro h
  cases h with
  | inl h => exact h.2 (hR hr)
  | inr h => exact h.2 (hL hl)

theorem ff_foil_logical_first_hit_dense (p : TreeN → Bool) :
    ¬ ¬ Nonempty (OmegaCertifiedCut (omegaFirstHitData p)) := by
  intro hn
  have hd : ¬ ∃ n, p n = true := fun h =>
    hn ((omegaFirstHit_certificate_iff_decision p).mpr (Or.inl h))
  have hs : ∀ n, p n = false := fun n =>
    TreeR.bool_false_of_ne_true (fun ht => hd ⟨n,ht⟩)
  exact hn ((omegaFirstHit_certificate_iff_decision p).mpr (Or.inr hs))

theorem ff_foil_logical_dne_cut_iff_lpo :
    (∀ p : TreeN → Bool, (¬ ¬ Nonempty (OmegaCertifiedCut (omegaFirstHitData p))) →
      Nonempty (OmegaCertifiedCut (omegaFirstHitData p))) ↔ TreeR.LPO := by
  constructor
  · intro h
    exact omegaFirstHit_allCertificates_iff_LPO.mp
      (fun p => h p (ff_foil_logical_first_hit_dense p))
  · intro h p _
    exact omegaFirstHit_allCertificates_iff_LPO.mpr h p

local notation "F" => TreeR QStar

theorem ff_foil_logical_opposite_certificates (x y b t e d : F)
    (hx : LocalStar.SComplex.absR (x + -b) ≤ e)
    (hy : LocalStar.SComplex.absR (y + -t) ≤ d)
    (hgap : e+b+d < t) (hrev : y ≤ x) : False :=
  TreeR.not_lt_of_le hrev (ff_foil_separated_interval x y b t e d hx hy hgap)

theorem ff_foil_logical_normalized_both (l r c : F)
    (hl : l ≠ 𝟘) (hr : r ≠ 𝟘) (hc : c*(l+r) = 𝟙) :
    (c*l+c*r = 𝟙) ∧ ¬ FFDRPExactlyOne (c*l ≠ 𝟘) (c*r ≠ 𝟘) := by
  have hn : c ≠ 𝟘 := by
    intro hz
    rw [hz,zero_mul] at hc
    exact TreeR.zero_ne_one hc
  constructor
  · rw [← left_distrib,hc]
  · exact ff_foil_logical_preserved_both_no_exclusive (c*l ≠ 𝟘) (c*r ≠ 𝟘)
      (c*l ≠ 𝟘) (c*r ≠ 𝟘) (TreeR.mul_ne_zero' hn hl) (TreeR.mul_ne_zero' hn hr)
      (fun h => h) (fun h => h)

theorem ff_foil_logical_calibrated_no_dense_exclusive (p : OmegaNode TreeN.zero)
    (g : FFLateralSite) (h : g.arity = TreeN.zero) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (hg : ffDRPRecordGain g f ≠ 𝟘)
    (a b : F) (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) (n : TreeN) :
    ¬ (¬ ¬ FFDRPExactlyOne (ffDRPRecordE p g f a b n false ≠ 𝟘)
      (ffDRPRecordE p g f a b n true ≠ 𝟘)) := by
  intro hn
  exact hn (ff_drp_calibrated_both_permanent p g h f hf hg a b ha hb n).2.2.2.2

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_logical_zero_apart_dense
#print axioms LocalStar.Rootless.ff_foil_logical_dne_zero_apart_iff_lpo
#print axioms LocalStar.Rootless.ff_foil_logical_zero_decision_iff_wlpo
#print axioms LocalStar.Rootless.ff_foil_logical_exclusive_dense_iff
#print axioms LocalStar.Rootless.ff_foil_logical_exclusive_of_decided
#print axioms LocalStar.Rootless.ff_foil_logical_preserved_both_no_exclusive
#print axioms LocalStar.Rootless.ff_foil_logical_first_hit_dense
#print axioms LocalStar.Rootless.ff_foil_logical_dne_cut_iff_lpo
#print axioms LocalStar.Rootless.ff_foil_logical_opposite_certificates
#print axioms LocalStar.Rootless.ff_foil_logical_normalized_both
#print axioms LocalStar.Rootless.ff_foil_logical_calibrated_no_dense_exclusive
