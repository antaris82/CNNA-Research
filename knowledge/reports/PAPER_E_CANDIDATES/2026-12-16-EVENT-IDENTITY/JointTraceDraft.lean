import LocalStar.PathInformation
import Phase3_0189.GenesisDRPExclusiveRecord

namespace LocalStar.EventTraceDraft

open ListOps

variable {O K : Type}

def compatible (fits : O → K → Prop) : Word O → K → Prop
  | [], _ => True
  | o :: w, k => fits o k ∧ compatible fits w k

theorem compatible_app (fits : O → K → Prop) (u v : Word O) (k : K) :
    compatible fits (appL u v) k ↔ compatible fits u k ∧ compatible fits v k := by
  induction u with
  | nil =>
    change compatible fits v k ↔ True ∧ compatible fits v k
    exact ⟨fun h => ⟨True.intro, h⟩, fun h => h.2⟩
  | cons o u ih =>
    change (fits o k ∧ compatible fits (appL u v) k) ↔
      (fits o k ∧ compatible fits u k) ∧ compatible fits v k
    constructor
    · intro h
      have hh := ih.mp h.2
      exact ⟨⟨h.1, hh.1⟩, hh.2⟩
    · intro h
      exact ⟨h.1.1, ih.mpr ⟨h.1.2, h.2⟩⟩

theorem signature_cons_congr (fits : O → K → Prop) (o : O) {u v : Word O}
    (h : compatible fits u = compatible fits v) :
    compatible fits (o :: u) = compatible fits (o :: v) := by
  funext k
  change (fits o k ∧ compatible fits u k) = (fits o k ∧ compatible fits v k)
  rw [h]

abbrev TraceClass (fits : O → K → Prop) := Info.FiberQ (compatible fits)

def extendClass (fits : O → K → Prop) (o : O) : TraceClass fits → TraceClass fits :=
  Quot.lift (fun w => Info.FiberQ.mk (compatible fits) (o :: w))
    (fun _ _ h => Info.FiberQ.sound (signature_cons_congr fits o h))

theorem extendClass_mk (fits : O → K → Prop) (o : O) (w : Word O) :
    extendClass fits o (Info.FiberQ.mk (compatible fits) w) =
      Info.FiberQ.mk (compatible fits) (o :: w) := rfl

theorem conflict_persistent (fits : O → K → Prop) (u v : Word O)
    (h : ¬ ∃ k, compatible fits v k) : ¬ ∃ k, compatible fits (appL u v) k := by
  intro he
  obtain ⟨k, hk⟩ := he
  exact h ⟨k, ((compatible_app fits u v k).mp hk).2⟩

def uniqueCompatible (fits : O → K → Prop) (w : Word O) : Prop :=
  ∃ k, compatible fits w k ∧ ∀ j, compatible fits w j → j = k

theorem continuation_label_eq (fits : O → K → Prop) (u v : Word O) (k j : K)
    (huniq : ∀ i, compatible fits v i → i = k)
    (hj : compatible fits (appL u v) j) : j = k :=
  huniq j ((compatible_app fits u v j).mp hj).2

theorem unique_persistent_if_compatible (fits : O → K → Prop) (u v : Word O)
    (h : uniqueCompatible fits v) (he : ∃ k, compatible fits (appL u v) k) :
    uniqueCompatible fits (appL u v) := by
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨j, hj⟩ := he
  exact ⟨j, hj, fun i hi => (continuation_label_eq fits u v k i hk hi).trans
    (continuation_label_eq fits u v k j hk hj).symm⟩

theorem depth_does_not_determine_signature {a b : O} (hab : a ≠ b) :
    ¬ Info.Factors (Word.pathSum (α := O)) (compatible (fun o k : O => o = k)) := by
  intro h
  have hs := h [a] [b] (show Word.pathSum [a] = Word.pathSum [b] from rfl)
  have he := congrArg (fun p : O → Prop => p a) hs
  have ha : compatible (fun o k : O => o = k) [a] a := ⟨rfl, True.intro⟩
  have hb : compatible (fun o k : O => o = k) [b] a := Eq.mp he ha
  exact hab hb.1.symm

inductive ThreeTest : Type where
  | a | b | c

def omitFits (o k : ThreeTest) : Prop := o ≠ k

theorem pairwise_compatible_not_joint :
    (∃ k, compatible omitFits [.a, .b] k) ∧
    (∃ k, compatible omitFits [.a, .c] k) ∧
    (∃ k, compatible omitFits [.b, .c] k) ∧
    ¬ (∃ k, compatible omitFits [.a, .b, .c] k) := by
  refine ⟨⟨.c, ?_⟩, ⟨.b, ?_⟩, ⟨.a, ?_⟩, ?_⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h), True.intro⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h), True.intro⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h), True.intro⟩
  · intro he
    obtain ⟨k, hk⟩ := he
    cases k with
    | a => exact hk.1 rfl
    | b => exact hk.2.1 rfl
    | c => exact hk.2.2.1 rfl

open CSR CRing TField TreeR
open LocalStar.Rootless

local notation "F" => TreeR QStar

def laneFits (o : Bool × F) (k : Bool) : Prop := o.1 = k ∨ o.2 = 𝟘

theorem lane_false_iff (l r : F) :
    compatible laneFits [(false, l), (true, r)] false ↔ r = 𝟘 := by
  constructor
  · intro h
    cases h.2.1 with
    | inl he => nomatch he
    | inr hz => exact hz
  · intro h
    exact ⟨Or.inl rfl, Or.inr h, True.intro⟩

theorem lane_true_iff (l r : F) :
    compatible laneFits [(false, l), (true, r)] true ↔ l = 𝟘 := by
  constructor
  · intro h
    cases h.1 with
    | inl he => nomatch he
    | inr hz => exact hz
  · intro h
    exact ⟨Or.inr h, Or.inl rfl, True.intro⟩

theorem both_nonzero_no_common_lane (l r : F) (hl : l ≠ 𝟘) (hr : r ≠ 𝟘) :
    ¬ ∃ k, compatible laneFits [(false, l), (true, r)] k := by
  intro he
  obtain ⟨k, hk⟩ := he
  cases k with
  | false => exact hr ((lane_false_iff l r).mp hk)
  | true => exact hl ((lane_true_iff l r).mp hk)

theorem unique_lane_iff (l r : F) :
    uniqueCompatible laneFits [(false, l), (true, r)] ↔
      (l ≠ 𝟘 ∧ r = 𝟘) ∨ (r ≠ 𝟘 ∧ l = 𝟘) := by
  constructor
  · intro h
    obtain ⟨k, hk, hu⟩ := h
    cases k with
    | false =>
      refine Or.inl ⟨?_, (lane_false_iff l r).mp hk⟩
      intro hz
      have he := hu true ((lane_true_iff l r).mpr hz)
      cases he
    | true =>
      refine Or.inr ⟨?_, (lane_true_iff l r).mp hk⟩
      intro hz
      have he := hu false ((lane_false_iff l r).mpr hz)
      cases he
  · intro h
    cases h with
    | inl h =>
      refine ⟨false, (lane_false_iff l r).mpr h.2, ?_⟩
      intro k hk
      cases k with
      | false => rfl
      | true => exact False.elim (h.1 ((lane_true_iff l r).mp hk))
    | inr h =>
      refine ⟨true, (lane_true_iff l r).mpr h.2, ?_⟩
      intro k hk
      cases k with
      | false => exact False.elim (h.1 ((lane_false_iff l r).mp hk))
      | true => rfl

theorem actual_drp_no_common_lane (p : OmegaNode TreeN.zero) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (f : TreeN) (hf : TreeN.PathLE g.arity f)
    (hg : ffDRPRecordGain g f ≠ 𝟘) (a b : F) (ha : a ≠ 𝟘) (hb : b ≠ 𝟘)
    (n : TreeN) :
    ¬ ∃ k, compatible laneFits
      [(false, ffDRPRecordE p g f a b n false), (true, ffDRPRecordE p g f a b n true)] k := by
  have hboth := ff_drp_calibrated_both_permanent p g h f hf hg a b ha hb n
  exact both_nonzero_no_common_lane _ _ hboth.1 hboth.2.1

def initialLedger (p : OmegaNode TreeN.zero) (g : FFLateralSite) (ab : F × F) :=
  (omegaHaarCompletion_energy p (ffDRPSourceOnly p g TreeN.one ab.1 ab.2),
    fun lane : Bool => omegaHaarCompletion_reminimize p (ffDRPRegisterCut g lane)
      (ffDRPSourceOnly p g TreeN.one ab.1 ab.2))

def laterSignature (p : OmegaNode TreeN.zero) (g : FFLateralSite) (n : TreeN)
    (ab : F × F) : Bool → Prop :=
  compatible laneFits [(false, ffDRPRecordE p g TreeN.one ab.1 ab.2 n false),
    (true, ffDRPRecordE p g TreeN.one ab.1 ab.2 n true)]

def initial_ledger_collision (p : OmegaNode TreeN.zero) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (n : TreeN) :
    Info.Collision (initialLedger p g) (laterSignature p g n) := by
  have hw := ff_drp_same_source_energy_two_records p g h n
  refine ⟨(𝟙, 𝟘), (ffDRPExclusiveA, ffDRPExclusiveB), ?_, ?_⟩
  · apply Prod.ext
    · exact hw.1.symm
    · funext lane
      change omegaHaarCompletion_reminimize p (ffDRPRegisterCut g lane)
        (ffDRPSourceOnly p g TreeN.one 𝟙 𝟘) =
        omegaHaarCompletion_reminimize p (ffDRPRegisterCut g lane)
          (ffDRPSourceOnly p g TreeN.one ffDRPExclusiveA ffDRPExclusiveB)
      rw [ff_drp_source_initial_register_dark p g h TreeN.one 𝟙 𝟘 lane,
        ff_drp_source_initial_register_dark p g h TreeN.one ffDRPExclusiveA ffDRPExclusiveB lane]
  · intro hs
    have he := congrArg (fun sig : Bool → Prop => sig false) hs
    have hp : laterSignature p g n (𝟙, 𝟘) false :=
      (lane_false_iff _ _).mpr hw.2.2.1
    have hm : laterSignature p g n (ffDRPExclusiveA, ffDRPExclusiveB) false := Eq.mp he hp
    exact hw.2.2.2.2.1 ((lane_false_iff _ _).mp hm)

theorem initial_ledger_no_factor (p : OmegaNode TreeN.zero) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (n : TreeN) :
    ¬ Info.Factors (initialLedger p g) (laterSignature p g n) :=
  (initial_ledger_collision p g h n).not_factors

end LocalStar.EventTraceDraft
