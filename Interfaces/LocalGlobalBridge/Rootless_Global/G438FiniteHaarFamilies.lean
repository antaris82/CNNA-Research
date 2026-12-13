import Rootless_Global.G437CommonHaarCut

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def OmegaFamilyCrossZeroOn {α : Type} (F : List (OmegaOrientedEdge TreeN.zero))
    (U : α → OmegaNode TreeN.zero → QStar) : List α → Prop
  | [] => True
  | a::L => (∀ b, InL b L → omegaFiniteCrossEnergy TreeN.zero F (U a) (U b) = 𝟘) ∧ OmegaFamilyCrossZeroOn F U L

def OmegaFamilyJointCofinal {α : Type} (U : α → OmegaNode TreeN.zero → QStar) (L : List α) : Prop :=
  ∀ F : List (OmegaOrientedEdge TreeN.zero), ∃ G : List (OmegaOrientedEdge TreeN.zero),
    NodupL G ∧ (∀ e, InL e F → InL e G) ∧ OmegaFamilyCrossZeroOn G U L

theorem omegaFamilyCrossZeroOn_extend {α : Type} (U : α → OmegaNode TreeN.zero → QStar) (L : List α)
    (C F : List (OmegaOrientedEdge TreeN.zero)) (hC : NodupL C) (hF : NodupL F)
    (hsub : ∀ e, InL e C → InL e F)
    (hz : ∀ e, InL e F → ¬ InL e C → ∀ a, InL a L → omegaEdgeDrop TreeN.zero (U a) e = 𝟘)
    (h : OmegaFamilyCrossZeroOn C U L) : OmegaFamilyCrossZeroOn F U L := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    change (∀ b, InL b L → omegaFiniteCrossEnergy TreeN.zero F (U a) (U b) = 𝟘) ∧ OmegaFamilyCrossZeroOn F U L
    refine ⟨?_,ih (fun e he hc b hb => hz e he hc b (Or.inr hb)) h.2⟩
    intro b hb
    unfold omegaFiniteCrossEnergy
    have hzero : ∀ e, InL e F → ¬ InL e C →
        omegaEdgeDrop TreeN.zero (U a) e * omegaEdgeDrop TreeN.zero (U b) e = 𝟘 := by
      intro e he hc
      rw [hz e he hc a (Or.inl rfl),zero_mul]
    rw [← sumL_sub_carrier hC hF hsub hzero]
    exact h.1 b hb

theorem omegaFamilyJointCofinal_energy_exact {α : Type} (U : α → OmegaNode TreeN.zero → QStar)
    (E : α → QStar) (L : List α) (h : OmegaFamilyJointCofinal U L)
    (hE : ∀ a, InL a L → OmegaExactPrimitiveEnergy TreeN.zero (U a) (E a)) :
    OmegaExactPrimitiveEnergy TreeN.zero (fun x => sumL L (fun a => U a x)) (sumL L E) := by
  induction L with
  | nil =>
    change OmegaExactPrimitiveEnergy TreeN.zero (fun _ => (𝟘 : QStar)) 𝟘
    constructor
    · intro F _
      rw [omegaEnergyOn_const]
      exact TOField.le_refl _
    · intro M hM
      exact omegaEnergyBound_nonneg _ _ _ hM
  | cons a L ih =>
    have htail : OmegaFamilyJointCofinal U L := by
      intro F
      obtain ⟨G,hG,hsub,hz⟩ := h F
      exact ⟨G,hG,hsub,hz.2⟩
    have hcross : OmegaCofinalCrossZero (U a) (fun x => sumL L (fun b => U b x)) := by
      intro F
      obtain ⟨G,hG,hsub,hz⟩ := h F
      refine ⟨G,hG,hsub,?_⟩
      rw [omegaFiniteCrossEnergy_sumL_right]
      exact sumL_eq_zero hz.1
    change OmegaExactPrimitiveEnergy TreeN.zero (fun x => U a x + sumL L (fun b => U b x)) (E a + sumL L E)
    exact omegaCofinalCrossZero_energy_exact _ _ _ _ (hE a (Or.inl rfl))
      (ih htail (fun b hb => hE b (Or.inr hb))) hcross

def OmegaHaarWordsSeparated (root : OmegaNode TreeN.zero) {q : TreeN} (u v : Word (Child q)) : Prop :=
  (∀ x, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root u) x →
    ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root v) x) ∨
  (∃ t : Word (Child q), ∃ d : Child q, v = appL (d::t) u) ∨
  (∃ t : Word (Child q), ∃ d : Child q, u = appL (d::t) v)

def OmegaHaarSeparatedFamily {α : Type} {q : TreeN} (root : OmegaNode TreeN.zero)
    (w : α → Word (Child q)) : List α → Prop
  | [] => True
  | a::L => (∀ b, InL b L → OmegaHaarWordsSeparated root (w a) (w b)) ∧ OmegaHaarSeparatedFamily root w L

theorem omegaShiftedHaarMode_separated_common_cross_zero (b : TreeN) (root : OmegaNode TreeN.zero)
    (u v : Word (Child (TreeN.succ b))) (A B : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (N : TreeN)
    (hu : TreeN.PathLE (Word.depth u) N) (hv : TreeN.PathLE (Word.depth v) N)
    (hA : FinSum.sumC (TreeN.succ b) (fun c => A c.idx) = 𝟘)
    (hB : FinSum.sumC (TreeN.succ b) (fun c => B c.idx) = 𝟘)
    (hsep : OmegaHaarWordsSeparated root u v) :
    omegaFiniteCrossEnergy TreeN.zero (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) N)
      (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root u) A)
      (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root v) B) = 𝟘 := by
  cases hsep with
  | inl h => exact omegaShiftedHaarMode_disjoint_cross_zero b _ _ A B _ h
  | inr h =>
    cases h with
    | inl h =>
      obtain ⟨t,d,he⟩ := h
      subst v
      exact omegaShiftedHaarMode_nested_common_cut_cross_zero_of_depth b root u t d A B z label hl hB N hv
    | inr h =>
      obtain ⟨t,d,he⟩ := h
      subst u
      rw [omegaFiniteCrossEnergy_comm TreeN.zero _ (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (appL (d::t) v)) A)
        (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root v) B)]
      exact omegaShiftedHaarMode_nested_common_cut_cross_zero_of_depth b root v t d B A z label hl hA N hu

theorem omegaHaarFamily_common_cut_cover {α : Type} (b : TreeN) (root : OmegaNode TreeN.zero)
    (w : α → Word (Child (TreeN.succ b))) (A : α → TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (L : List α)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ N, (∀ a, InL a L → TreeN.PathLE (Word.depth (w a)) N) ∧
      ∀ a, InL a L → ∀ e, InL e F →
        omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (w a)) (A a)) e ≠ 𝟘 →
        InL e (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) N) := by
  induction L with
  | nil => exact ⟨TreeN.zero,fun _ h => h.elim,fun _ h => h.elim⟩
  | cons a L ih =>
    obtain ⟨m,hm,hcover⟩ := ih
    obtain ⟨n,hn⟩ := omegaShiftedHaarMode_common_cut_cover b root (w a) (A a) z label hl F
    let N := TreeN.maxN (TreeN.maxN (Word.depth (w a)) n) m
    have ha : TreeN.PathLE (Word.depth (w a)) N := TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_left _ _)
    have hN : TreeN.PathLE n N := TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_left _ _)
    have hM : TreeN.PathLE m N := TreeN.le_maxN_right _ _
    refine ⟨N,?_,?_⟩
    · intro x hx
      cases hx with
      | inl he => subst x; exact ha
      | inr ht => exact TreeN.le_trans (hm x ht) hM
    · intro x hx e he hz
      cases hx with
      | inl h =>
        subst x
        exact omegaSectorEdgeCut_nested _ _ _ _ _ hN e (hn e he hz)
      | inr h => exact omegaSectorEdgeCut_nested _ _ _ _ _ hM e (hcover x h e he hz)

theorem omegaHaarFamily_common_cut_cross_zero {α : Type} (b : TreeN) (root : OmegaNode TreeN.zero)
    (w : α → Word (Child (TreeN.succ b))) (A : α → TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (L : List α) (N : TreeN)
    (hsep : OmegaHaarSeparatedFamily root w L)
    (hN : ∀ a, InL a L → TreeN.PathLE (Word.depth (w a)) N)
    (hbal : ∀ a, InL a L → FinSum.sumC (TreeN.succ b) (fun c => A a c.idx) = 𝟘) :
    OmegaFamilyCrossZeroOn (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) N)
      (fun a => omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (w a)) (A a)) L := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    constructor
    · intro d hd
      exact omegaShiftedHaarMode_separated_common_cross_zero b root (w a) (w d) (A a) (A d) z label hl N
        (hN a (Or.inl rfl)) (hN d (Or.inr hd)) (hbal a (Or.inl rfl)) (hbal d (Or.inr hd)) (hsep.1 d hd)
    · exact ih hsep.2 (fun d hd => hN d (Or.inr hd)) (fun d hd => hbal d (Or.inr hd))

theorem omegaHaarFamily_joint_cofinal {α : Type} (b : TreeN) (root : OmegaNode TreeN.zero)
    (w : α → Word (Child (TreeN.succ b))) (A : α → TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (L : List α)
    (hsep : OmegaHaarSeparatedFamily root w L)
    (hbal : ∀ a, InL a L → FinSum.sumC (TreeN.succ b) (fun c => A a c.idx) = 𝟘) :
    OmegaFamilyJointCofinal (fun a => omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (w a)) (A a)) L := by
  intro F
  obtain ⟨N,hN,hcover⟩ := omegaHaarFamily_common_cut_cover b root w A z label hl L F
  let C := omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) N
  let G := FTree.dedupL (appL C F)
  have hG := FTree.nodup_dedupL (appL C F)
  have hCG : ∀ e, InL e C → InL e G := fun e he => (FTree.mem_dedupL _ e).mpr (inL_appL_left F he)
  refine ⟨G,hG,fun e he => (FTree.mem_dedupL _ e).mpr (inL_appL_right C he),?_⟩
  apply omegaFamilyCrossZeroOn_extend _ L C G (omegaSectorEdgeCut_nodup _ _ _ _) hG hCG
  · intro e he hc a ha
    have hf : InL e F := by
      cases inL_appL_cases C F ((FTree.mem_dedupL _ e).mp he) with
      | inl hh => exact (hc hh).elim
      | inr hh => exact hh
    letI : DecidableEq QStar := fun x y => LocalStar.decEqK x y
    by_cases hz : omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (w a)) (A a)) e = 𝟘
    · exact hz
    · exact (hc (hcover a ha e hf hz)).elim
  · exact omegaHaarFamily_common_cut_cross_zero b root w A z label hl L N hsep hN hbal

theorem omegaHaarFamily_energy_exact {α : Type} (b : TreeN) (root : OmegaNode TreeN.zero)
    (w : α → Word (Child (TreeN.succ (TreeN.succ b)))) (A : α → TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (L : List α)
    (hsep : OmegaHaarSeparatedFamily root w L)
    (hbal : ∀ a, InL a L → FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => A a c.idx) = 𝟘) :
    OmegaExactPrimitiveEnergy TreeN.zero
      (fun x => sumL L (fun a => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root (w a)) (A a) x))
      (sumL L (fun a => omegaBalancedAmplitudeNorm (TreeN.succ b) (A a) * (𝟙 + -inv (omegaNoteArity (TreeN.succ b))))) :=
  omegaFamilyJointCofinal_energy_exact _ _ L (omegaHaarFamily_joint_cofinal (TreeN.succ b) root w A z label hl L hsep hbal)
    (fun a _ => omegaShiftedHaarMode_exact_rational_energy b _ (A a) z label hl)

end Rootless
end LocalStar
