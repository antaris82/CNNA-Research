import CutBest

open CSR CRing TField TOField LocalStar ListOps FinSum

namespace LocalStar.Rootless.AdaptiveHS

open TreeN (succ)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "R" => omegaHaarEnergyRate

set_option warningAsError true

variable {b : TreeN} {w : Word (Child (succ b))}

theorem finite_choice (d : TreeN) (P Q : Child d → Prop) (h : ∀ i, P i ∨ Q i) :
    (∀ i, P i) ∨ ∃ i, Q i := by
    induction d with
    | nil => exact Or.inl (fun c => (Child.zero_empty c).elim)
    | cons a d ih =>
        rcases h (Child.last a d) with e | e
        · rcases ih (fun i => P (Child.incl a i)) (fun i => Q (Child.incl a i))
              (fun i => h (Child.incl a i)) with u | ⟨i,hi⟩
          · left
            intro c
            cases Child.decomp a c with
            | old i hi => rw [hi]; exact u i
            | new hi => rw [hi]; exact e
          · exact Or.inr ⟨Child.incl a i, hi⟩
        · exact Or.inr ⟨Child.last a d, e⟩

theorem grow_child (h : TreeN)
    (f : (c : Child (succ b)) → OmegaCylinderDatum (succ b) (c::w))
    (hf : ∀ c, balanced h (f c)) (i : Child (succ b))
    (u : OmegaCylinderDatum (succ b) (i::w)) (hu : balanced h u)
    (hs : splits u = 𝟙 + splits (f i)) :
    ∃ t : OmegaCylinderDatum (succ b) w, balanced h t ∧
        splits t = 𝟙 + splits (.split w f) := by
    let g : (c : Child (succ b)) → OmegaCylinderDatum (succ b) (c::w) :=
        fun c => if e : c = i then e.symm ▸ u else f c
    have same : g i = u := by unfold g; rw [dite_eq_left rfl]
    have other (c : Child (succ b)) (e : c ≠ i) : g c = f c := by unfold g; rw [dite_eq_right e]
    refine ⟨.split w g, ?_, ?_⟩
    · change ∀ c, balanced h (g c)
      intro c
      by_cases e : c = i
      · rw [e, same]
        exact hu
      · rw [other c e]
        exact hf c
    · have eq (c : Child (succ b)) : splits (g c) = delta i 𝟙 c + splits (f c) := by
          by_cases e : c = i
          · rw [e, same, delta_self, hs]
          · rw [other c e, delta_ne _ e, zero_add]
      rw [splits, splits, sumC_congr eq, sumC_add, sumC_delta]

theorem grow_or_shift (h : TreeN) (t : OmegaCylinderDatum (succ b) w) (ht : balanced h t) :
    balanced (succ h) t ∨
    ∃ u : OmegaCylinderDatum (succ b) w, balanced h u ∧ splits u = 𝟙 + splits t := by
    induction t with
    | atom w a =>
        rcases ht with e | e
        · right
          refine ⟨.split w (fun c => .atom (c::w) a), ?_, ?_⟩
          · exact fun _ => Or.inr (congrArg succ e)
          · change 𝟙 + sumC (succ b) (fun _ => (𝟘 : QStar)) = 𝟙 + 𝟘
            rw [sumC_zero]
        · exact Or.inl (Or.inl e)
    | split w f ih =>
        change ∀ c, balanced h (f c) at ht
        rcases finite_choice (succ b) (fun c => balanced (succ h) (f c))
            (fun c => ∃ u : OmegaCylinderDatum (succ b) (c::w), balanced h u ∧
                splits u = 𝟙 + splits (f c)) (fun c => ih c (ht c)) with e | ⟨i,u,hu,hs⟩
        · exact Or.inl e
        · exact Or.inr (grow_child h f ht i u hu hs)

theorem disjoint_bands {h k : TreeN} (hk : TreeN.PathLT (succ h) k)
    (t : OmegaCylinderDatum (succ b) w) (ht : balanced h t) :
    ¬ balanced k t := by
    intro ht'
    induction t with
    | atom w a =>
        have hlo : TreeN.PathLE (Word.depth w) (succ h) := by
            rcases ht with e | e
            · rw [e]; exact TreeN.le_succ h
            · rw [e]; exact TreeN.le_refl _
        have hhi : TreeN.PathLE k (Word.depth w) := by
            rcases ht' with e | e
            · rw [e]; exact TreeN.le_refl _
            · rw [e]; exact TreeN.le_succ k
        exact TreeN.lt_irrefl k (TreeN.lt_of_le_of_lt (TreeN.le_trans hhi hlo) hk)
    | split w f ih =>
        let i := Child.last UnitChild.only b
        exact ih i (ht i) (ht' i)

theorem balanced_exists (d s : TreeN) :
    ∃ (t : OmegaCylinderDatum (succ d) []) (h : TreeN),
        balanced h t ∧ splits t = C s := by
    induction s with
    | nil => exact ⟨.atom [] 𝟘, TreeN.zero, Or.inl rfl, rfl⟩
    | cons a s ih =>
        obtain ⟨t,h,ht,e⟩ := ih
        rw [natCast_cons, ← e]
        rcases grow_or_shift h t ht with h' | ⟨u,hu,hs⟩
        · rcases grow_or_shift (succ h) t h' with h'' | ⟨u,hu,hs⟩
          · exact False.elim (disjoint_bands (TreeN.lt_succ_self (succ h)) t ht h'')
          · exact ⟨u, succ h, hu, hs⟩
        · exact ⟨u, h, hu, hs⟩

theorem hs_optimal (d s : TreeN) (hd : TreeN.PathLT TreeN.zero d) :
    ∃ (B : OmegaCylinderDatum (succ d) []) (h : TreeN),
        balanced h B ∧ splits B = C s ∧
        HasHSSquare (residual B) (TreeR.ofQ (factor d * p3crAdaptiveCollision B)) ∧
        ∀ T : OmegaCylinderDatum (succ d) [], splits T = C s →
            HasHSSquare (residual T) (TreeR.ofQ (factor d * p3crAdaptiveCollision T)) ∧
            TreeR.ofQ (factor d * p3crAdaptiveCollision B) ≤
                TreeR.ofQ (factor d * p3crAdaptiveCollision T) := by
    obtain ⟨B,h,hB,hcost⟩ := balanced_exists d s
    refine ⟨B, h, hB, hcost, hs_identity hd B, ?_⟩
    intro T hT
    exact ⟨hs_identity hd T, TreeR.ofQ_le_ofQ (mul_le_mul_of_nonneg_left (factor_nonneg d)
        (collision_best h B T hB (hcost.trans hT.symm)))⟩

end LocalStar.Rootless.AdaptiveHS
