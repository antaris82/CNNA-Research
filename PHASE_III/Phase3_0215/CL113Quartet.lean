import Phase3_0215.CL113Metric
-- CL-113 (claim 544f92715d2d47be9fdd55112f6c1260): accepted candidate file candidates/CL-113/544f92715d2d47be9fdd55112f6c1260/CL113Quartet.lean, body verbatim; integrated as native module Phase3_0215.CL113Quartet; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

set_option maxHeartbeats 3000000
local notation "V" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "two" => ((𝟙 : QStar) + 𝟙)
local instance : DecidableEq QStar := decEqK

structure GF113Bits where
    a : Bool
    b : Bool
    c : Bool
    d : Bool

def gf113Bits (e : E) (a b c d : V) : GF113Bits :=
    ⟨gf113Bit e a,gf113Bit e b,gf113Bit e c,gf113Bit e d⟩

def gf113AB (p : GF113Bits) : Bool := (p.a == p.b) && (p.c == p.d) && !(p.a == p.c)
def gf113AC (p : GF113Bits) : Bool := gf113AB ⟨p.a,p.c,p.b,p.d⟩
def gf113AD (p : GF113Bits) : Bool := gf113AB ⟨p.a,p.d,p.b,p.c⟩

def gf113CAB (p : GF113Bits) : QStar :=
    gf113Mismatch p.a p.b + gf113Mismatch p.c p.d
def gf113CAC (p : GF113Bits) : QStar :=
    gf113Mismatch p.a p.c + gf113Mismatch p.b p.d
def gf113CAD (p : GF113Bits) : QStar :=
    gf113Mismatch p.a p.d + gf113Mismatch p.b p.c

def gf113Penalty (k : Bool) : QStar := if k then two else 𝟘

theorem gf113_cut_codes (x : GF113Bits) :
    gf113CAB x + gf113Penalty (gf113AB x) = gf113CAC x + gf113Penalty (gf113AC x) ∧
    gf113CAB x + gf113Penalty (gf113AB x) = gf113CAD x + gf113Penalty (gf113AD x) := by
    obtain ⟨a,b,c,d⟩ := x
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

def gf113Incl (x y : GF113Bits) : Prop :=
    (x.a = true → y.a = true) ∧ (x.b = true → y.b = true) ∧
    (x.c = true → y.c = true) ∧ (x.d = true → y.d = true)

def gf113Disj (x y : GF113Bits) : Prop :=
    (x.a = true → y.a ≠ true) ∧ (x.b = true → y.b ≠ true) ∧
    (x.c = true → y.c ≠ true) ∧ (x.d = true → y.d ≠ true)

local instance (x y : GF113Bits) : Decidable (gf113Incl x y) := by
    unfold gf113Incl
    infer_instance

local instance (x y : GF113Bits) : Decidable (gf113Disj x y) := by
    unfold gf113Disj
    infer_instance

theorem gf113_incompatible_tags (x y : GF113Bits) :
    (gf113Incl x y ∨ gf113Incl y x ∨ gf113Disj x y) →
    (gf113AB x = true → gf113AC y = false ∧ gf113AD y = false) ∧
      (gf113AC x = true → gf113AD y = false) := by
    obtain ⟨a,b,c,d⟩ := x
    obtain ⟨p,q,r,s⟩ := y
    cases a <;> cases b <;> cases c <;> cases d <;>
      cases p <;> cases q <;> cases r <;> cases s <;> decide +kernel

theorem gf113_actual_cut_compatible (e f : E) (a b c d : V) :
    let x := gf113Bits e a b c d
    let y := gf113Bits f a b c d
    gf113Incl x y ∨ gf113Incl y x ∨ gf113Disj x y := by
    dsimp only
    cases gf113_cones_laminar (gf113Far e) (gf113Far f) with
    | inl h =>
      have hh (x : V) (hx : gf113Bit e x = true) : gf113Bit f x = true :=
        (gf113_bit_true f x).mpr (h x ((gf113_bit_true e x).mp hx))
      exact Or.inl ⟨hh a,hh b,hh c,hh d⟩
    | inr h =>
      cases h with
      | inl h =>
        have hh (x : V) (hx : gf113Bit f x = true) : gf113Bit e x = true :=
          (gf113_bit_true e x).mpr (h x ((gf113_bit_true f x).mp hx))
        exact Or.inr (Or.inl ⟨hh a,hh b,hh c,hh d⟩)
      | inr h =>
        have hh (x : V) (hx : gf113Bit e x = true) : gf113Bit f x ≠ true :=
          fun hf => h x ((gf113_bit_true e x).mp hx) ((gf113_bit_true f x).mp hf)
        exact Or.inr (Or.inr ⟨hh a,hh b,hh c,hh d⟩)

theorem gf113_find_tag (L : List E) (p : E → Bool) :
    (∃ f, InL f L ∧ p f = true) ∨ (∀ f, InL f L → p f = false) := by
    induction L with
    | nil => exact Or.inr (fun _ h => h.elim)
    | cons f L ih =>
      cases hf : p f with
      | true => exact Or.inl ⟨f,Or.inl rfl,hf⟩
      | false =>
        cases ih with
        | inl h => obtain ⟨g,hg,hp⟩ := h; exact Or.inl ⟨g,Or.inr hg,hp⟩
        | inr h =>
          apply Or.inr
          intro g hg
          cases hg with
          | inl e => exact e.symm ▸ hf
          | inr he => exact h g he

theorem gf113_penalty_nonnegative (b : Bool) : 𝟘 ≤ gf113Penalty b := by
    cases b
    · exact TOField.le_refl _
    · change 𝟘 ≤ (𝟙+𝟙 : QStar)
      have h := TOField.add_le_add (TOField.le_of_lt (TOField.zero_lt_one (K := QStar)))
        (TOField.le_of_lt (TOField.zero_lt_one (K := QStar)))
      rwa [zero_add] at h

theorem gf113_max_ledger (A B C α β γ : QStar)
    (ha : 𝟘 ≤ α) (hb : 𝟘 ≤ β) (hc : 𝟘 ≤ γ)
    (hab : A+α = B+β) (hac : A+α = C+γ)
    (h : (β = 𝟘 ∧ γ = 𝟘) ∨ (α = 𝟘 ∧ γ = 𝟘) ∨ (α = 𝟘 ∧ β = 𝟘)) :
    (A ≤ B ∧ B = C) ∨ (B ≤ A ∧ A = C) ∨ (C ≤ A ∧ A = B) := by
    have hbc := hab.symm.trans hac
    have a1 := TOField.add_le_add (TOField.le_refl A) ha
    have b1 := TOField.add_le_add (TOField.le_refl B) hb
    have c1 := TOField.add_le_add (TOField.le_refl C) hc
    rw [add_zero] at a1 b1 c1
    rcases h with h | h | h
    · rw [h.1,h.2,add_zero,add_zero] at hbc
      rw [hab,h.1,add_zero] at a1
      exact Or.inl ⟨a1,hbc⟩
    · rw [h.1,h.2,add_zero,add_zero] at hac
      rw [← hab,h.1,add_zero] at b1
      exact Or.inr (Or.inl ⟨b1,hac⟩)
    · rw [h.1,h.2,add_zero,add_zero] at hab
      rw [← hac,h.1,add_zero] at c1
      exact Or.inr (Or.inr ⟨c1,hab⟩)

theorem gf113_quartet_on_hull (a b c d : V) (F : List E) (w : E → QStar)
    (hw : ∀ f, InL f F → 𝟘 ≤ w f) :
    let s (g : GF113Bits → QStar) := sumL F (fun f => w f * g (gf113Bits f a b c d))
    let A := s gf113CAB
    let B := s gf113CAC
    let C := s gf113CAD
    (A ≤ B ∧ B = C) ∨ (B ≤ A ∧ A = C) ∨ (C ≤ A ∧ A = B) := by
    let x := fun f => gf113Bits f a b c d
    let s := fun g : GF113Bits → QStar => sumL F (fun f => w f * g (x f))
    let A := s gf113CAB
    let B := s gf113CAC
    let C := s gf113CAD
    let p := fun g : GF113Bits → Bool => s (fun z => gf113Penalty (g z))
    change (A ≤ B ∧ B = C) ∨ (B ≤ A ∧ A = C) ∨ (C ≤ A ∧ A = B)
    have hpos (g : GF113Bits → Bool) : 𝟘 ≤ p g :=
      sumL_nonneg (fun f hf => TOField.mul_nonneg (hw f hf) (gf113_penalty_nonnegative (g (x f))))
    have hzero (g : GF113Bits → Bool) (hg : ∀ f, InL f F → g (x f) = false) : p g = 𝟘 := by
      apply sumL_eq_zero
      intro f hf
      change w f * gf113Penalty (g (x f)) = 𝟘
      rw [hg f hf]
      change w f * 𝟘 = 𝟘
      exact mul_zero _
    have hAB : A+p gf113AB = B+p gf113AC := by
      change sumL F _ + sumL F _ = sumL F _ + sumL F _
      rw [← sumL_add,← sumL_add]
      apply sumL_congr
      intro f _
      rw [← left_distrib,← left_distrib,(gf113_cut_codes (x f)).1]
    have hAC : A+p gf113AB = C+p gf113AD := by
      change sumL F _ + sumL F _ = sumL F _ + sumL F _
      rw [← sumL_add,← sumL_add]
      apply sumL_congr
      intro f _
      rw [← left_distrib,← left_distrib,(gf113_cut_codes (x f)).2]
    apply gf113_max_ledger A B C (p gf113AB) (p gf113AC) (p gf113AD)
      (hpos _) (hpos _) (hpos _) hAB hAC
    cases gf113_find_tag F (fun f => gf113AB (x f)) with
    | inl h =>
      obtain ⟨e,he,hab⟩ := h
      exact Or.inl ⟨hzero _ (fun f _ =>
          ((gf113_incompatible_tags (x e) (x f) (gf113_actual_cut_compatible e f a b c d)).1 hab).1),
        hzero _ (fun f _ =>
          ((gf113_incompatible_tags (x e) (x f) (gf113_actual_cut_compatible e f a b c d)).1 hab).2)⟩
    | inr hab =>
      cases gf113_find_tag F (fun f => gf113AC (x f)) with
      | inl h =>
        obtain ⟨e,he,hac⟩ := h
        exact Or.inr (Or.inl ⟨hzero _ hab,hzero _ (fun f _ =>
          (gf113_incompatible_tags (x e) (x f) (gf113_actual_cut_compatible e f a b c d)).2 hac)⟩)
      | inr hac => exact Or.inr (Or.inr ⟨hzero _ hab,hzero _ hac⟩)

theorem gf113_pair_in_anchor_hull (o x y : V) (B : List V) (hx : InL x B) (hy : InL y B)
    (f : E) (hf : InL f (omegaComputedPairHullEdges x y)) :
    InL f (omegaComputedTerminalHullEdges o B) := by
    have hxy := (gf113_separation_bits f x y).mp ((omegaComputedPairHullEdges_mem_iff x y f).mp hf)
    by_cases h : gf113Bit f o = gf113Bit f x
    · exact (omegaComputedTerminalHullEdges_mem_iff_anchor o B f).mpr
          ⟨y,hy,(gf113_separation_bits f o y).mpr (h ▸ hxy)⟩
    · exact (omegaComputedTerminalHullEdges_mem_iff_anchor o B f).mpr
          ⟨x,hx,(gf113_separation_bits f o x).mpr h⟩

theorem gf113_weighted_four_point (o a b c d : V) (e : E) (r : QStar) (hr : 𝟘 < r) :
    let dist := gf113Distance o e r
    let A := dist a b + dist c d
    let B := dist a c + dist b d
    let C := dist a d + dist b c
    (A ≤ B ∧ B = C) ∨ (B ≤ A ∧ A = C) ∨ (C ≤ A ∧ A = B) := by
    let L := [a,b,c,d]
    let F := omegaComputedTerminalHullEdges o L
    let w := gf113Length e r
    let s := fun g : GF113Bits → QStar => sumL F (fun f => w f * g (gf113Bits f a b c d))
    have hpair (x y : V) (hx : InL x L) (hy : InL y L) :
        gf113Distance o e r x y = sumL F
            (fun f => w f * gf113Mismatch (gf113Bit f x) (gf113Bit f y)) :=
        gf113_pairing_on_hull o x y e r F (omegaComputedTerminalHullEdges_nodup o L)
            (fun f hf => gf113_pair_in_anchor_hull o x y L hx hy f hf)
    have ha : InL a L := Or.inl rfl
    have hb : InL b L := Or.inr (Or.inl rfl)
    have hc : InL c L := Or.inr (Or.inr (Or.inl rfl))
    have hd : InL d L := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have hAB : gf113Distance o e r a b + gf113Distance o e r c d = s gf113CAB := by
      rw [hpair a b ha hb,hpair c d hc hd,← sumL_add]
      apply sumL_congr
      intro f _
      exact (left_distrib _ _ _).symm
    have hAC : gf113Distance o e r a c + gf113Distance o e r b d = s gf113CAC := by
      rw [hpair a c ha hc,hpair b d hb hd,← sumL_add]
      apply sumL_congr
      intro f _
      exact (left_distrib _ _ _).symm
    have hAD : gf113Distance o e r a d + gf113Distance o e r b c = s gf113CAD := by
      rw [hpair a d ha hd,hpair b c hb hc,← sumL_add]
      apply sumL_congr
      intro f _
      exact (left_distrib _ _ _).symm
    dsimp only
    rw [hAB,hAC,hAD]
    exact gf113_quartet_on_hull a b c d F w (fun f _ => TOField.le_of_lt (gf113_length_positive e f r hr))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.gf113_cut_codes
#print axioms LocalStar.Rootless.gf113_incompatible_tags
#print axioms LocalStar.Rootless.gf113_actual_cut_compatible
#print axioms LocalStar.Rootless.gf113_quartet_on_hull
#print axioms LocalStar.Rootless.gf113_weighted_four_point
