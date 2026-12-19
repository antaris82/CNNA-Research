import Phase3_0152.PrimitiveWordEval
import Phase3_0154.ExteriorEdgeDecoding
import Phase3_0001.FiniteObservation
import Phase3_0201.FoilO4GlobalClock
import TreeAnalysis.ApartnessStrength

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.SuccessorSupport
open Energy FTree Ground ListOps

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "C" => r164EdgeCoord
local notation "P" => omegaHaarCompletion_reminimize
local notation "K" => omegaHaarCompletion_commutator

def Omits (e : E) (a : OmegaHaarAnchorIndex) : Prop :=
  ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (s (s a.b)) n)

theorem omits_of_label (e : E) (a : OmegaHaarAnchorIndex)
    (h : TreeN.PathLE (s (s a.b)) e.2) : Omits e a :=
  ff_every_cut_omits_large_label a e (TreeN.not_lt_of_le h)

private theorem omitted_proj (p : N) (e : E) (a : OmegaHaarAnchorIndex)
    (h : Omits e a) (x : H p) : C p (P p a x) e = 𝟘 := by
  rw [r164EdgeCoord_drop]
  exact omegaHaarCompletion_reminimize_omittedEdge_zero p a x e h

theorem omitted_reflect (p : N) (e : E) (a : OmegaHaarAnchorIndex)
    (h : Omits e a) (x : H p) :
    C p (omegaHaarCompletion_reflection p a x) e = -C p x e := by
  have hz := omitted_proj p e a h x
  unfold r164EdgeCoord at hz ⊢
  rw [omegaHaarCompletion_reflection,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_left,hz,mul_zero,zero_add]

theorem omitted_word_zero (p : N) (e : E) (xs : List OmegaHaarAnchorIndex)
    (h : ∀ a, InL a xs → Omits e a) (x : H p) (hz : C p x e = 𝟘) :
    C p (p3psWord p xs x) e = 𝟘 := by
  induction xs generalizing x with
  | nil => exact hz
  | cons a xs ih =>
      change C p (p3psWord p xs (omegaHaarCompletion_reflection p a x)) e = 𝟘
      apply ih (fun q hq => h q (Or.inr hq))
      rw [omitted_reflect p e a (h a (Or.inl rfl)),hz,neg_zero]

def selectedEdge (p : N) (b : TreeN) (c : Child (r248Arity b)) : E :=
  (omegaStep TreeN.zero p c.idx,r248Arity (s b))

def liftChild (b : TreeN) (c : Child (r248Arity b)) : Child (r248Arity (s b)) :=
  ⟨c.idx, TreeN.lt_trans c.lt (TreeN.lt_succ_self _)⟩

private theorem commutator_omitted (p : N) (e : E) (a d : OmegaHaarAnchorIndex)
    (ha : Omits e a) (hd : Omits e d) (x : H p) : C p (K p a d x) e = 𝟘 := by
  have hl := omitted_proj p e a ha (P p d x)
  have hr := omitted_proj p e d hd (P p a x)
  unfold r164EdgeCoord at hl hr ⊢
  rw [omegaHaarCompletion_commutator,omegaHaarCompletion_pair_difference_left,hl,hr,neg_zero,zero_add]

private theorem chart_detail_zero (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    C p (ffFoilAdjacentChart p b c 𝟘 𝟙) (selectedEdge p b c) = 𝟘 := by
  have hA : Omits (selectedEdge p b c) (r249Base p b) :=
    omits_of_label _ _ (TreeN.le_succ _)
  have hD : Omits (selectedEdge p b c) (r249Deep p b (s b) [c]) :=
    omits_of_label _ _ (TreeN.le_refl _)
  have hk := commutator_omitted p (selectedEdge p b c) _ _ hA hD (r249Eta p b [c])
  unfold r164EdgeCoord at hk ⊢
  rw [ffFoilAdjacentChart,omegaHaarSpectralPlane,omegaHaarSpectralComplex,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    hk,mul_zero,mul_zero,zero_mul,zero_add]

def freshRead (b : TreeN) : F :=
  ffFoilAdjacentNormalizer b * (-ofQ (ffExtraScale b (s b)))

theorem detail_read (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    C p (ffFoilAdjacentChart p b c 𝟘 𝟙)
      (omegaStep TreeN.zero p c.idx, r248Arity b) =
      freshRead b := by
  let e : E := (omegaStep TreeN.zero p c.idx,r248Arity b)
  have ha : Omits e (r249Base p b) := omits_of_label _ _ (TreeN.le_refl _)
  have hu : C p (r249Eta p b [c]) e = 𝟘 := by
    rw [← r249_eta_fixed p b [c]]
    exact omitted_proj p e _ ha _
  let j : Child (r248Arity (s b)) := ⟨r248Arity b, TreeN.lt_succ_self _⟩
  have hp := p3az_root_extra_edge p b (s b) (TreeN.le_succ _) [c] j (TreeN.lt_irrefl _)
  have hn : r249NormSq b (Word.depth [c]) = 𝟙 := by
    change (inv (r249P b)*inv (r249P b))*𝟘+𝟙 = 𝟙
    rw [mul_zero,zero_add]
  rw [hn,one_mul] at hp
  have hproj : C p (P p (r249Deep p b (s b) [c]) (r249Eta p b [c])) e = ofQ (ffExtraScale b (s b)) := hp
  have hc : C p (K p (r249Base p b) (r249Deep p b (s b) [c]) (r249Eta p b [c])) e =
      -ofQ (ffExtraScale b (s b)) := by
    unfold r164EdgeCoord at hu hproj ⊢
    rw [omegaHaarCompletion_commutator,r249_eta_fixed,
      omegaHaarAngleMode_product p _ _ _ _ (p3cy_adjacent_angle_mode p b c),
      omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,hu,
      mul_zero,zero_add,hproj]
  unfold freshRead
  unfold r164EdgeCoord at hc ⊢
  rw [ffFoilAdjacentChart,omegaHaarSpectralPlane,omegaHaarSpectralComplex,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    hc,zero_mul,zero_add,one_mul]

private theorem detail_nonzero (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    C p (ffFoilAdjacentChart p b c 𝟘 𝟙) (omegaStep TreeN.zero p c.idx,r248Arity b) ≠ 𝟘 := by
  rw [detail_read]
  unfold freshRead
  have hr : ffFoilAdjacentNormalizer b ≠ 𝟘 := by
    intro hz
    have hu := ff_foil_adjacent_normalizes b c
    rw [hz,zero_mul,zero_mul] at hu
    exact TreeR.zero_ne_one hu
  have hc : ofQ (ffExtraScale b (s b)) ≠ 𝟘 := by
    intro hz
    rw [← TreeR.ofQ_zero] at hz
    exact ff_extra_scale_ne_zero b (s b) (TreeR.ofQ_injective hz)
  have hn : -ofQ (ffExtraScale b (s b)) ≠ 𝟘 := by
    intro hz
    have he := congrArg (fun x : F => -x) hz
    rw [neg_neg,neg_zero] at he
    exact hc he
  exact TreeR.mul_ne_zero' hr hn

private theorem old_word_read (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex) (ha : ∀ a, InL a xs → TreeN.PathLE a.b (s b)) :
    C p (p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙)) (selectedEdge p b c) = 𝟘 :=
  omitted_word_zero p (selectedEdge p b c) xs (fun a h =>
    omits_of_label _ _ (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (ha a h)))) _
      (chart_detail_zero p b c)

theorem no_old_alphabet_word (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex) (ha : ∀ a, InL a xs → TreeN.PathLE a.b (s b)) :
    p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙) ≠
      ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙) := by
  intro he
  have hz := old_word_read p b c xs ha
  rw [he,ff_foil_adjacent_transport_chart] at hz
  exact detail_nonzero p (s b) (liftChild b c) hz

theorem old_alphabet_energy_error (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex) (ha : ∀ a, InL a xs → TreeN.PathLE a.b (s b)) :
    freshRead (s b) * freshRead (s b) ≤ omegaHaarCompletion_energy p
      (omegaHaarCompletion_difference p (p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙))
        (ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙))) := by
  let x := p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙)
  let y := ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙)
  let e := selectedEdge p b c
  have hx : C p x e = 𝟘 := old_word_read p b c xs ha
  have hy : C p y e = freshRead (s b) := by
    change C p (ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙)) e = _
    rw [ff_foil_adjacent_transport_chart]
    exact detail_read p (s b) (liftChild b c)
  have he : C p (omegaHaarCompletion_difference p x y) e = -freshRead (s b) := by
    unfold r164EdgeCoord at hx hy ⊢
    rw [omegaHaarCompletion_pair_difference_left,hx,hy,zero_add]
  have h := p3_edge_coord_energy_le p (omegaHaarCompletion_difference p x y) e
  rw [he, neg_mul_neg] at h
  exact h

private theorem old_or_new (b : TreeN) (xs : List OmegaHaarAnchorIndex) :
    (∀ a, InL a xs → TreeN.PathLE a.b (s b)) ∨
    (∃ a, InL a xs ∧ TreeN.PathLT (s b) a.b) := by
  induction xs with
  | nil => exact Or.inl (fun _ h => h.elim)
  | cons a xs ih =>
      cases TreeN.le_or_lt a.b (s b) with
      | inl ha =>
          cases ih with
          | inl hold =>
              refine Or.inl (fun q hq => ?_)
              cases hq with
              | inl he => exact he ▸ ha
              | inr ht => exact hold q ht
          | inr hnew =>
              obtain ⟨q,hq,hq'⟩ := hnew
              exact Or.inr ⟨q,Or.inr hq,hq'⟩
      | inr hgt => exact Or.inr ⟨a,Or.inl rfl,hgt⟩

theorem matching_word_needs_new_alphabet (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex) (he :
      p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙) =
        ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙)) :
    ∃ a, InL a xs ∧ TreeN.PathLT (s b) a.b := by
  cases old_or_new b xs with
  | inl hold => exact (no_old_alphabet_word p b c xs hold he).elim
  | inr hnew => exact hnew

end LocalStar.Rootless.SuccessorSupport
#print axioms LocalStar.Rootless.SuccessorSupport.omits_of_label
#print axioms LocalStar.Rootless.SuccessorSupport.omitted_reflect
#print axioms LocalStar.Rootless.SuccessorSupport.omitted_word_zero
#print axioms LocalStar.Rootless.SuccessorSupport.no_old_alphabet_word
#print axioms LocalStar.Rootless.SuccessorSupport.detail_read
#print axioms LocalStar.Rootless.SuccessorSupport.old_alphabet_energy_error
#print axioms LocalStar.Rootless.SuccessorSupport.matching_word_needs_new_alphabet
