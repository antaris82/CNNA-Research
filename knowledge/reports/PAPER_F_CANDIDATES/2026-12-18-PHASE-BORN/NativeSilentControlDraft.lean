import NativeSignObstructionDraft
import Phase3_0133.DarkWords
import ConsolidatedR84.SqrtTotal

open CSR CRing TField TreeR ListOps LocalStar LocalStar.Rootless
open CNNA.PaperFSignObstruction

namespace CNNA.PaperFSilentControl

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "Cut" => OmegaHaarAnchorIndex
local notation "F" => TreeR QStar

def replacement (p : N) (L : List Cut) (r : Cut) (a : H p) : H p :=
  S p (r84C_sqrtR (E p a)) (p3dotWordDarkEdge p (r :: L) p)

theorem replacement_energy (p : N) (L : List Cut) (r : Cut) (a : H p) :
    E p (replacement p L r a) = E p a := by
  rw [replacement,omegaHaarCompletion_energy_scale,
    r84C_sqrtR_square _ (omegaHaarCompletion_energy_nonneg p a),p3dotWordDarkEdge,
    p3dot_high_label_unit,mul_one]

theorem replacement_dark (p : N) (L : List Cut) (r : Cut) (a : H p) :
    P p r (replacement p L r a) = Z p := by
  have hd := (p3acc_reflection_neg_iff p r _).mp
    (p3dot_high_label_common_negative p (r :: L) r (Or.inl rfl) p)
  rw [replacement,omegaHaarCompletion_reminimize_scale,p3dotWordDarkEdge,hd,
    omegaHaarCompletion_scale_zeroVector]

theorem replacement_orthogonal (p : N) (L : List Cut) (r : Cut) (x a : H p)
    (hx : P p r x = x) : B p x (replacement p L r a) = 𝟘 := by
  rw [← hx,omegaHaarCompletion_reminimize_selfAdjoint,replacement_dark,
    omegaHaarCompletion_pair_zero_right]

theorem replacement_silent (p : N) (L : List Cut) (r : Cut) (a : H p)
    (w : TreeN → List Cut) (c : TreeN → Cut)
    (hw : ∀ n b, InL b (w n) → InL b L) (hc : ∀ n, InL (c n) L) (n : TreeN) :
    wordRead p w c n (replacement p L r a) = Z p := by
  have hd := p3dot_word_dark_edge_read p (r :: L) p (w n)
    (fun b hb => Or.inr (hw n b hb)) (c n) (Or.inr (hc n))
  rw [wordRead,replacement,r181ResponseEval_scale,omegaHaarCompletion_reminimize_scale,
    hd,omegaHaarCompletion_scale_zeroVector]

theorem matched_energy_and_history (p : N) (L : List Cut) (r : Cut) (x a : H p)
    (hx : P p r x = x) (ha : B p x a = 𝟘)
    (w : TreeN → List Cut) (c : TreeN → Cut)
    (hw : ∀ n b, InL b (w n) → InL b L) (hc : ∀ n, InL (c n) L) :
    let y := A p x (replacement p L r a)
    E p (D p x a) = E p y ∧ E p (A p x a) = E p y ∧
      ∀ ns, sample p (wordRead p w c) y ns = sample p (wordRead p w c) x ns := by
  obtain ⟨hm,hp⟩ := budget_match p x a _ ha (replacement_orthogonal p L r x a hx)
    (replacement_energy p L r a).symm
  exact ⟨hm,hp,fun ns => silent_control p _ (word_read_additive p w c) x _ ns
    (fun n _ => replacement_silent p L r a w c hw hc n)⟩

theorem finite_alphabet_obstruction (p : N) (L : List Cut) (r : Cut) (x a : H p)
    (hx : P p r x = x) (ha : B p x a = 𝟘)
    (w : TreeN → List Cut) (c : TreeN → Cut)
    (hw : ∀ n b, InL b (w n) → InL b L) (hc : ∀ n, InL (c n) L)
    (W : TreeN → List TreeN) (t : F)
    (ht : Reaches p (wordRead p w c) W (A p x (replacement p L r a)) t) :
    let y := A p x (replacement p L r a)
    E p (D p x a) = E p y ∧ E p (A p x a) = E p y ∧
    ¬ (¬ Reaches p (wordRead p w c) W (D p x a) t ∧
      ¬ Reaches p (wordRead p w c) W (A p x a) t) :=
  word_budget_matched_obstruction p w c W x a (replacement p L r a) t ha
    (replacement_orthogonal p L r x a hx) (replacement_energy p L r a).symm
    (fun _ n _ => replacement_silent p L r a w c hw hc n) ht

end CNNA.PaperFSilentControl
