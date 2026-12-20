import Phase3_0229.CL227Interleave

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.Switch
open Interleave StarCompression StarResonance JoinedStar SharedTicks JoinedMean StarOverlap

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "m" => StarSampling.seven
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_rebase
local notation "Q" => r249Base
local notation "Z" => omegaHaarCompletion_zero
local notation "G" => omegaHaarCompletion_neg
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "I" => Child (r248Arity o)
local notation "J" => Child (r248Arity k)
local notation "E" => omegaHaarCompletion_energy
variable (p : N) (i : I)

def waitState (x : H p) := SharedTicks.run (W1 p i) x
def record (x : H p) (j : TreeN) := keep p i (waitState p i x j)
def after (n : TreeN) (x : H p) := Interleave.next p i (waitState p i x n)

theorem swap : W1 p i (plus p i) = minus p i ∧ W1 p i (minus p i) = plus p i := by
  have ha (x y : H p) : W1 p i (A p x y) = A p (W1 p i x) (W1 p i y) := by
    unfold W1
    rw [omegaHaarCompletion_rebase_add,turn_add,omegaHaarCompletion_rebase_add]
  have hg (x : H p) : W1 p i (G p x) = G p (W1 p i x) := by
    unfold W1
    rw [omegaHaarCompletion_rebase_neg,turn_neg,omegaHaarCompletion_rebase_neg]
  have hz : W1 p i (z p i) = z p i := second_stays p i old
  have hn (x : H p) : G p (G p x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]
  rw [plus,minus,ha,ha,hg,hz,Interleave.flip,hn]
  exact ⟨rfl,rfl⟩

theorem states (n : TreeN) :
    (waitState p i (plus p i) n = plus p i ∧ waitState p i (minus p i) n = minus p i) ∨
    (waitState p i (plus p i) n = minus p i ∧ waitState p i (minus p i) n = plus p i) := by
  induction n with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons j n h =>
    have step (x : H p) : waitState p i x (j::n) = W1 p i (waitState p i x n) := rfl
    rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
    · right
      rw [step,step,hu,hv]
      exact swap p i
    · left
      rw [step,step,hu,hv]
      exact ⟨(swap p i).2,(swap p i).1⟩

theorem invisible :
    record p i (plus p i) = record p i (minus p i) := by
  funext n
  unfold record
  rcases states p i n with ⟨hu,hv⟩|⟨hu,hv⟩ <;>
    rw [hu,hv,(common p i).1,(common p i).2]

theorem no_prediction (n : TreeN) :
    ¬ ∃ L : (TreeN → H p) → TreeR QStar → H p,
      ∀ x, after p i n x = L (record p i x) (E p x) ∨
        after p i n x = G p (L (record p i x) (E p x)) := by
  rintro ⟨L,h⟩
  have ha := h (plus p i)
  have hb := h (minus p i)
  rw [invisible,equal_energy] at ha
  have hn (x : H p) : G p (G p x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]
  have fail (w : H p)
      (hp : Interleave.next p i (plus p i) = w ∨ Interleave.next p i (plus p i) = G p w)
      (hm : Interleave.next p i (minus p i) = w ∨ Interleave.next p i (minus p i) = G p w) : False := by
    rcases hp with a|a <;> rcases hm with b|b
    · exact distinct p i (a.trans b.symm)
    · apply not_opposite p i
      rw [a,b,hn]
    · apply not_opposite p i
      rw [a,b]
    · exact distinct p i (a.trans b.symm)
  unfold after at ha hb
  rcases states p i n with ⟨hu,hv⟩|⟨hu,hv⟩
  · rw [hu] at ha
    rw [hv] at hb
    exact fail _ ha hb
  · rw [hu] at ha
    rw [hv] at hb
    exact fail _ hb ha

end LocalStar.Rootless.Switch
