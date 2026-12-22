import ClockReadoutBound

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.EchoAmbiguity

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

structure Exchange where
    offset : F
    outDelay : F
    backDelay : F

def read (x : Exchange) : F × F :=
    (x.outDelay+x.offset,x.backDelay+ -x.offset)

def shift (x : Exchange) (δ : F) : Exchange :=
    ⟨x.offset+δ,x.outDelay+ -δ,x.backDelay+δ⟩

def admissible (x : Exchange) : Prop := 𝟘 ≤ x.outDelay ∧ 𝟘 ≤ x.backDelay

theorem shift_read (x : Exchange) (δ : F) : read (shift x δ) = read x := by
    unfold read shift
    dsimp only
    rw [neg_add,add_add_add_comm,neg_add_cancel,add_zero,add_assoc,
        ← add_assoc δ,add_comm δ (-x.offset),add_assoc (-x.offset),add_neg_cancel,add_zero]

theorem shift_admissible (x : Exchange) (δ : F) (hx : admissible x)
        (hδ : 𝟘 ≤ δ) (hb : δ ≤ x.outDelay) : admissible (shift x δ) := by
    constructor
    · have hh := TreeR.add_le_add_right (-δ) hb
      rwa [add_neg_cancel] at hh
    · have hh := TreeR.add_le_add hx.2 hδ
      rwa [zero_add] at hh

theorem offset_distinct (x : Exchange) (δ : F) (hδ : 𝟘 < δ) :
        x.offset < (shift x δ).offset := by
    have h := TreeR.add_lt_add_right x.offset hδ
    rwa [zero_add,add_comm δ] at h

theorem no_estimator (x : Exchange) (δ : F) (hx : admissible x)
        (hδ : 𝟘 < δ) (hb : δ ≤ x.outDelay) :
        ¬ ∃ estimate : F × F → F, ∀ y, admissible y → estimate (read y) = y.offset := by
    rintro ⟨f,hf⟩
    have h := hf _ (shift_admissible x δ hx (TreeR.le_of_lt hδ) hb)
    rw [shift_read,hf x hx] at h
    have ht := offset_distinct x δ hδ
    rw [← h] at ht
    exact TreeR.not_lt_of_le (TreeR.le_refl _) ht

theorem drift_indistinguishable (x : TreeN → Exchange) (δ : TreeN → F)
        (hx : ∀ n, admissible (x n)) (hδ : ∀ n, 𝟘 ≤ δ n)
        (hb : ∀ n, δ n ≤ (x n).outDelay) :
        (∀ n, admissible (shift (x n) (δ n))) ∧
        (fun n => read (shift (x n) (δ n))) = (fun n => read (x n)) :=
    ⟨fun n => shift_admissible (x n) (δ n) (hx n) (hδ n) (hb n),
      funext (fun n => shift_read (x n) (δ n))⟩

end CNNA.EchoAmbiguity
