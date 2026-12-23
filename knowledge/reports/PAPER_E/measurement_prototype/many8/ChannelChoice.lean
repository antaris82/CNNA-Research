import ChannelLedger
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperECalibration CNNA.LocalGate CNNA.PaperELag CNNA.PaperEGrid
namespace CNNA.PaperEChannels

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "cn" => (natCast : TreeN → QStar)
local notation "R" => CNNA.PaperFNativeBinary.run
local notation "Word" => TreeN → Quad
set_option maxHeartbeats 600000

def UnitSplit (w v : Word) := ∀ k, eval (w k) + eval (v k) = 𝟙

theorem bright {p : QStar} {w : Word} (hp : Valid p) (hw : boundedWord w) {k : TreeN}
    (h : eval (w k) = 𝟙) : mark p w k = 𝟙 ∧ res p w (s k) = res p w k := by
  have a := (half_open hp hw k).1
  have b := step p w k
  rw [h,add_comm _ 𝟙] at b
  rcases emits p w k with e|e
  · rw [e,zero_add] at b
    have hh := TreeR.add_le_add_left (𝟙:F) a
    rw [add_zero,← b] at hh
    exact False.elim (TreeR.not_lt_of_le hh (half_open hp hw (s k)).2)
  · rw [e] at b
    exact ⟨e,add_left_cancel b⟩

theorem one_block {p q : QStar} {w v : Word} {k : TreeN} (h : UnitSplit w v)
    (hr : res p w k + res q v k = 𝟙) (ha : res p w k + eval (w k) ≠ 𝟙) :
    mark p w k + mark q v k = 𝟙 ∧ res p w (s k) + res q v (s k) = 𝟙 := by
  have ht : eval (qadd (R p w k).2 (w k)) ≠ 𝟙 := by rw [eval_add];exact ha
  have he := parallel_exactly_one (R p w k).2 (R q v k).2 _ _ hr (h k) ht
  refine ⟨?_,parallel_residue _ _ _ _ hr (h k) ht⟩
  unfold mark
  rcases he with a|a
  · rw [a.1,a.2,TreeR.natR_one,TreeR.natR_zero,add_zero]
  · rw [a.1,a.2,TreeR.natR_one,TreeR.natR_zero,zero_add]

theorem no_ties {p q : QStar} {w v : Word} (h : UnitSplit w v)
    (hpq : p+q = 𝟙) (ha : ∀ k, res p w k + eval (w k) ≠ 𝟙) (k : TreeN) :
    mark p w k + mark q v k = 𝟙 := by
  apply (one_block (p := p) (q := q) (k := k) h _ (ha k)).1
  induction k with
  | nil =>
    change eval (qconst p) + eval (qconst q) = 𝟙
    rw [eval_const,eval_const,← ofQ_add,hpq,ofQ_one]
  | cons d k ih =>
    cases d
    exact (one_block h ih (ha k)).2

theorem first_open {w : Word} (hw : boundedWord w) (a : eval (w o) < 𝟙) :
    mark 𝟘 w o = 𝟘 := by
  have h := step 𝟘 w o
  have r : res 𝟘 w o = 𝟘 := by
    change eval (qconst 𝟘) = 𝟘
    rw [eval_const,ofQ_zero]
  rw [r,zero_add] at h
  rcases emits 𝟘 w o with e|e
  · exact e
  · have g := TreeR.add_le_add_left (𝟙:F)
      (half_open (p := 𝟘) ⟨TOField.le_refl _,TOField.zero_lt_one⟩ hw (s o)).1
    rw [e] at h
    rw [add_zero,h] at g
    exact False.elim (TreeR.not_lt_of_le g a)

end CNNA.PaperEChannels
