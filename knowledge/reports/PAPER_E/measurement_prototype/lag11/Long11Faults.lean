import Long11Ratio

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperELagCoding
open CNNA.PaperECarry CNNA.PaperEAngle
open LocalStar.Rootless.PortBridge
open CNNA.PaperELimit CNNA.PaperFOutletLimit
namespace CNNA.PaperELag.Long

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "p" => D u
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 90000
set_option maxRecDepth 8192

local notation "SeqF" => TreeN → F

theorem rare_changes {e f : TreeN → Bool} {v : F} {a : SeqF}
    (b : Bdd a) (h : Mean a v) (hz : Mean (flag e) 𝟘)
    (same : ∀ i, e i=false → flag f i = a i) : Mean (flag f) v := by
  let diff := fun i => flag f i + -a i
  have t (i : TreeN) : Tiny (diff i) (flag e i) := by
    cases hv : e i with
    | true =>
      unfold flag
      rw [hv,bit_one]
      exact band_diff (boolBound f i) (b i)
    | false =>
      unfold diff
      rw [same i hv,add_neg_cancel]
      unfold flag
      rw [hv,bit_zero]
      exact ⟨by rw [neg_zero];exact TreeR.le_refl _,TreeR.le_refl _⟩
  have q : Mean diff 𝟘 := by
    intro w hw
    obtain ⟨c,hc⟩ := hz w hw
    refine ⟨c,fun n => ?_⟩
    have r := hc n
    rw [mul_zero,neg_zero,add_zero] at r ⊢
    have y := total_mono (f:=fun i => -flag e i) (g:=diff) (fun i => (t i).1) n
    rw [total_neg] at y
    exact Tiny.widen ⟨y,total_mono (g:=flag e) (fun i => (t i).2) n⟩ r.2
  have j := q.plus h
  rw [zero_add] at j
  exact j.congr (fun _ => restore _ _)

def observed (a b : TreeN → Bool) (l i : TreeN) := b i && a (i+l)

theorem sparse_ratio {e a b : TreeN → Bool}
    (hz : Mean (flag e) 𝟘)
    (ha : ∀ i, e i=false → flag a i = armA i)
    (hb : ∀ i, e i=false → flag b i = armB i)
    {l : TreeN} {v : F} (h : Mean (event l) v) :
    LimitRatio (average (flag (observed a b l)))
      (fun n => average (flag b) n * average (fun i => flag a (i+l)) n) (ratio v) := by
  have t := rare_changes boundedArms.1 armMeans.1 hz ha
  have q := rare_changes boundedArms.2 armMeans.2 hz hb
  have j : Mean (fun i => flag a (i+l)) H := by
    refine t.replace (K:=num l) ?_
    intro n
    rw [show (fun i => flag a (i+l)) = (fun i => flag a (l+i)) from
      funext (fun i => congrArg (flag a) (TreeN.add_comm _ _))]
    exact boundary (boolBound a) l n
  have m : Supported l (observed a b l) e := by
    intro i hi hl
    rw [TreeN.add_comm l i] at hl
    have r : bit (observed a b l i) = flag b i * flag a (i+l) := by
      unfold observed flag
      cases b i <;> cases a (i+l) <;> simp only [Bool.true_and,Bool.false_and,bit_zero,bit_one,zero_mul,one_mul]
    rw [ha (i+l) hl,hb i hi] at r
    have eq := r.trans (event_value l i)
    have hne : (𝟘:F) ≠ 𝟙 := fun he => TreeR.lt_irrefl _ (he ▸ (TreeR.zero_lt_one (K:=QStar)))
    cases hv : observed a b l i <;> cases hm : mark l i
    · rfl
    · rw [hv,hm,bit_zero,bit_one] at eq
      exact False.elim (hne eq)
    · rw [hv,hm,bit_zero,bit_one] at eq
      exact False.elim (hne eq.symm)
    rfl
  exact quotient (sparseMean m hz h).converges (TreeR.converges_mul q.converges j.converges)
    (TreeR.mul_pos c109_half_pos c109_half_pos) (normalization v)

end CNNA.PaperELag.Long
