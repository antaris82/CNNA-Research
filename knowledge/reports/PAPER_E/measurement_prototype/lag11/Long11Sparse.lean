import Long11Orbit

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
set_option maxHeartbeats 450000
set_option maxRecDepth 2400

local notation "SeqF" => TreeN → F
def flag (e : TreeN → Bool) : SeqF := fun i => bit (e i)

theorem boolBound (e : TreeN → Bool) : Bdd (flag e) := by
  intro i
  unfold flag
  cases e i with
  | false => exact ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
  | true => exact ⟨TreeR.le_of_lt TreeR.zero_lt_one,TreeR.le_refl _⟩

def Supported (l : TreeN) (m e : TreeN → Bool) : Prop :=
  ∀ i, e i=false → e (l+i)=false → m i=mark l i

theorem errBound {l : TreeN} {m e : TreeN → Bool} (h : Supported l m e) (i : TreeN) :
    Tiny (flag m i + -event l i) (flag e i + flag e (l+i)) := by
  have b := band_diff (boolBound m i) (event_bdd l i)
  by_cases t : e i=true
  · apply b.widen
    unfold flag
    rw [t,bit_one]
    have v := TreeR.add_le_add_left 𝟙 (boolBound e (l+i)).1
    rwa [add_zero] at v
  have v := Bool.eq_false_iff.mpr t
  cases w : e (l+i) with
  | true =>
    unfold flag
    rw [v,w,bit_zero,bit_one,zero_add]
    exact b
  | false =>
    unfold flag
    rw [v,w,bit_zero,zero_add,h i v w,event_value,add_neg_cancel]
    exact ⟨by rw [neg_zero];exact TreeR.le_refl _,TreeR.le_refl _⟩

theorem finiteError {l : TreeN} {m e : TreeN → Bool} (h : Supported l m e) (n : TreeN) :
    Tiny (total (flag m) n + -total (event l) n)
      (total (flag e) n + total (fun i => flag e (l+i)) n) := by
  let diff := fun i => flag m i + -event l i
  let bound := fun i => flag e i + flag e (l+i)
  have a := total_mono (f:=fun i => -bound i) (g:=diff) (fun i => (errBound h i).1) n
  have b := total_mono (f:=diff) (g:=bound) (fun i => (errBound h i).2) n
  unfold diff bound at a b
  rw [total_neg,total_add,total_add,total_neg] at a
  rw [total_add,total_neg,total_add] at b
  exact ⟨a,b⟩

theorem sparseMean {l : TreeN} {m e : TreeN → Bool} (h : Supported l m e)
    (ez : Mean (flag e) 𝟘) {v : F} (vlim : Mean (event l) v) : Mean (flag m) v := by
  have s0 := ez.replace (g:=fun i => flag e (l+i)) (boundary (boolBound e) l)
  have t := ez.plus s0
  rw [zero_add] at t
  have q : Mean (fun i => flag m i + -event l i) 𝟘 := by
    intro w hw
    obtain ⟨a,ha⟩ := t w hw
    refine ⟨a,fun n => ?_⟩
    have r := ha n
    rw [total_add,mul_zero,neg_zero,add_zero] at r
    rw [total_add,total_neg,mul_zero,neg_zero,add_zero]
    exact (finiteError h n).widen r.2
  have j := q.plus vlim
  rw [zero_add] at j
  exact j.congr (fun i => restore _ _)

def fourFold (f : SeqF) : SeqF := fun i => (f i+f i)+(f i+f i)
def ratio (x : F) := (𝟙+𝟙+(𝟙+𝟙))*x

theorem scaled {f : SeqF} {v : F} (h : Mean f v) : Mean (fourFold f) (ratio v) := by
  have h2 := h.plus h
  rw [ratio,right_distrib,right_distrib,one_mul]
  exact h2.plus h2

end CNNA.PaperELag.Long
