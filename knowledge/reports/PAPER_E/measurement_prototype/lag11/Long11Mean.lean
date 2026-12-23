import Long11Exit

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

def phase (l n : TreeN) := D (s (n+n)+l)

theorem anyTail {l : TreeN} {a : F} {f : SeqF} (a0 : 𝟘 < a) (a1 : a < 𝟙)
    (t : ∀ i, Tail (phase l i) a (f i)) : Mean f a := by
  apply Arc.mean (x:=phaseAt (s l)) (d:=stride) _ aperiodic
  refine ⟨a0,a1,fun _ => d_range _,phase_shift _,?_⟩
  intro i
  have v := t i
  rw [phase,TreeN.succ_add,TreeN.add_comm (i+i),← TreeN.succ_add] at v
  exact v

structure Pattern (l : TreeN) (a b c : F) (X Y Z : SeqF) : Prop where
  tx : ∀ i, Tail (phase l i) a (X i)
  ty : ∀ i, Tail (phase l i) b (Y i)
  tz : ∀ i, Tail (phase l i) c (Z i)

def Clips (d g v : F) := (d < g ∧ v=d) ∨ (g < d ∧ v=g)
def loss (X Y Z U V W : SeqF) : SeqF :=
  fun i => shape (X i) (Y i) (Z i) * (𝟙 + -shape (U i) (V i) (W i))

variable {a b c d m n : F} {l : TreeN} {X Y Z U V W : SeqF}

theorem patternMean (z : Zones a b c d) (t : Pattern l a b c X Y Z) :
    Mean (fun i => shape (X i) (Y i) (Z i)) (shape a b c) :=
  ((anyTail (TreeR.lt_trans z.bp z.ba') z.top t.tx).plus
    (anyTail z.bp (TreeR.lt_trans z.ba' z.top) t.ty).negate).plus
      (anyTail (TreeR.lt_trans z.pos z.dc) (TreeR.lt_trans z.ca z.top) t.tz)

theorem lossMean (z : Zones a b c (D l)) (t : Pattern o a b c X Y Z)
    (j : Pattern l a b c U V W)
    (km : Clips (D l) (b + -c) m) (kn : Clips (D l) (𝟙 + -a) n) :
    Mean (loss X Y Z U V W) (m+n) := by
  let r := fun i => bit (carry (s (i+i)) l)
  have st (i : TreeN) : Move (phase o i) (D l) (phase l i) (r i) := by
    unfold phase
    rw [TreeN.add_zero]
    exact moveD _ _
  have ok := TreeR.lt_trans (left_lt (D l) z.cb) (TreeR.lt_trans z.ba z.top)
  have pp := TreeR.lt_trans z.pos z.dc
  have mm := anyTail (l:=o) (f:=fun i => r i+V i)
    (TreeR.lt_trans z.pos (above z.bp)) (TreeR.lt_trans z.ba z.top)
    (fun i => (st i).pull (j.ty i) z.bp (TreeR.lt_trans z.ba z.top))
  have kk : ∃ K : SeqF, Mean (fun i => (r i+V i) + -K i) m ∧
      ∀ i, (D l+c < b ∧ K i=Y i) ∨ (b < D l+c ∧ K i=r i+W i) := by
    rcases km with ⟨e,eq⟩|⟨e,eq⟩
    · refine ⟨Y,?_,fun _ => Or.inl ⟨below e,rfl⟩⟩
      have hh := mm.plus (anyTail z.bp (TreeR.lt_trans z.ba' z.top) t.ty).negate
      rwa [add_assoc,add_neg_cancel,add_zero,← eq] at hh
    · refine ⟨fun i => r i+W i,?_,fun _ => Or.inr ⟨cancel_sub e,rfl⟩⟩
      have hh := mm.plus (anyTail (l:=o) (f:=fun i => r i+W i)
        (TreeR.lt_trans z.pos (above pp)) ok
        (fun i => (st i).pull (j.tz i) pp ok)).negate
      rwa [add_sub_add_left,← eq] at hh
  have rm := anyTail (l:=o) (f:=r) z.pos (TreeR.lt_trans z.dc
    (TreeR.lt_trans z.ca z.top)) (fun i => (st i).mask)
  have ee : ∃ E : SeqF, Mean (fun i => r i + -E i) n ∧
      ∀ i, (D l+a < 𝟙 ∧ E i=𝟘) ∨ (𝟙 < D l+a ∧ E i=r i+U i + -𝟙) := by
    rcases kn with ⟨e,eq⟩|⟨e,eq⟩
    · refine ⟨fun _ => 𝟘,?_,fun _ => Or.inl ⟨below e,rfl⟩⟩
      rw [eq]
      exact rm.congr (fun _ => by rw [neg_zero,add_zero])
    · let f := fun i => r i+U i + -𝟙
      refine ⟨f,?_,fun _ => Or.inr ⟨cancel_sub e,rfl⟩⟩
      have h := TreeR.add_lt_add_right (-𝟙) (left_lt (D l) z.top)
      rw [add_assoc (D l) 𝟙,add_neg_cancel,add_zero] at h
      have hh := rm.plus (anyTail (l:=o) (f:=f) (gap_pos (cancel_sub e))
        (TreeR.lt_trans h (TreeR.lt_trans z.dc (TreeR.lt_trans z.ca z.top)))
        (fun i => (st i).spill (j.tx i) z.top (cancel_sub e))).negate
      rw [add_assoc (D l) a,neg_add,← add_assoc,add_neg_cancel,zero_add,neg_add,
        neg_neg,add_comm (-a),← eq] at hh
      exact hh
  obtain ⟨K,k1,k2⟩ := kk
  obtain ⟨E,e1,e2⟩ := ee
  exact (k1.plus e1).congr (fun i => (exit z (t.tx i) (t.ty i) (t.tz i)
    (j.tx i) (j.ty i) (j.tz i) (st i) (k2 i) (e2 i)).symm)

theorem reverseMean (z : Zones a b c (D l)) (t : Pattern o a b c X Y Z)
    (j : Pattern l a b c U V W) (h : Mean (loss X Y Z U V W) m) :
    Mean (fun i => (𝟙 + -shape (X i) (Y i) (Z i))*shape (U i) (V i) (W i)) m := by
  have q := h.plus ((patternMean z j).plus (patternMean z t).negate)
  rw [add_neg_cancel,add_zero] at q
  apply q.congr
  intro i
  rw [loss,left_distrib,mul_one,mul_neg,right_distrib,one_mul,neg_mul,
    add_add_add_comm,← add_assoc,add_right_comm _ _ (-shape (X i) (Y i) (Z i)),add_right_comm (shape (X i) (Y i) (Z i)) (shape (U i) (V i) (W i)),add_neg_cancel,zero_add]

end CNNA.PaperELag.Long
