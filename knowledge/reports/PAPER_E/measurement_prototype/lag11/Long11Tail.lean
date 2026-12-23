import Long11Defs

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

def Tail (x a f : F) : Prop :=
  (f=𝟘 ∧ x+a ≤ 𝟙) ∨ (f=𝟙 ∧ 𝟙 ≤ x+a)

structure Move (x d y r : F) : Prop where
  x0 : 𝟘 ≤ x
  x1 : x ≤ 𝟙
  y0 : 𝟘 ≤ y
  y1 : y ≤ 𝟙
  step : x+d=y+r
  mask : Tail x d r

variable {x y d a b f g r : F}

theorem left_lt (t : F) (e : a < b) : t+a < t+b := by
  rw [add_comm t,add_comm t b]
  exact TreeR.add_lt_add_right _ e

theorem below (e : a < b + -d) : a+d < b := by
  have t := TreeR.add_lt_add_right d e
  rwa [restore] at t

theorem sub_bound (e : a+d < b) : a < b + -d := by
  have t := TreeR.add_lt_add_right (-d) e
  rwa [add_assoc,add_neg_cancel,add_zero] at t

theorem cancel_sub (e : b + -d < a) : b < a+d := by
  have t := TreeR.add_lt_add_right d e
  rwa [restore] at t

theorem Tail.nest (h : Tail x a f) (j : Tail x b g) (e : a < b) : g*f=f := by
  rcases h with ⟨eq,_⟩|⟨_,hf⟩
  · rw [eq,mul_zero]
  rcases j with ⟨_,hg⟩|⟨eq,_⟩
  · exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans hg hf) (left_lt x e))
  rw [eq,one_mul]

theorem Move.pull (h : Move x d y r) (t : Tail y a f) (pa : 𝟘 < a) (ha : d+a < 𝟙) :
    Tail x (d+a) (r+f) := by
  have hh : x+(d+a)=y+a+r := by rw [← add_assoc,h.step,add_right_comm]
  unfold Tail
  rw [hh]
  rcases h.mask with ⟨e,_⟩|⟨e,_⟩
  · rw [e,zero_add,add_zero]; exact t
  rcases t with ⟨v,_⟩|⟨_,v⟩
  · have l := TreeR.add_le_add_right a h.y0
    rw [zero_add] at l
    have j := TreeR.add_le_add_right 𝟙 (TreeR.le_trans (TreeR.le_of_lt pa) l)
    rw [zero_add] at j
    exact Or.inr ⟨by rw [e,v,add_zero],by rw [e];exact j⟩
  have z := TreeR.add_le_add_right (d+a) h.x1
  rw [hh,e,add_comm 𝟙] at z
  exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans v (remove_r z)) ha)

theorem Move.push (h : Move x d y r) (t : Tail x a f) (da : d < a) (ha : a < 𝟙) :
    Tail y (a + -d) (f + -r) := by
  have hh : y+(a + -d)+r=x+a := by
    rw [add_right_comm,← h.step,add_right_comm x d,add_assoc,restore]
  rcases h.mask with ⟨e,_⟩|⟨e,m⟩
  · rw [e,add_zero] at hh
    unfold Tail
    rw [e,neg_zero,add_zero,hh]
    exact t
  rcases t with ⟨_,v⟩|⟨v,_⟩
  · exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans v m) (left_lt x da))
  have z := TreeR.add_le_add_right a h.x1
  rw [← hh,e,add_comm 𝟙] at z
  exact Or.inl ⟨by rw [v,e,add_neg_cancel],TreeR.le_trans (remove_r z) (TreeR.le_of_lt ha)⟩

theorem Move.spill (h : Move x d y r) (t : Tail y a f) (pa : a < 𝟙) (ha : 𝟙 < d+a) :
    Tail x (d+a + -𝟙) (r+f + -𝟙) := by
  have hh : x+(d+a + -𝟙)=y+a+r + -𝟙 := by
    rw [← add_assoc,← add_assoc,h.step,add_right_comm y r]
  unfold Tail
  rw [hh]
  rcases h.mask with ⟨e,_⟩|⟨e,_⟩
  · have j := TreeR.add_le_add_right (d+a) h.x0
    rw [zero_add,← add_assoc,h.step,e,add_zero] at j
    rcases t with ⟨_,v⟩|⟨v,_⟩
    · exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans j v) ha)
    have z := TreeR.add_le_add_right a h.y1
    have q := TreeR.add_le_add_right (-(𝟙:F)) z
    rw [add_comm 𝟙,add_assoc _ 𝟙,add_neg_cancel,add_zero] at q
    exact Or.inl ⟨by rw [e,v,zero_add,add_neg_cancel],
      by rw [e,add_zero];exact TreeR.le_trans q (TreeR.le_of_lt pa)⟩
  rw [e,add_comm 𝟙 f,add_assoc f,add_neg_cancel,add_zero,add_assoc (y+a),add_neg_cancel,add_zero]
  exact t

theorem moveD (i j : TreeN) : Move (D i) (D j) (D (i+j)) (bit (carry i j)) := by
  refine ⟨(d_range i).1,(d_range i).2,(d_range _).1,(d_range _).2,d_add i j,?_⟩
  cases t : carry i j with
  | false =>
    refine Or.inl ⟨rfl,?_⟩
    rw [d_add,t,bit_zero,add_zero]
    exact (d_range _).2
  | true =>
    refine Or.inr ⟨rfl,?_⟩
    have v := TreeR.add_le_add_right 𝟙 (d_range (i+j)).1
    rw [zero_add] at v
    rw [d_add,t,bit_one]
    exact v

theorem tailMean {f : TreeN → F} (a0 : 𝟘 < a) (a1 : a < 𝟙)
    (t : ∀ i, Tail (D (s (i+i))) a (f i)) : Mean f a := by
  apply Arc.mean (x:=phaseAt u) (d:=stride) _ aperiodic
  refine ⟨a0,a1,fun _ => d_range _,phase_shift u,?_⟩
  intro i
  unfold phaseAt
  rw [show u+(i+i)=s (i+i) from rfl]
  exact t i

end CNNA.PaperELag.Long
