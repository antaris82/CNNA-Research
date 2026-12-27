import Phase3_0270.Primitive
import Phase3_0270.LocalGate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperEPrototype

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "H" => c109Half
local notation "O" => ffFoilAdjacentCoord o
local notation "num" => (TreeR.natR : TreeN → F)

def companion (q : C) := O.1*(q.2*q.2 + -(q.1*q.1)) + -((O.2+O.2)*(q.1*q.2))

private theorem radial (c d x y : F) :
    let a := d*(y*y + -(x*x)) + (c+c)*(x*y)
    let b := c*(y*y + -(x*x)) + -((d+d)*(x*y))
    a*a+b*b = (c*c+d*d)*((x*x+y*y)*(x*x+y*y)) := by
  let c' := PE.var o
  let d' := PE.var u
  let x' := PE.var TreeN.two
  let y' := PE.var (s TreeN.two)
  let a := d'*(y'*y' + -(x'*x')) + (c'+c')*(x'*y')
  let b := c'*(y'*y' + -(x'*x')) + -((d'+d')*(x'*y'))
  let t := x'*x'+y'*y'
  exact polyCheck_sound (lookup [c,d,x,y]) (show polyCheck
    (a*a+b*b) ((c'*c'+d'*d')*(t*t)) = true from by decide +kernel)

theorem form_circle (q : C) :
    quadForm q*quadForm q+companion q*companion q = D q*D q := by
  have he : O.1*O.1+O.2*O.2 = 𝟙 := c109_coord_unit o apparatus.out
  unfold quadForm companion
  rw [radial O.1 O.2 q.1 q.2,he,one_mul]
  rfl

theorem form_bound (q : C) : quadForm q ≤ D q ∧ -quadForm q ≤ D q := by
  apply r67C_abs_le_of_sq_le
  · have h := TreeR.add_le_add (c109_mul_self_nonneg q.1) (c109_mul_self_nonneg q.2)
    rwa [zero_add] at h
  · have h := TreeR.add_le_add_left (quadForm q*quadForm q) (c109_mul_self_nonneg (companion q))
    rwa [add_zero,form_circle] at h

theorem reciprocal_pos : 𝟘 < reciprocal := by
  have h := ofQ_lt_ofQ (TOField.inv_pos r162SevenQ_pos)
  rw [ofQ_zero] at h
  exact TreeR.mul_pos r162SqrtSevenReal_pos h

theorem potential_bound (i : Bool) (q : C) :
    potentialAt i q ≤ reciprocal*capacity q ∧ -potentialAt i q ≤ reciprocal*capacity q := by
  have scale {x y : F} (h : x ≤ y) := TreeR.mul_le_mul_of_nonneg_left
    (TreeR.le_of_lt reciprocal_pos) (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h)
  have hl := scale (form_bound q).1
  have hr := scale (form_bound q).2
  rw [mul_neg,mul_neg] at hr
  cases i
  · exact ⟨hl,hr⟩
  · change -firstPotential q ≤ _ ∧ - -firstPotential q ≤ _
    rw [neg_neg]
    exact ⟨hr,hl⟩

theorem potential_change (i : Bool) (q : C) (n : TreeN) :
    let bound := reciprocal*capacity q + reciprocal*capacity q
    increment i q (turn q n) ≤ bound ∧ -increment i q (turn q n) ≤ bound := by
  have h := potential_bound i (turn q n)
  rw [capacity,turn_norm] at h
  have g := potential_bound i q
  unfold increment
  rw [neg_add,neg_neg]
  exact ⟨TreeR.add_le_add h.1 g.2,TreeR.add_le_add h.2 g.1⟩

theorem change_strict (T : F) (hp : 𝟘 < T) :
    reciprocal*T + reciprocal*T < T := by
  have h := TreeR.mul_lt_mul_of_pos_left reciprocal_pos root_gt_two
  rw [left_distrib,mul_one,reciprocal_ok] at h
  have g := TreeR.mul_lt_mul_of_pos_left hp h
  rwa [left_distrib,mul_comm T,mul_one] at g

theorem phase_band (i : Bool) (q : C) (n : TreeN) (hp : 𝟘 < capacity q) :
    -capacity q < ParityHit.phase n*capacity q + increment i q (turn q n) ∧
    ParityHit.phase n*capacity q + increment i q (turn q n) < capacity q + capacity q := by
  let T := capacity q
  let x := increment i q (turn q n)
  let p := ParityHit.phase n
  have a : x < T := TreeR.lt_of_le_of_lt (potential_change i q n).1 (change_strict _ hp)
  have b : -x < T := TreeR.lt_of_le_of_lt (potential_change i q n).2 (change_strict _ hp)
  have c := TreeR.add_lt_add_right x b
  rw [neg_add_cancel] at c
  have d := TreeR.add_lt_add_right (-T) c
  rw [zero_add,add_right_comm,add_neg_cancel,zero_add] at d
  have e : 𝟘 ≤ p*T ∧ p*T ≤ T := by
    rcases (ParityHit.canonical n).1 with h|h
    · change 𝟘 ≤ ParityHit.phase n*T ∧ ParityHit.phase n*T ≤ T
      rw [h,zero_mul]
      exact ⟨TreeR.le_refl _,TreeR.le_of_lt hp⟩
    · change 𝟘 ≤ ParityHit.phase n*T ∧ ParityHit.phase n*T ≤ T
      rw [h]
      have g := TreeR.le_of_lt (TreeR.mul_pos c109_half_pos hp)
      have f := TreeR.add_le_add_left (H*T) g
      rw [add_zero,← right_distrib,c109_half_double,one_mul] at f
      exact ⟨g,f⟩
  have f := TreeR.add_le_add_right x e.1
  rw [zero_add] at f
  refine ⟨TreeR.lt_of_lt_of_le d f,TreeR.lt_of_le_of_lt (TreeR.add_le_add_right x e.2) ?_⟩
  rw [add_comm T x]
  exact TreeR.add_lt_add_right T a

open LocalGate

theorem fit_from_equality {T W d r : F} {m t l h : TreeN}
    (ha : Spec T W m r) (hd : W = num t*T + d) (he : m+l=t+h) :
    Fits T d l h := by
  have hc := (shifted ha l).1
  rw [he,TreeR.natR_add,right_distrib,hd,add_assoc,add_assoc] at hc
  have hf := add_left_cancel hc
  unfold Fits
  rw [← hf,add_right_comm,add_neg_cancel,zero_add]
  exact ha.2

theorem ternary {T W d r : F} {m t : TreeN}
    (hp : 𝟘 < T) (ha : Spec T W m r) (hd : W = num t*T + d)
    (hb : -T < d ∧ d < T+T) :
    Fits T d u o ∨ Fits T d o o ∨ Fits T d o u := by
  have hl : TreeN.PathLE t (m+u) := by
    have hz : Spec T (num t*T) t 𝟘 := ⟨add_zero _,TreeR.le_refl _,hp⟩
    apply monotone hp hz (shifted ha u)
    have hw := TreeR.add_lt_add_right T hb.1
    rw [neg_add_cancel] at hw
    have hy := TreeR.add_le_add_left (num t*T) (TreeR.le_of_lt hw)
    rw [add_zero,← add_assoc,← hd] at hy
    rwa [TreeR.natR_one,one_mul]
  have hu : TreeN.PathLE m (t+u) := by
    apply TreeN.le_of_not_lt
    intro ht
    have hs : num (s (t+u)) ≤ num m := ofQ_le_ofQ (TOField.natCast_le (TreeN.succ_le_of_lt ht))
    have hg := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hs
    rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_add,TreeR.natR_one,
      mul_comm T,mul_comm T,right_distrib,right_distrib,one_mul,add_assoc] at hg
    have h := TreeR.add_le_add_left (num m*T) ha.2.1
    rw [add_zero,ha.1] at h
    have hy := TreeR.add_lt_add_right (num t*T) hb.2
    rw [add_comm d,← hd,add_comm (T+T)] at hy
    exact TreeR.not_lt_of_le (TreeR.le_trans hg h) hy
  rcases TreeN.eq_or_lt_of_le hl with h|h
  · exact Or.inl (fit_from_equality ha hd (by rw [TreeN.add_zero,h]))
  rcases TreeN.eq_or_lt_of_le hu with g|g
  · exact Or.inr (Or.inr (fit_from_equality ha hd (by rw [TreeN.add_zero,g])))
  rw [TreeN.add_one] at h g
  have he := TreeN.le_antisymm (TreeN.le_of_lt_succ g) (TreeN.le_of_lt_succ h)
  exact Or.inr (Or.inl (fit_from_equality ha hd (by rw [he])))

theorem offset_cuts {T d : F} (hb : -T < d ∧ d < T+T) :
    (Fits T d u o ↔ d < 𝟘) ∧ (Fits T d o o ↔ 𝟘 ≤ d ∧ d < T) ∧
    (Fits T d o u ↔ T ≤ d) := by
  have ht := TreeR.add_lt_add_right T hb.1
  rw [neg_add_cancel] at ht
  have hy := TreeR.add_lt_add_right (-T) hb.2
  rw [add_assoc T T,add_neg_cancel,add_zero] at hy
  unfold Fits Band
  rw [TreeR.natR_one,show num o = 𝟘 from rfl,one_mul,zero_mul,neg_zero,add_zero,add_zero,add_zero]
  refine ⟨⟨?_,?_⟩,Iff.rfl,⟨?_,?_⟩⟩
  · intro h
    have hu := TreeR.add_lt_add_right (-T) h.2
    rwa [add_assoc,add_neg_cancel,add_zero] at hu
  · intro h
    have hu := TreeR.add_lt_add_right T h
    rw [zero_add] at hu
    exact ⟨TreeR.le_of_lt ht,hu⟩
  · intro h
    have hu := TreeR.add_le_add_right T h.1
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at hu
  · intro h
    have hu := TreeR.add_le_add_right (-T) h
    rw [add_neg_cancel] at hu
    exact ⟨hu,hy⟩

end CNNA.PaperEPrototype
