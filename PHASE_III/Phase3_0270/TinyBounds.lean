import Phase3_0270.Calibration

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge
namespace CNNA.PaperEPrototype.ReturnStep

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "M" => r173RotationMul

def Tiny (x r : F) := -r ≤ x ∧ x ≤ r

theorem flip {x y : F} (h : x ≤ y) : -y ≤ -x := by
  rw [TreeR.le_def,neg_neg,add_comm]
  exact h

theorem nneg {x : F} (h : x ≤ 𝟘) : 𝟘 ≤ -x := by
  have hh := flip h
  rwa [neg_zero] at hh

theorem Tiny.negate {x r : F} (h : Tiny x r) : Tiny (-x) r := by
  refine ⟨flip h.2,?_⟩
  have hh := flip h.1
  rwa [neg_neg] at hh

theorem Tiny.widen {x r t : F} (h : Tiny x r) (ht : r ≤ t) : Tiny x t :=
  ⟨TreeR.le_trans (flip ht) h.1,TreeR.le_trans h.2 ht⟩

theorem Tiny.plus {x y r t : F} (hx : Tiny x r) (hy : Tiny y t) : Tiny (x+y) (r+t) := by
  refine ⟨?_,TreeR.add_le_add hx.2 hy.2⟩
  rw [neg_add]
  exact TreeR.add_le_add hx.1 hy.1

theorem Tiny.minus {x y r t : F} (hx : Tiny x r) (hy : Tiny y t) : Tiny (x+ -y) (r+t) :=
  hx.plus hy.negate

theorem pos_of_tiny {x r : F} (h : Tiny x r) : 𝟘 ≤ r := by
  have hh := TreeR.add_le_add h.2 h.negate.2
  rw [add_neg_cancel] at hh
  have hv := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hh
  rwa [half_cancel,mul_zero] at hv

private theorem scale_upper {x r y : F} (h : Tiny x r) (hy : Tiny y 𝟙)
    (hn : 𝟘 ≤ y) : x*y ≤ r := by
  have h1 := TreeR.mul_le_mul_of_nonneg_left hn h.2
  have h2 := TreeR.mul_le_mul_of_nonneg_left (pos_of_tiny h) hy.2
  rw [mul_comm y,mul_comm y r] at h1
  rw [mul_one] at h2
  exact TreeR.le_trans h1 h2

private theorem unit_upper {x r y : F} (h : Tiny x r) (hy : Tiny y 𝟙) : x*y ≤ r := by
  apply TreeR.le_of_not_lt
  intro ht
  have hn : 𝟘 ≤ y := by
    apply TreeR.le_of_not_lt
    intro hl
    have hh := scale_upper h.negate hy.negate (nneg (TreeR.le_of_lt hl))
    rw [neg_mul,mul_neg,neg_neg] at hh
    exact TreeR.not_lt_of_le hh ht
  exact TreeR.not_lt_of_le (scale_upper h hy hn) ht

theorem Tiny.times {x r y : F} (h : Tiny x r) (hy : Tiny y 𝟙) : Tiny (x*y) r := by
  refine ⟨?_,unit_upper h hy⟩
  have hh := flip (unit_upper h.negate hy)
  rwa [neg_mul,neg_neg] at hh

theorem z_tiny (n : TreeN) : Tiny (z n).1 𝟙 ∧ Tiny (z n).2 𝟙 := by
  obtain ⟨a,b,c,d⟩ := CNNA.PaperFNativeSampling.unit_coord_bounds (z n) (phase_unit apparatus.out n)
  have f {x : F} (h : -x ≤ 𝟙) : -(𝟙:F) ≤ x := by
    have hh := flip h
    rwa [neg_neg] at hh
  exact ⟨⟨f b,a⟩,⟨f d,c⟩⟩

def Near (p : TreeN) (e : F) : Prop :=
  Tiny ((z p).1 + -𝟙) e ∧ Tiny (z p).2 e

private theorem subtract (a b c d : F) :
    (c*a + d*b) + -(a*a+b*b) = (c+ -a)*a + (d+ -b)*b ∧
    d*a + -(c*b) = (d+ -b)*a + -((c+ -a)*b) := by
  let A := PE.var o
  let B := PE.var u
  let C := PE.var TreeN.two
  let D := PE.var (s TreeN.two)
  refine ⟨?_,?_⟩
  · exact polyCheck_sound (lookup [a,b,c,d]) (show polyCheck
      ((C*A + D*B) + -(A*A+B*B)) ((C+ -A)*A + (D+ -B)*B) = true from by decide +kernel)
  · exact polyCheck_sound (lookup [a,b,c,d]) (show polyCheck
      (D*A + -(C*B)) ((D+ -B)*A + -((C+ -A)*B)) = true from by decide +kernel)

theorem near_of_gap (n p : TreeN) (e : F)
    (hx : Tiny ((z (n+p)).1 + -(z n).1) e) (hy : Tiny ((z (n+p)).2 + -(z n).2) e) :
    Near p (e+e) := by
  have hu : r173RotationUnit (z n) := phase_unit apparatus.out n
  have hd : M (z (n+p)) (r173RotationInv (z n)) = z p := by
    rw [orbit_add,r173Rotation_mul_comm (z n),r173Rotation_mul_assoc,r173Rotation_mul_inv _ hu,
      r173Rotation_mul_one]
  have hb : (z n).1*(z n).1 + (z n).2*(z n).2 = 𝟙 := hu
  obtain ⟨ha,hc⟩ := z_tiny n
  obtain ⟨hf,hg⟩ := subtract (z n).1 (z n).2 (z (n+p)).1 (z (n+p)).2
  rw [hb] at hf
  unfold Near
  rw [← hd]
  dsimp only [r173RotationMul,r173RotationInv]
  rw [mul_neg,neg_neg,mul_neg,hf,hg]
  exact ⟨(hx.times ha).plus (hy.times hc),(hy.times ha).minus (hx.times hc)⟩

theorem half_split (e : F) : H*e + H*e = e := by
  rw [← right_distrib,c109_half_double,one_mul]

theorem half_smaller {e : F} (h : 𝟘 < e) : H*e < e := by
  have hp := TreeR.mul_pos c109_half_pos h
  have ht := TreeR.add_lt_add_right (H*e) hp
  rwa [zero_add,half_split] at ht

end CNNA.PaperEPrototype.ReturnStep
