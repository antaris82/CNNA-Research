import Phase3_0271.D3LinearBands

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeBinary CNNA.PaperELag
open CNNA.PaperEWaiting.RealLattice CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.ProfileRadius
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

def radius (a b : F) : F := r84C_sqrtR (a*a+b*b)

theorem radius_square (a b : F) (h : 𝟘<a*a+b*b) :
    𝟘<radius a b ∧ radius a b*radius a b=a*a+b*b := by
  have eq:=r84C_sqrtR_square (a*a+b*b) (TreeR.le_of_lt h)
  have hn:=r84C_sqrtR_nonneg (a*a+b*b)
  have hp : 𝟘<(radius a b)*(radius a b) := eq.symm ▸ h
  rcases apart_of_apart_mul_left (Or.inr hp) with a'|a'
  · exact False.elim (TreeR.not_lt_of_le hn a')
  · exact ⟨a',eq⟩

theorem square_bounded (x R : F) (hx : -R≤x ∧ x≤R) : x*x≤R*R := by
  have h1:=real_sub_nonneg hx.2
  have h2:=TreeR.add_le_add_right R hx.1
  rw [neg_add_cancel,add_comm] at h2
  have hp:=r84C_mul_nonneg h1 h2
  let A:=PE.var o
  let B:=PE.var (s o)
  have eq:=polyCheck_sound (lookup [R,x]) (show polyCheck ((A+ -B)*(A+B)) (A*A+ -(B*B))=true from by decide +kernel)
  change (R+ -x)*(R+x)=R*R+ -(x*x) at eq
  rw [eq] at hp
  have z:=TreeR.add_le_add_right (x*x) hp
  rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at z

theorem signal_bounded (a b x y : F) (hxy : x*x+y*y=𝟙) (hP : 𝟘<a*a+b*b) :
    -(radius a b)≤a*x+b*y ∧ a*x+b*y≤radius a b := by
  let A:=PE.var o
  let B:=PE.var (s o)
  let X:=PE.var (s (s o))
  let Y:=PE.var (s (s (s o)))
  have eq:=polyCheck_sound (lookup [a,b,x,y]) (show polyCheck
    ((A*X+B*Y)*(A*X+B*Y)+(B*X+ -(A*Y))*(B*X+ -(A*Y))) ((A*A+B*B)*(X*X+Y*Y))=true from by decide +kernel)
  change (a*x+b*y)*(a*x+b*y)+(b*x+ -(a*y))*(b*x+ -(a*y))=(a*a+b*b)*(x*x+y*y) at eq
  rw [hxy,mul_one] at eq
  have h:=TreeR.add_le_add_left ((a*x+b*y)*(a*x+b*y)) (c109_mul_self_nonneg (b*x+ -(a*y)))
  rw [add_zero,eq,← (radius_square a b hP).2] at h
  have hR:=TreeR.le_of_lt (radius_square a b hP).1
  have ha:=r67C_le_of_sq_le (a*x+b*y) (radius a b) hR h
  have h' : (-(a*x+b*y))*(-(a*x+b*y))≤radius a b*radius a b := by rw [neg_mul_neg]; exact h
  have hb:=r67C_le_of_sq_le (-(a*x+b*y)) (radius a b) hR h'
  have hb':=TreeR.neg_le_neg hb
  rw [neg_neg] at hb'
  exact ⟨hb',ha⟩

def clipRadius (R d : F) : F := vmin R (vmax (-R) d)

theorem radius_clamp_range (R d : F) (hR : 𝟘≤R) : -R≤clipRadius R d ∧ clipRadius R d≤R := by
  have h:=TreeR.neg_le_neg hR
  rw [neg_zero] at h
  exact ⟨le_min (TreeR.le_trans h hR) (max_left _ _),min_left _ _⟩

theorem radius_low_inner {R d x : F} (hx : -R≤x) (h : x<clipRadius R d) : x<d := by
  rcases lt_max_cases ((lt_min_iff.1 h).2) with a|a
  · exact False.elim (TreeR.not_lt_of_le hx a)
  · exact a

theorem radius_high_inner {R d x : F} (hx : x≤R) (h : clipRadius R d<x) : d<x := by
  rcases min_lt_cases h with a|a
  · exact False.elim (TreeR.not_lt_of_le hx a)
  · exact TreeR.lt_of_le_of_lt (max_right _ _) a

theorem radius_low_outer {R d x : F} (hx : x≤R) (h : x≤d) : x≤clipRadius R d :=
  le_min hx (TreeR.le_trans h (max_right _ _))

theorem radius_high_outer {R d x : F} (hx : -R≤x) (h : d≤x) : clipRadius R d≤x :=
  TreeR.le_trans (min_right _ _) (max_le hx h)

end CNNA.PaperEWaiting.ProfileRadius
