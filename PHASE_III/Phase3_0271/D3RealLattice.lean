import Phase3_0271.D3ProfileQuadratic
import LocalStar.BarycentricRealFlow

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperELag CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.RealLattice

local notation "F" => TreeR QStar
local notation "H" => c109Half
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

def posPart (x : F) : F := H*(x+absR x)
def vmax (x y : F) : F := y+posPart (x+ -y)
def vmin (x y : F) : F := -(vmax (-x) (-y))

theorem pos_part_nonneg (x : F) : 𝟘≤posPart x := by
  unfold posPart
  have h:=TreeR.add_le_add_left x (neg_le_absR x)
  rw [add_neg_cancel] at h
  have t:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h
  rwa [mul_zero] at t

theorem le_pos_part (x : F) : x≤posPart x := by
  have h:=TreeR.add_le_add_left x (le_absR x)
  have t:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h
  rwa [left_distrib,half_split] at t

theorem pos_part_of_nonneg {x : F} (h : 𝟘≤x) : posPart x=x := by
  rw [posPart,absR_of_nonneg h,left_distrib,half_split]

theorem pos_part_of_nonpos {x : F} (h : x≤𝟘) : posPart x=𝟘 := by
  rw [posPart,← absR_neg,absR_of_nonneg (nneg h),add_neg_cancel,mul_zero]

theorem max_right (x y : F) : y≤vmax x y := by
  have h:=TreeR.add_le_add_left y (pos_part_nonneg (x+ -y))
  rwa [add_zero] at h

theorem max_left (x y : F) : x≤vmax x y := by
  have h:=TreeR.add_le_add_left y (le_pos_part (x+ -y))
  rwa [add_comm y (x+ -y),add_assoc,neg_add_cancel,add_zero] at h

theorem max_of_le {x y : F} (h : x≤y) : vmax x y=y := by
  have ht:=TreeR.add_le_add_right (-y) h
  rw [add_neg_cancel] at ht
  rw [vmax,pos_part_of_nonpos ht,add_zero]

theorem max_of_ge {x y : F} (h : y≤x) : vmax x y=x := by
  rw [vmax,pos_part_of_nonneg (real_sub_nonneg h),add_comm y,add_assoc,neg_add_cancel,add_zero]

theorem max_le {x y z : F} (hx : x≤z) (hy : y≤z) : vmax x y≤z := by
  let u:=z+ -x
  let v:=z+ -y
  have hu:𝟘≤u:=real_sub_nonneg hx
  have hv:𝟘≤v:=real_sub_nonneg hy
  have eq : x+ -y=v+ -u := by
    unfold u v
    rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,add_comm]
  have h:=absR_add_le v (-u)
  rw [absR_of_nonneg hv,absR_neg,absR_of_nonneg hu,← eq] at h
  have t:=TreeR.add_le_add_left (x+ -y) h
  have eq' : (x+ -y)+(v+u)=v+v := by rw [eq,add_add_add_comm,neg_add_cancel,add_zero]
  rw [eq'] at t
  have q:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) t
  rw [left_distrib H v v,half_split] at q
  have r:=TreeR.add_le_add_left y q
  change vmax x y≤y+v at r
  rwa [show y+v=z by unfold v; rw [add_comm y,add_assoc,neg_add_cancel,add_zero]] at r

theorem min_left (x y : F) : vmin x y≤x := by
  have h:=TreeR.neg_le_neg (max_left (-x) (-y))
  rwa [neg_neg] at h

theorem min_right (x y : F) : vmin x y≤y := by
  have h:=TreeR.neg_le_neg (max_right (-x) (-y))
  rwa [neg_neg] at h

theorem le_min {x y z : F} (hx : z≤x) (hy : z≤y) : z≤vmin x y := by
  have h:=TreeR.neg_le_neg (max_le (TreeR.neg_le_neg hx) (TreeR.neg_le_neg hy))
  rwa [neg_neg] at h

theorem min_of_le {x y : F} (h : x≤y) : vmin x y=x := by
  rw [vmin,max_of_ge (TreeR.neg_le_neg h),neg_neg]

theorem min_of_ge {x y : F} (h : y≤x) : vmin x y=y := by
  rw [vmin,max_of_le (TreeR.neg_le_neg h),neg_neg]

theorem max_lt_iff {x y z : F} : vmax x y<z ↔ x<z ∧ y<z := by
  constructor
  · intro h
    exact ⟨TreeR.lt_of_le_of_lt (max_left x y) h,TreeR.lt_of_le_of_lt (max_right x y) h⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between hx
    rcases TreeR.lt_cotrans y hq with a|a
    · exact TreeR.lt_of_le_of_lt (max_le (TreeR.le_of_lt a) (TreeR.le_refl _)) hy
    · exact TreeR.lt_of_le_of_lt (max_le (TreeR.le_of_lt hq) (TreeR.le_of_lt a)) hq'

private theorem neglt {a b : F} (h : a<b) : -b< -a := by
  have t := TreeR.add_lt_add_right (-b) h
  rw [add_neg_cancel] at t
  have z := TreeR.add_lt_add_right (-a) t
  rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at z

theorem lt_min_iff {x y z : F} : z<vmin x y ↔ z<x ∧ z<y := by
  constructor
  · intro h
    exact ⟨TreeR.lt_of_lt_of_le h (min_left x y),TreeR.lt_of_lt_of_le h (min_right x y)⟩
  · rintro ⟨h1,h2⟩
    have t: vmax (-x) (-y)< -z := max_lt_iff.2 ⟨neglt h1,neglt h2⟩
    have u:=neglt t
    rwa [neg_neg] at u

theorem lt_max_cases {x y z : F} (h : z<vmax x y) : z<x ∨ z<y := by
  obtain ⟨q,hq,hq'⟩:=TreeR.exists_rat_between h
  rcases TreeR.lt_cotrans x hq with h1|h1
  · exact Or.inl h1
  · rcases TreeR.lt_cotrans y hq with h2|h2
    · exact Or.inr h2
    · exact False.elim (TreeR.not_lt_of_le (max_le (TreeR.le_of_lt h1) (TreeR.le_of_lt h2)) hq')

theorem min_lt_cases {x y z : F} (h : vmin x y<z) : x<z ∨ y<z := by
  have h': -z<vmax (-x) (-y) := by
    have t:=neglt h
    unfold vmin at t
    rwa [neg_neg] at t
  rcases lt_max_cases h' with a|a
  · left; have t:=neglt a; rwa [neg_neg,neg_neg] at t
  · right; have t:=neglt a; rwa [neg_neg,neg_neg] at t

def clipUnit (x : F) : F := vmin 𝟙 (vmax 𝟘 x)
theorem clip_unit_range (x : F) : 𝟘≤clipUnit x ∧ clipUnit x≤𝟙 :=
    ⟨le_min (TreeR.le_of_lt TreeR.zero_lt_one) (max_left 𝟘 x),min_left _ _⟩

theorem clip_unit_inside {x : F} (hx : 𝟘≤x) (hy : x≤𝟙) : clipUnit x=x := by
  rw [clipUnit,max_of_le hx,min_of_ge hy]

def Near (x y e : F) : Prop := x≤y+e ∧ y≤x+e

theorem near_symm {x y e : F} (h : Near x y e) : Near y x e := ⟨h.2,h.1⟩

theorem near_self (x e : F) (h : 𝟘≤e) : Near x x e := by
  have z:=TreeR.add_le_add_left x h
  rw [add_zero] at z
  exact ⟨z,z⟩

theorem near_weaken {x y e d : F} (h : Near x y e) (hd : e≤d) : Near x y d :=
  ⟨TreeR.le_trans h.1 (TreeR.add_le_add_left _ hd),TreeR.le_trans h.2 (TreeR.add_le_add_left _ hd)⟩

theorem near_add {a b c d e t : F} (h : Near a b e) (g : Near c d t) :
    Near (a+c) (b+d) (e+t) := by
  have h1:=TreeR.add_le_add h.1 g.1
  have h2:=TreeR.add_le_add h.2 g.2
  rw [add_add_add_comm] at h1 h2
  exact ⟨h1,h2⟩

theorem near_neg {a b e : F} (h : Near a b e) : Near (-a) (-b) e := by
  constructor
  · have t:=TreeR.neg_le_neg h.2
    rw [neg_add] at t
    have u:=TreeR.add_le_add_right e t
    rwa [add_assoc,neg_add_cancel,add_zero] at u
  · have t:=TreeR.neg_le_neg h.1
    rw [neg_add] at t
    have u:=TreeR.add_le_add_right e t
    rwa [add_assoc,neg_add_cancel,add_zero] at u

theorem near_max {a b c d e : F} (h : Near a b e) (g : Near c d e) :
    Near (vmax a c) (vmax b d) e := by
  exact ⟨max_le (TreeR.le_trans h.1 (TreeR.add_le_add_right e (max_left b d)))
      (TreeR.le_trans g.1 (TreeR.add_le_add_right e (max_right b d))),
    max_le (TreeR.le_trans h.2 (TreeR.add_le_add_right e (max_left a c)))
      (TreeR.le_trans g.2 (TreeR.add_le_add_right e (max_right a c)))⟩

theorem near_min {a b c d e : F} (h : Near a b e) (g : Near c d e) :
    Near (vmin a c) (vmin b d) e := near_neg (near_max (near_neg h) (near_neg g))

theorem near_sub {a b c d e t : F} (h : Near a b e) (g : Near c d t) :
    Near (a+ -c) (b+ -d) (e+t) := near_add h (near_neg g)

theorem near_trans {a b c e t : F} (h : Near a b e) (g : Near b c t) :
    Near a c (e+t) := by
  have h1:=TreeR.le_trans h.1 (TreeR.add_le_add_right e g.1)
  have h2:=TreeR.le_trans g.2 (TreeR.add_le_add_right t h.2)
  rw [add_assoc,add_comm t e] at h1
  rw [add_assoc] at h2
  exact ⟨h1,h2⟩

end CNNA.PaperEWaiting.RealLattice
