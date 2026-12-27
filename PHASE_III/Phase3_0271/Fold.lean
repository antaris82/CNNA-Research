import Phase3_0271.SpaceMetric

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.PaperESpace

local notation "F" => TreeR QStar
local notation "Z" => TreeZ
local notation "zN" => TreeZ.ofN
local notation "num" => (TreeR.natR : TreeN → F)
local infix:50 " ≼ " => TreeZ.LE

def Causal (f : Z → F) : Prop :=
  ∀ x y, x ≼ y → f x ≤ f y ∧ f y + -f x ≤ ofZR y + -ofZR x

private def Mild (f : Z → Z) : Prop :=
  ∀ x y, x ≼ y → f x ≼ f y ∧ (f y + -f x) ≼ (y + -x)

private theorem other {x y : Z} (h : ¬ x ≼ y) : y ≼ x :=
  (TreeZ.le_total x y).resolve_left h

private theorem inc {x y : Z} (h : x ≼ y) : 𝟘 ≼ (y + -x) := by
  have t := TreeZ.add_le_add_right (-x) h
  rwa [add_neg_cancel] at t

def roof (a x : Z) := if x ≼ a then x else a
def floorAt (a x : Z) := if a ≼ x then x else a

private theorem roof_ok (a : Z) : Mild (roof a) := by
  intro x y h
  unfold roof
  by_cases k : y ≼ a
  · rw [ite_eq_left k,ite_eq_left (TreeZ.le_trans h k)]
    exact ⟨h,TreeZ.le_refl _⟩
  rw [ite_eq_right k]
  by_cases g : x ≼ a
  · rw [ite_eq_left g]
    exact ⟨g,TreeZ.add_le_add_right _ (other k)⟩
  rw [ite_eq_right g,add_neg_cancel]
  exact ⟨TreeZ.le_refl _,inc h⟩

private theorem floor_ok (a : Z) : Mild (floorAt a) := by
  intro x y h
  unfold floorAt
  by_cases k : a ≼ x
  · rw [ite_eq_left k,ite_eq_left (TreeZ.le_trans k h)]
    exact ⟨h,TreeZ.le_refl _⟩
  rw [ite_eq_right k]
  by_cases g : a ≼ y
  · rw [ite_eq_left g]
    exact ⟨g,TreeZ.add_le_add_left _ (TreeZ.neg_le_neg (other k))⟩
  rw [ite_eq_right g,add_neg_cancel]
  exact ⟨TreeZ.le_refl _,inc h⟩

private theorem residual {g : Z → Z} (hg : Mild g) : Mild (fun j => j + -g j) := by
  intro x y h
  obtain ⟨p,q⟩ := hg x y h
  have u := TreeZ.add_le_add_right (x + -g y) q
  rw [add_add_add_comm,add_comm (g y),add_comm (-g x),add_assoc x,
    ← add_assoc (g y),add_neg_cancel,zero_add,add_assoc y,← add_assoc (-x),neg_add_cancel,zero_add] at u
  refine ⟨u,?_⟩
  rw [neg_add,neg_neg,add_add_add_comm]
  have v := TreeZ.add_le_add_left (-g y) p
  rw [neg_add_cancel] at v
  have t := TreeZ.add_le_add_left (y + -x) v
  rwa [add_zero] at t

theorem embed {x y : Z} (h : x ≼ y) : ofZR x ≤ ofZR y :=
  TreeR.ofQ_le_ofQ (TreeQ.ofZ_le h)

theorem emb_zero : ofZR 𝟘 = 𝟘 := by
  rw [← TreeZ.ofN_zero,← natR_eq_ofZR,natR_zero]

theorem emb_neg (x : Z) : ofZR (-x) = -ofZR x := by
  apply CRing.add_left_cancel (a := ofZR x)
  rw [← ofZR_add,add_neg_cancel,add_neg_cancel,emb_zero]

private theorem cast_gap {a b x y : Z} (h : (a + -b) ≼ (x + -y)) :
    ofZR a + -ofZR b ≤ ofZR x + -ofZR y := by
  have t := embed h
  rw [ofZR_add,emb_neg,ofZR_add,emb_neg] at t
  exact t

def fold (a b j : Z) : F := ofZR (j + -floorAt a (roof b j))

theorem fold_causal (a b : Z) : Causal (fold a b) := by
  have e : Mild (fun j => floorAt a (roof b j)) := by
    intro x y h
    obtain ⟨p,q⟩ := roof_ok b x y h
    obtain ⟨u,v⟩ := floor_ok a _ _ p
    exact ⟨u,TreeZ.le_trans v q⟩
  intro x y h
  obtain ⟨p,q⟩ := residual e x y h
  refine ⟨embed p,?_⟩
  exact cast_gap q

theorem left {a b j : Z} (h : j ≼ a) (k : a ≼ b) :
    fold a b j = ofZR j + -ofZR a := by
  unfold fold floorAt roof
  rw [ite_eq_left (TreeZ.le_trans h k)]
  have t : (if a ≼ j then j else a) = a := by
    split
    · exact TreeZ.le_antisymm h (by assumption)
    · rfl
  rw [t,ofZR_add,emb_neg]

theorem middle {a b j : Z} (h : a ≼ j) (k : j ≼ b) : fold a b j = 𝟘 := by
  unfold fold floorAt roof
  rw [ite_eq_left k,ite_eq_left h,add_neg_cancel,emb_zero]

theorem right {a b j : Z} (h : a ≼ b) (k : b ≼ j) :
    fold a b j = ofZR j + -ofZR b := by
  have t : roof b j = b := by
    unfold roof
    split
    · exact TreeZ.le_antisymm (by assumption) k
    · rfl
  unfold fold floorAt
  rw [t,ite_eq_left h,ofZR_add,emb_neg]

theorem zpos (d : TreeN) : (𝟘 : Z) ≼ zN d := by
  rw [← TreeZ.ofN_zero]
  exact TreeZ.ofN_le_ofN (TreeN.zero_le _)

theorem zneg (d : TreeN) : -zN d ≼ (𝟘 : Z) := by
  have e := TreeZ.neg_le_neg (zpos d)
  rwa [neg_zero] at e

end CNNA.PaperESpace
