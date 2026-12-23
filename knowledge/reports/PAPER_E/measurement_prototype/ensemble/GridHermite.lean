import ActualReturns
import LagCesaro

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperECalibration CNNA.LocalGate CNNA.PaperELag
namespace CNNA.PaperEGrid

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "cn" => (natCast : TreeN → QStar)
set_option maxHeartbeats 600000

/-- A monotone zero/one step sampled on the integer lattice. No continuity
or decision procedure for the real cut is assumed. -/
theorem count_cut (f : TreeN → F) (d : F) (hd : 𝟘 < d) (n : TreeN)
    (h : ∀ j, Lt j n → (f j = 𝟘 ∧ num j < d) ∨ (f j = 𝟙 ∧ d ≤ num j)) :
    𝟘 ≤ total f n ∧ (total f n = 𝟘 ∨ total f n+d ≤ num n) ∧
      num n < total f n+d+𝟙 := by
  induction n with
  | nil =>
    change 𝟘 ≤ (𝟘 : F) ∧ ((𝟘 : F) = 𝟘 ∨ 𝟘+d ≤ num o) ∧ num o < 𝟘+d+𝟙
    rw [zero_add]
    refine ⟨TreeR.le_refl _,Or.inl rfl,?_⟩
    rw [show num o = 𝟘 from rfl]
    have a := pluslt hd (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
    rwa [zero_add] at a
  | cons b n ih =>
    cases b
    change ∀ j, Lt j (s n) → _ at h
    obtain ⟨hn,ha,hb⟩ := ih (fun j hj => h j (TreeN.lt_trans hj (TreeN.lt_succ_self n)))
    change 𝟘 ≤ total f (s n) ∧ (total f (s n) = 𝟘 ∨ total f (s n)+d ≤ num (s n)) ∧ num (s n) < total f (s n)+d+𝟙
    rw [total_next,next_num]
    rcases h n (TreeN.lt_succ_self n) with ⟨hz,hl⟩ | ⟨hi,hl⟩
    · have hzero : total f n = 𝟘 := by
        rcases ha with a|a
        · exact a
        · have g := TreeR.add_le_add_right d hn
          rw [zero_add] at g
          exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans g a) hl)
      rw [hz,add_zero,hzero,zero_add]
      exact ⟨TreeR.le_refl _,Or.inl rfl,TreeR.add_lt_add_right _ hl⟩
    · have hu : total f n+d ≤ num n := by
        rcases ha with a|a
        · rwa [a,zero_add]
        · exact a
      rw [hi,add_right_comm (total f n) 𝟙 d]
      have hpos := TreeR.add_le_add hn (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
      rw [zero_add] at hpos
      exact ⟨hpos,Or.inr (TreeR.add_le_add_right _ hu),TreeR.add_lt_add_right _ hb⟩

def Reads (n : TreeN) (x ρ : F) (A : TreeN → TreeN) : Prop :=
  ∀ j, Lt j n → Cell 𝟙 (x+num j*ρ) (A j)

theorem load_range {n j : TreeN} {ρ : F} (hp : 𝟘 < ρ) (he : num n*ρ = 𝟙)
    (hj : Lt j n) : 𝟘 ≤ num j*ρ ∧ num j*ρ < 𝟙 := by
  have a : 𝟘 ≤ num j := cast_le (TreeN.zero_le j)
  have b : num j < num n := ofQ_lt_ofQ (TOField.natCast_lt hj)
  have g := TreeR.mul_lt_mul_of_pos_left hp b
  rw [mul_comm ρ,mul_comm ρ,he] at g
  exact ⟨r84C_mul_nonneg a (TreeR.le_of_lt hp),g⟩

theorem grid_cut {n : TreeN} {x ρ : F} {A : TreeN → TreeN}
    (hn : Lt o n) (hp : 𝟘 < ρ) (he : num n*ρ = 𝟙) (h : Reads n x ρ A)
    (j : TreeN) (hj : Lt j n) :
    (num (A j)+ -num (A o) = 𝟘 ∧ num j < num n*((num (A o)+𝟙)+ -x)) ∨
    (num (A j)+ -num (A o) = 𝟙 ∧ num n*((num (A o)+𝟙)+ -x) ≤ num j) := by
  have a := h o hn
  rw [show num o = 𝟘 from rfl,zero_mul,add_zero] at a
  have b := h j hj
  have c := load_range hp he hj
  have hpos : 𝟘 < num n := ofQ_lt_ofQ (TOField.natCast_lt hn)
  have id : num n*(num j*ρ) = num j := by rw [mul_left_comm,he,mul_one]
  rcases increments TreeR.zero_lt_one rfl ⟨c.1,TreeR.le_of_lt c.2⟩
      ((cell_iff _ _ _).mp a) ((cell_iff _ _ _).mp b) with h0|h1
  · have g := b.2
    rw [h0,mul_one,next_num,add_comm x] at g
    have gg := TreeR.mul_lt_mul_of_pos_left hpos (TreeR.add_lt_add_right (-x) g)
    rw [add_assoc (num j*ρ),add_neg_cancel,add_zero,id] at gg
    exact Or.inl ⟨by rw [h0,add_neg_cancel],gg⟩
  · have g := b.1
    rw [h1,mul_one,TreeR.natR_add,TreeR.natR_one,add_comm x] at g
    have gg := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hpos)
      (TreeR.add_le_add_right (-x) g)
    rw [add_assoc (num j*ρ),add_neg_cancel,add_zero,id] at gg
    exact Or.inr ⟨by rw [h1,TreeR.natR_add,TreeR.natR_one,add_right_comm,
      add_neg_cancel,zero_add],gg⟩

/-- Exact Hermite identity in floor-cell form, valid even at grid ties. -/
theorem hermite {n : TreeN} {x ρ : F} {A : TreeN → TreeN}
    (hn : Lt o n) (hp : 𝟘 < ρ) (he : num n*ρ = 𝟙) (h : Reads n x ρ A) :
    total (fun j => num (A j)) n ≤ num n*x ∧
    num n*x < total (fun j => num (A j)) n + 𝟙 := by
  let d := num n*((num (A o)+𝟙)+ -x)
  let f := fun j => num (A j)+ -num (A o)
  have a := h o hn
  unfold Cell at a
  rw [show num o = 𝟘 from rfl,zero_mul,add_zero,mul_one,mul_one,next_num] at a
  have hpos : 𝟘 < num n := ofQ_lt_ofQ (TOField.natCast_lt hn)
  have hd : 𝟘 < d := TreeR.mul_pos hpos (ltgap.mpr a.2)
  have hu : d ≤ num n := by
    have g : num (A o)+𝟙+ -x ≤ 𝟙 := suble.mpr (by
      rw [add_comm 𝟙 x]
      exact TreeR.add_le_add_right _ a.1)
    have gg := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hpos) g
    rw [mul_one] at gg
    exact gg
  obtain ⟨_,ha,hb⟩ := count_cut f d hd n (grid_cut hn hp he h)
  have hc : total f n+d ≤ num n := by
    rcases ha with e|e
    · rwa [e,zero_add]
    · exact e
  have id : total f n+d = total (fun j => num (A j)) n + -(num n*x) + num n := by
    unfold f d
    rw [total_add,total_const,mul_neg,left_distrib,left_distrib,mul_one,mul_neg,
      add_assoc,← add_assoc (-(num n*num (A o))),← add_assoc (-(num n*num (A o))),
      neg_add_cancel,zero_add,add_comm (num n) (-(num n*x)),← add_assoc]
  rw [id] at hc hb
  constructor
  · have g := TreeR.add_le_add_right (-num n) hc
    rw [add_assoc _ (num n),add_neg_cancel,add_zero] at g
    have gg := suble.mp g
    rwa [zero_add] at gg
  · have g := TreeR.add_lt_add_right (-num n) hb
    rw [add_neg_cancel,add_right_comm _ (num n) 𝟙,add_assoc _ (num n),add_neg_cancel,add_zero,
      add_right_comm _ (-(num n*x)) 𝟙] at g
    exact ltgap.mp g

end CNNA.PaperEGrid
