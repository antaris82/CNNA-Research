import FiniteSuccessorFloor

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.SuccessorDenominatorFloor
open FiniteSuccessorFloor LocalStar.PolyId SuccessorRationalReduction

private theorem one_le_square_integer (z : TreeZ) (hz : z ≠ 𝟘) :
    (𝟙 : QStar) ≤ TreeQ.ofZ (z*z) := by
  have sqNonneg : TreeZ.NonNeg (z*z) := by
    rcases TreeZ.nonNeg_or_neg_nonNeg z with h | h
    · exact TreeZ.nonNeg_mul h h
    · have hh := TreeZ.nonNeg_mul h h
      rw [neg_mul_neg] at hh
      exact hh
  have sqNe := TreeZ.mul_ne_zero hz hz
  have he := TreeZ.nonNeg_eq sqNonneg
  have hp : (z*z).pos ≠ TreeN.zero := by
    intro hz'
    rw [hz', TreeZ.ofN_zero] at he
    exact sqNe he
  rw [he]
  have hl : TreeN.PathLE TreeN.one (z*z).pos :=
    TreeN.succ_le_of_lt (TreeN.pos_of_ne_zero hp)
  exact TreeQ.ofZ_le (TreeZ.ofN_le_ofN hl)

def OnGrid (D q : QStar) : Prop :=
  ∃ z : TreeZ, D * q = TreeQ.ofZ z

theorem grid_mul {D A q a : QStar} (hq : OnGrid D q) (ha : OnGrid A a) :
    OnGrid (D*A) (q*a) := by
  obtain ⟨u, hu⟩ := hq
  obtain ⟨v, hv⟩ := ha
  exact ⟨u*v, by rw [← mul_mul_mul_comm,hu,hv,TreeQ.ofZ_mul]⟩

theorem grid_add {D q a : QStar} (hq : OnGrid D q) (ha : OnGrid D a) :
    OnGrid D (q+a) := by
  obtain ⟨u, hu⟩ := hq
  obtain ⟨v, hv⟩ := ha
  exact ⟨u+v, by rw [left_distrib,hu,hv,TreeQ.ofZ_add]⟩

theorem grid_enlarge {D q : QStar} (hq : OnGrid D q) (k : TreeZ) :
    OnGrid (TreeQ.ofZ k * D) q := by
  obtain ⟨u, hu⟩ := hq
  exact ⟨k*u, by rw [mul_assoc,hu,TreeQ.ofZ_mul]⟩

theorem grid_zero (D : QStar) : OnGrid D 𝟘 :=
  ⟨𝟘, by rw [mul_zero]; rfl⟩

theorem grid_sum {ι : Type} (D : QStar) (L : List ι) (f : ι → QStar)
    (h : ∀ i ∈ L, OnGrid D (f i)) : OnGrid D (LocalStar.sumL L f) := by
  induction L with
  | nil => exact grid_zero D
  | cons a L ih =>
    exact grid_add (h a (List.Mem.head _)) (ih (fun i hi => h i (List.Mem.tail _ hi)))

def coordStep {ι : Type} (L : List ι) (M : ι → ι → QStar) (u : ι → QStar) (i : ι) : QStar :=
  LocalStar.sumL L (fun j => M i j * u j)

theorem grid_step {ι : Type} (L : List ι) (D K : QStar) (M : ι → ι → QStar)
    (u : ι → QStar) (hm : ∀ i ∈ L, ∀ j ∈ L, OnGrid K (M i j))
    (hu : ∀ j ∈ L, OnGrid D (u j)) :
    ∀ i ∈ L, OnGrid (K*D) (coordStep L M u i) :=
  fun i hi => grid_sum _ _ _ (fun j hj => grid_mul (hm i hi j hj) (hu j hj))

def coordWord {ι : Type} (L : List ι) (u : ι → QStar) : List (ι → ι → QStar) → ι → QStar
  | [] => u
  | M::w => coordStep L M (coordWord L u w)

def wordGrid {ι : Type} (D K : QStar) : List (ι → ι → QStar) → QStar
  | [] => D
  | _::w => K * wordGrid D K w

theorem grid_coord_word {ι : Type} (L : List ι) (D K : QStar) (u : ι → QStar)
    (w : List (ι → ι → QStar))
    (hm : ∀ M ∈ w, ∀ i ∈ L, ∀ j ∈ L, OnGrid K (M i j))
    (hu : ∀ j ∈ L, OnGrid D (u j)) :
    ∀ i ∈ L, OnGrid (wordGrid D K w) (coordWord L u w i) := by
  induction w with
  | nil => exact hu
  | cons M w ih =>
    exact grid_step L _ _ M _ (hm M (List.Mem.head _))
      (ih fun N hN => hm N (List.Mem.tail _ hN))

theorem residual_cleared_square (b : TreeN) (q D : QStar) (z : TreeZ) (hD : D ≠ 𝟘)
    (h : D * residual b q = TreeQ.ofZ z) :
    (𝟙 : QStar) ≤ (D * residual b q) * (D * residual b q) := by
  have hz : z ≠ 𝟘 := by
    intro e
    rw [e] at h
    have e0 : (TreeQ.ofZ (𝟘 : TreeZ) : QStar) = 𝟘 := rfl
    rw [e0] at h
    exact TField.mul_ne_zero' hD (residual_nonzero b q) h
  rw [h, ← TreeQ.ofZ_mul]
  exact one_le_square_integer z hz

local notation "N" => OmegaNode TreeN.zero
local notation "E" => omegaHaarCompletion_energy
local notation "C" => r164EdgeCoord
local notation "Diff" => omegaHaarCompletion_difference
local notation "F" => TreeR QStar

theorem actual_cleared_weighted_floor (p : N) (b : TreeN) (c : Child (r248Arity b))
    (w : List OmegaHaarAnchorIndex) (q D : QStar) (z : TreeZ) (hD : D ≠ 𝟘)
    (hr : C p (p3psWord p w (rawDetail p b c)) (SuccessorSupport.selectedEdge p b c) = ofQ q)
    (hz : D * residual b q = TreeQ.ofZ z) :
    let x := p3psWord p w (start p b c)
    let y := target p b c
    let e := SuccessorSupport.selectedEdge p b c
    let k := ofQ D * (weight b * (C p x e + C p y e))
    (𝟙 : F) ≤ (k*k) * E p (Diff p x y) := by
  intro x y e k
  have he : ofQ (D * residual b q) = k * (C p x e + -(C p y e)) := by
    have hu := residual_real p b c w q hr
    change ofQ (residual b q) = weight b * (C p x e * C p x e + -(C p y e * C p y e)) at hu
    rw [ofQ_mul, hu]
    let a := PE.var TreeN.zero
    let y := PE.var TreeN.one
    let h := PE.var TreeN.two
    let d := PE.var (TreeN.succ TreeN.two)
    have hc : polyCheck (d*(h*(a*a + -(y*y)))) ((d*(h*(a+y)))*(a+ -y)) = true := by
      decide +kernel
    exact polyCheck_sound (lookup [C p x e,C p (target p b c) e,weight b,ofQ D]) hc
  have hC : C p (Diff p x y) e = C p x e + -(C p y e) :=
    omegaHaarCompletion_pair_difference_left p x y (r163EdgeUnit p e)
  have hE := p3_edge_coord_energy_le p (Diff p x y) e
  have h₀ := TreeR.ofQ_le_ofQ (residual_cleared_square b q D z hD hz)
  rw [ofQ_one,ofQ_mul,he,← hC,mul_mul_mul_comm] at h₀
  exact TreeR.le_trans h₀ (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg k) hE)

end LocalStar.Rootless.SuccessorDenominatorFloor
