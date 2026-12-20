import Phase3_0227.CL225StarTail
import Rootless_Global.G566HaarCommutatorEnergyBound

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless

namespace LocalStar.Rootless.ParentClockMinimax

open StarBound StarStride

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "G" => omegaHaarCompletion_neg
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "Q" => r249Base

def observed (p : N) (k : TreeN) (x : H p) : H p := P p (Q p k) x

def reading (p : N) (k m n : TreeN) (x : H p) : H p :=
  observed p k (orbit p k m n x)

def fits (p : N) (k m n : TreeN) (e : F) (predict : H p → H p) : Prop :=
  ∀ x, E p x ≤ 𝟙 → E p (D p (reading p k m n x) (predict (observed p k x))) ≤ e

private theorem zero_sub (p : N) (x : H p) : D p (Z p) x = G p x := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
    zero_add,omegaHaarCompletion_pair_neg_right]

private theorem add_eq_sub_neg (p : N) (a b : H p) : A p a b = D p b (G p a) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_neg_right,neg_neg,add_comm]

private theorem orbit_zero (p : N) (k m n : TreeN) : orbit p k m n (Z p) = Z p := by
  have h := orbit_difference p k m n (Z p) (Z p)
  rw [(omegaHaarCompletion_difference_zero_iff p (Z p) (Z p)).mpr rfl,
    (omegaHaarCompletion_difference_zero_iff p (orbit p k m n (Z p))
      (orbit p k m n (Z p))).mpr rfl] at h
  exact h

theorem reading_neg (p : N) (k m n : TreeN) (x : H p) :
    reading p k m n (G p x) = G p (reading p k m n x) := by
  unfold reading observed
  rw [← zero_sub p x,orbit_difference,orbit_zero,zero_sub,omegaHaarCompletion_reminimize_neg]

private theorem double_cancel_le {x y : F} (h : x+x ≤ y+y) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro hl
  have h₁ := TreeR.add_lt_add_right y hl
  have h₂ := TreeR.add_lt_add_right x hl
  rw [add_comm y x] at h₂
  exact TreeR.not_lt_of_le h (TreeR.lt_trans h₁ h₂)

theorem signed_error_sum (p : N) (a b : H p) :
    E p (D p a b) + E p (D p (G p a) b) =
      (E p a + E p a) + (E p b + E p b) := by
  rw [r87C_difference_swap p b (G p a),r87C_energy_neg,← add_eq_sub_neg]
  exact omegaHaarCompletion_parallelogram p a b

theorem lower_bound (p : N) (k m n : TreeN) (hkm : TreeN.PathLT k m) (e : F)
    (predict : H p → H p) (h : fits p k m n e predict) :
    leakage k m n ≤ e := by
  obtain ⟨x,hx,he,ha⟩ := hidden_sharp p k m hkm
  have h₁ := h x (by rw [he]; exact TreeR.le_refl _)
  have he' : E p (G p x) = 𝟙 := (r87C_energy_neg p x).trans he
  have h₂ := h (G p x) (by rw [he']; exact TreeR.le_refl _)
  have hx' : observed p k (G p x) = Z p := by
    unfold observed
    rw [omegaHaarCompletion_reminimize_neg,hx]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero]
  have hx₀ : observed p k x = Z p := hx
  rw [hx₀] at h₁
  rw [hx',reading_neg] at h₂
  have hh := TreeR.add_le_add h₁ h₂
  rw [signed_error_sum,show E p (reading p k m n x) = leakage k m n from ha n] at hh
  have hn := omegaHaarCompletion_energy_nonneg p (predict (Z p))
  apply double_cancel_le
  apply TreeR.le_trans _ hh
  have hz := TreeR.add_le_add_left (leakage k m n + leakage k m n) (TreeR.add_le_add hn hn)
  rwa [add_zero,add_zero] at hz

theorem upper_bound (p : N) (k m n : TreeN) (hkm : TreeN.PathLT k m) :
    fits p k m n (leakage k m n) (reading p k m n) := by
  intro x hx
  have h := prediction_bound p k m hkm x n
  have hp := omegaHaarCompletion_reminimize_pythagoras p (Q p k) x
  have hq : E p (D p x (observed p k x)) ≤ E p x := by
    rw [hp]
    change E p (omegaHaarCompletion_residual p (Q p k) x) ≤ _
    have hz := TreeR.add_le_add_right (E p (omegaHaarCompletion_residual p (Q p k) x))
      (omegaHaarCompletion_energy_nonneg p (observed p k x))
    rwa [zero_add] at hz
  have hl := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (weight k m n))
    (TreeR.le_of_lt (delta_pos k m hkm))
  rw [mul_zero] at hl
  have hs := TreeR.mul_le_mul_of_nonneg_left hl (TreeR.le_trans hq hx)
  rw [mul_one] at hs
  exact TreeR.le_trans h hs

theorem optimal_iff (p : N) (k m n : TreeN) (hkm : TreeN.PathLT k m) (e : F) :
    (∃ predict : H p → H p, fits p k m n e predict) ↔ leakage k m n ≤ e := by
  constructor
  · rintro ⟨predict,h⟩
    exact lower_bound p k m n hkm e predict h
  · intro he
    exact ⟨reading p k m n,fun x hx => TreeR.le_trans (upper_bound p k m n hkm x hx) he⟩

theorem unit_cap (p : N) (k m n : TreeN) (hkm : TreeN.PathLT k m) :
    leakage k m n ≤ 𝟙 := by
  obtain ⟨x,_,hx,ha⟩ := hidden_sharp p k m hkm
  rw [← ha n]
  apply TreeR.le_trans (omegaHaarCompletion_reminimize_energy_le p (Q p k) _)
  rw [← omegaHaarCompletion_pair_self,StarTail.orbit_pair,omegaHaarCompletion_pair_self,hx]
  exact TreeR.le_refl _

def movingBudget (k m n : TreeN) : F :=
  (StarTail.count n * StarTail.count n) * ((omegaRealTwo*omegaRealTwo)*delta k m)

theorem moving_vanish (p : N) (M S : TreeN → TreeN) (hM : ∀ k, TreeN.PathLT k (M k))
    (h : TreeR.ConvergesTo (fun k => movingBudget k (M k) (S k)) 𝟘) :
    TreeR.ConvergesTo (fun k => leakage k (M k) (S k)) 𝟘 := by
  intro i
  obtain ⟨K,hK⟩ := h i
  refine ⟨K,fun k hk => ⟨?_,?_⟩⟩
  · exact TreeR.le_trans (StarTail.leakage_bound k (M k) (S k) (hM k)) (hK k hk).left
  · obtain ⟨x,_,_,ha⟩ := hidden_sharp p k (M k) (hM k)
    dsimp only
    rw [← ha (S k)]
    have hh := TreeR.add_le_add (omegaHaarCompletion_energy_nonneg p (reading p k (M k) (S k) x))
      (TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps i))
    rwa [add_zero] at hh


end LocalStar.Rootless.ParentClockMinimax
