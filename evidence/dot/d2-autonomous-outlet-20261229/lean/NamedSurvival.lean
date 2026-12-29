import SurvivalInverse

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NativeEuler CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.SurvivalInverse
namespace CNNA.NamedSurvival
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "E" => (fun k => (ofQ (eps (K := Q) k) : F))

def majorant (c : CSeq Q) : Q := abs (approxAt c o)+𝟙

theorem majorant_one (c : CSeq Q) : 𝟙≤majorant c := by
  unfold majorant
  have h := TOField.add_le_add_right (𝟙:Q) (TOField.abs_nonneg (approxAt c o))
  rwa [zero_add] at h

theorem majorant_pos (c : CSeq Q) : 𝟘<majorant c :=
  TOField.lt_of_lt_of_le TOField.zero_lt_one (majorant_one c)

theorem majorant_bound (c : CSeq Q) : mkR c≤ofQ (majorant c) := by
  have h := (approxAt_close c o).1
  rw [eps_zero,ofQ_one] at h
  have h' := ofQ_le_ofQ (TOField.le_abs_self (approxAt c o))
  rw [← ofQ_one,← ofQ_add] at h
  exact TreeR.le_trans h (ofQ_le_ofQ (TOField.add_le_add_right _ (TOField.le_abs_self _)))

def precision (c : CSeq Q) : TreeN := epsIndex (inv (majorant c*majorant c))

theorem precision_bound (c : CSeq Q) : ofQ (majorant c*majorant c)*E (precision c)≤𝟙 := by
  have hp := TOField.mul_pos (majorant_pos c) (majorant_pos c)
  have he := eps_epsIndex_lt (TOField.inv_pos hp)
  change eps (K := Q) (precision c)<inv (majorant c*majorant c) at he
  have hh := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hp) (TOField.le_of_lt he)
  rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hp)] at hh
  rw [← ofQ_mul,← ofQ_one]
  exact ofQ_le_ofQ hh

theorem named_square_bound (c : CSeq Q) (hc : 𝟘≤mkR c) :
    mkR c*mkR c≤ofQ (majorant c*majorant c) := by
  have h := TreeR.mul_le_mul_of_nonneg_left hc (majorant_bound c)
  have h' := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans hc (majorant_bound c)) (majorant_bound c)
  rw [← ofQ_mul] at h'
  rw [mul_comm (mkR c) (ofQ (majorant c))] at h
  exact TreeR.le_trans h h'

theorem named_bound_square (c : CSeq Q) : mkR c≤ofQ (majorant c*majorant c) := by
  have h := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (majorant_pos c)) (majorant_one c)
  rw [mul_one] at h
  exact TreeR.le_trans (majorant_bound c) (ofQ_le_ofQ h)

theorem named_threshold (c : CSeq Q) (hc : 𝟘≤mkR c) {i : TreeN} (hi : L (precision c) i) :
    mkR c*E i≤𝟙 := by
  have he := ofQ_le_ofQ (eps_le_eps (K := Q) hi)
  have h := TreeR.mul_le_mul_of_nonneg_left hc he
  have h' := TreeR.mul_le_mul_of_nonneg_left (ofQ_le_ofQ (eps_nonneg (K := Q) (precision c))) (named_bound_square c)
  rw [mul_comm (E (precision c)) (mkR c),mul_comm (E (precision c))] at h'
  exact TreeR.le_trans h (TreeR.le_trans h' (precision_bound c))

theorem named_error (c : CSeq Q) (hc : 𝟘≤mkR c) {i k : TreeN} (hi : L (precision c+k) i) :
    mkR c*mkR c*E i≤E k := by
  have h := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg (mkR c))
    (ofQ_le_ofQ (eps_le_eps (K := Q) hi))
  rw [eps_add,ofQ_mul,← mul_assoc] at h
  have hs := TreeR.mul_le_mul_of_nonneg_left (ofQ_le_ofQ (eps_nonneg (K := Q) (precision c))) (named_square_bound c hc)
  rw [mul_comm (E (precision c)),mul_comm (E (precision c))] at hs
  have hp := TreeR.le_trans hs (precision_bound c)
  have hh := TreeR.mul_le_mul_of_nonneg_left (ofQ_le_ofQ (eps_nonneg (K := Q) k)) hp
  rw [mul_comm (E k),mul_one] at hh
  exact TreeR.le_trans h hh

theorem named_cauchy (c : CSeq Q) (hc : 𝟘≤mkR c) :
    RCauchyMod (euler (mkR c)) (fun k => precision c+k) := by
  intro k i j hi hj
  have h := compare ((mkR c)*E i) ((mkR c)*E j) 𝟘
      (c109_mul_nonneg hc (by rw [← ofQ_zero]; exact ofQ_le_ofQ (eps_nonneg _)))
      (named_threshold c hc (TreeN.le_trans (TreeN.le_add (precision c) k) hi))
      (c109_mul_nonneg hc (by rw [← ofQ_zero]; exact ofQ_le_ofQ (eps_nonneg _)))
      (named_threshold c hc (TreeN.le_trans (TreeN.le_add (precision c) k) hj))
      (TreeR.le_refl _) (twoPow i) (twoPow j)
      (by rw [exact_count,exact_count,add_zero]; exact TreeR.le_refl _)
  rw [add_zero,exact_error] at h
  exact TreeR.le_trans h (TreeR.add_le_add_left _ (named_error c hc hj))

def expTower (c : CSeq Q) (hc : 𝟘≤mkR c) : TrackedCauchyTower Q where
  r := eulerName c
  ν k := precision c+k
  cauchy k i j hi hj := by
    rw [euler_name,euler_name]
    exact named_cauchy c hc k i j hi hj

def expName (c : CSeq Q) (hc : 𝟘≤mkR c) : CSeq Q := (expTower c hc).diagSeq

theorem exp_name_spec (c : CSeq Q) (hc : 𝟘≤mkR c) : ExpNeg (mkR c) (mkR (expName c hc)) := by
  have h := (expTower c hc).tower_converges
  change ConvergesTo (fun i => mkR (eulerName c i)) (mkR (expName c hc)) at h
  have he : (fun i => mkR (eulerName c i))=euler (mkR c) := funext (euler_name c)
  rw [he] at h
  exact h

end CNNA.NamedSurvival
