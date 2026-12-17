import Bridge.SectorHeat.SectorNativeTower
import Bridge.SectorHeat.SectorGenerator
import Rootless_Global.G463BinaryHaarSeries
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorBinaryWitness.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorBinaryWitness.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless CNNAComparison
open scoped ENNReal BigOperators

namespace CL36Sector

noncomputable section

abbrev binaryQ : TreeN := TreeN.succ TreeN.one
abbrev binarySize := IndexPort.count binaryQ

local instance binaryCountNonzero : NeZero (IndexPort.count binaryQ) :=
    ⟨by change 2 ≠ 0; decide⟩

private theorem binaryQ_pos : (CSR.zero : QStar) < TField.natCast binaryQ := by
    apply (rational_lt _ _).mpr
    rw [rational_zero,boundary_native_nat_eval]
    change (0 : ℝ) < 2
    norm_num

def binarySignDetail (n : ℕ) : SectorL2 binarySize :=
    nativeCylinderL2 binaryQ (TreeN.succ (IndexPort.path n))
        (omegaBinaryHaarSeriesDetail (fun _ => CSR.one) (IndexPort.path n))

theorem binarySignDetail_cut (n : ℕ) :
    cylinderDetail binarySize n (binarySignDetail n) = binarySignDetail n := by
    let m := IndexPort.path n
    let f := omegaBinaryHaarSeriesDetail (fun _ => CSR.one) m
    have hc : IndexPort.count m = n := IndexPort.count_path n
    have hm : cylinderAverage binarySize (IndexPort.count m) (binarySignDetail n) = 0 := by
        change cylinderAverage binarySize (IndexPort.count m) (nativeCylinderL2 binaryQ (TreeN.succ m) f) = 0
        rw [native_average_is_mean binaryQ m binaryQ_pos,omegaBinaryHaarSeriesDetail_balanced]
        change cylinderLinear binarySize (IndexPort.count m) (fun _ => rationalValue (CSR.zero : QStar)) = 0
        simp only [rational_zero]
        exact map_zero (cylinderLinear binarySize (IndexPort.count m))
    have hg : binarySignDetail n ∈ cylinderSpace binarySize (IndexPort.count m + 1) :=
        ⟨_,rfl⟩
    change cylinderAverage binarySize (n+1) (binarySignDetail n) -
      cylinderAverage binarySize n (binarySignDetail n) = _
    have hm' : cylinderAverage binarySize n (binarySignDetail n) = 0 := hc ▸ hm
    have hg' : binarySignDetail n ∈ cylinderSpace binarySize (n+1) := hc ▸ hg
    rw [cylinderAverage_fixes _ hg',hm',sub_zero]

theorem binarySignDetail_norm_sq (n : ℕ) : ‖binarySignDetail n‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    let m := IndexPort.path n
    let f := omegaBinaryHaarSeriesDetail (fun _ => CSR.one) m
    let g (a : Prefix binarySize (IndexPort.count m+1)) :=
      rationalValue (f (nativeCell binaryQ (TreeN.succ m) a))
    have hi := cylinderL2_inner binarySize (IndexPort.count m+1) g g
    change inner ℝ (cylinderL2 binarySize (IndexPort.count m+1) g)
      (cylinderL2 binarySize (IndexPort.count m+1) g) = 1
    rw [hi]
    have h (a : Prefix binarySize (IndexPort.count m+1)) :
        rationalValue (f (nativeCell binaryQ (TreeN.succ m) a)) *
        rationalValue (f (nativeCell binaryQ (TreeN.succ m) a)) = 1 := by
        have he : f (nativeCell binaryQ (TreeN.succ m) a) =
          if (IndexPort.decode (a (Fin.last (IndexPort.count m))) : Child binaryQ).idx =
            TreeN.zero then CSR.one else -CSR.one := rfl
        rw [he]
        split
        · rw [rational_one,one_mul]
        · rw [rational_neg,rational_one]
          norm_num
    change ((2:ℝ)^(IndexPort.count m+1))⁻¹ *
        (∑ a : Prefix binarySize (IndexPort.count m+1), rationalValue (f (nativeCell binaryQ (TreeN.succ m) a)) *
          rationalValue (f (nativeCell binaryQ (TreeN.succ m) a))) = 1
    simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,mul_one,
        Nat.cast_pow]
    exact inv_mul_cancel₀ (by positivity)

theorem binarySignDetail_norm (n : ℕ) : ‖binarySignDetail n‖ = 1 := by
    nlinarith [binarySignDetail_norm_sq n,norm_nonneg (binarySignDetail n)]

def binarySeriesCoeff (n : ℕ) : ℝ := (1/2 : ℝ)^n


theorem binaryCoeff_native (n : ℕ) :
    rationalValue (TOField.eps (K := QStar) (IndexPort.path n)) = binarySeriesCoeff n := by
    induction n with
    | zero =>
        change rationalValue (TOField.eps TreeN.zero : QStar) = (1/2 : ℝ)^0
        rw [TOField.eps_zero,rational_one,pow_zero]
    | succ n ih =>
        have h := congrArg rationalValue (TOField.eps_succ_add (K := QStar) (IndexPort.path n))
        rw [rational_add] at h
        change rationalValue (TOField.eps (IndexPort.path (n+1)) : QStar) +
          rationalValue (TOField.eps (IndexPort.path (n+1)) : QStar) =
            rationalValue (TOField.eps (IndexPort.path n) : QStar) at h
        rw [ih] at h
        unfold binarySeriesCoeff at h ⊢
        rw [pow_succ]
        linarith

def binarySectorWitness : SectorL2 binarySize := ∑' n, binarySeriesCoeff n • binarySignDetail n

theorem binaryCoeff_summable : Summable binarySeriesCoeff :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem binarySectorWitness_detail (n : ℕ) :
    cylinderDetail binarySize n binarySectorWitness = binarySeriesCoeff n • binarySignDetail n := by
    have hs : Summable (fun k => binarySeriesCoeff k • binarySignDetail k) := by
      apply binaryCoeff_summable.of_norm_bounded
      intro k
      rw [norm_smul,binarySignDetail_norm,Real.norm_eq_abs,abs_of_nonneg (by unfold binarySeriesCoeff; positivity),mul_one]
    rw [binarySectorWitness,(cylinderDetail binarySize n).map_tsum hs]
    have he (k : ℕ) : cylinderDetail binarySize n (binarySeriesCoeff k • binarySignDetail k) =
        if k = n then binarySeriesCoeff n • binarySignDetail n else 0 := by
      rw [map_smul,← binarySignDetail_cut k,cylinderDetail_product]
      by_cases h : k = n
      · subst k
        rw [ite_eq_left rfl,ite_eq_left rfl,binarySignDetail_cut]
      · rw [ite_eq_right (Ne.symm h),ite_eq_right h,smul_zero]
    simp only [he,tsum_ite_eq]

theorem binarySectorWitness_detail_norm_sq (n : ℕ) :
    ‖cylinderDetail binarySize n binarySectorWitness‖^2 = (binarySeriesCoeff n)^2 := by
    rw [binarySectorWitness_detail,norm_smul,binarySignDetail_norm,mul_one,
        Real.norm_eq_abs,sq_abs]

theorem binarySectorWitness_form :
    ∃ c : FormCoordinates binarySize, (binarySectorWitness,c) ∈ formGraph binarySize := by
    apply (formGraph_domain binarySize _).mpr
    rw [sectorFormEnergy_spectral]
    have h (n : ℕ) : boundaryRate 2 n * ‖cylinderDetail binarySize n binarySectorWitness‖^2 =
        binarySeriesCoeff n := by
      rw [binarySectorWitness_detail_norm_sq]
      unfold boundaryRate binarySeriesCoeff
      calc
        _ = (2 * ((1/2 : ℝ)^2))^n := by
          rw [mul_pow,pow_right_comm]
          ring
        _ = _ := by norm_num
    change (∑' n, ENNReal.ofReal (boundaryRate 2 n * ‖cylinderDetail binarySize n binarySectorWitness‖^2)) ≠ ∞
    simp only [h]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold binarySeriesCoeff; positivity)
        binaryCoeff_summable]
    exact ENNReal.ofReal_ne_top

theorem binarySectorWitness_not_generator :
    ¬ ∃ y : SectorL2 binarySize, (binarySectorWitness,y) ∈ generatorGraph binarySize := by
    intro hy
    have hs := (generatorGraph_domain binarySize binarySectorWitness).mp hy
    have h (n : ℕ) : (boundaryRate 2 n)^2 * ‖cylinderDetail binarySize n binarySectorWitness‖^2 = 1 := by
      rw [binarySectorWitness_detail_norm_sq,← mul_pow]
      unfold boundaryRate binarySeriesCoeff
      rw [show (2 : ℝ)-1 = 1 by norm_num,one_mul,← mul_pow,show (2 : ℝ)*(1/2) = 1 by norm_num,
        one_pow,one_pow]
    change Summable (fun n => (boundaryRate 2 n)^2 * ‖cylinderDetail binarySize n binarySectorWitness‖^2) at hs
    simp only [h] at hs
    have hf : Finite ℕ := Finite.of_summable_const (by norm_num : (0 : ℝ) < 1) hs
    exact not_finite ℕ

end
end CL36Sector
