import Phase3_0255.CR20b40093RealAnalyzer
import Phase3_0261.CL288NativeBinaryPhaseCounter
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.BlindCircular CNNA.RealAnalyzer

namespace CNNA.PaperAHand

set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "Z" => r173RotationCoord
local notation "h" => c109Half
local notation "two" => omegaRealTwo

def first : Z := (𝟙,𝟘)
def second : Z := (𝟘,𝟙)

variable (p : N) (c : Ports)

def intensity (z : Z) (j k n : TreeN) (d : Bool) : F :=
    r173RotationNorm (delayed p c first second (window p c z j k n d) (k+j))

def contrast (z : Z) (j k n : TreeN) : F :=
    intensity p c z j k n true + -(intensity p c z j k n false)

theorem sample (z : Z) (hz : r173RotationUnit z) (j k n : TreeN) (d : Bool) :
    intensity p c z j k n d =
      (z.1*h)*(z.1*h) + (z.2*h + (if d then h else -h))*(z.2*h + (if d then h else -h)) := by
    obtain ⟨e,f⟩ := adjacent p c z (spin d) j k n
    rw [intensity, delayed, window, e, f, swapped,
        RealAnalyzer.phase_power z second first hz]
    simp only [power, realRow, imagRow, first, second, spin, r173RotationNorm,
        mul_one, mul_zero, zero_mul, one_mul, neg_zero, add_zero, zero_add]

theorem levels (z : Z) (hz : r173RotationUnit z) (j k n : TreeN) :
    intensity p c z j k n true = h*(𝟙 + z.2) ∧
    intensity p c z j k n false = h*(𝟙 + -z.2) := by
    have common : (z.1*h)*(z.1*h) + ((z.2*h)*(z.2*h) + h*h) = h := by
        rw [← add_assoc, mul_mul_mul_comm z.1 h z.1 h,
            mul_mul_mul_comm z.2 h z.2 h, ← right_distrib]
        have hn : z.1*z.1 + z.2*z.2 = 𝟙 := hz
        rw [hn, one_mul, half_sq]
    have mixed : z.2*h*h + z.2*h*h = h*z.2 := by
        rw [mul_assoc, ← left_distrib, half_sq, mul_comm]
    constructor
    · rw [sample p c z hz]
      simp only [ite_true]
      rw [expand (z.2*h), ← add_assoc, common, mixed, left_distrib, mul_one]
    · rw [sample p c z hz]
      simp only [Bool.false_eq_true, ite_false]
      rw [expand (z.2*h), neg_mul_neg, mul_neg, ← neg_add, ← add_assoc,
          common, mixed, left_distrib, mul_one, mul_neg]

theorem contrast_eq (z : Z) (hz : r173RotationUnit z) (j k n : TreeN) :
    contrast p c z j k n = z.2 := by
    obtain ⟨e,f⟩ := levels p c z hz j k n
    rw [contrast, e, f, left_distrib, left_distrib, neg_add, mul_neg, neg_neg,
        add_add_add_comm, add_neg_cancel, zero_add, ← right_distrib, c109_half_double, one_mul]

theorem real_pair (z : Z) (hz : r173RotationUnit z) (j k n : TreeN) (d : Bool) :
    let x := (window p c z j k n d).1
    let a := PairedRadiation.atOut p c x (TreeN.succ (k+j))
    let b := PairedRadiation.atOut p c x (k+j)
    dot a b = z.1*(h*h) ∧
    det a b = if d then -(contrast p c z j k n*(h*h)) else contrast p c z j k n*(h*h) := by
    rw [contrast_eq p c z hz]
    exact ⟨calibrate p c z hz d j k n, real_handed p c z hz d j k n⟩

theorem single_tap (z : Z) (hz : r173RotationUnit z) (j k n : TreeN) :
    r173RotationNorm (delayed p c first (𝟘,𝟘) (window p c z j k n false) (k+j)) =
    r173RotationNorm (delayed p c first (𝟘,𝟘) (window p c z j k n true) (k+j)) := by
    apply (interior p c z first (𝟘,𝟘) hz j k n).mpr
    simp only [det, mul_zero, neg_zero, add_zero]

section Geometry
variable {p : N} {a d : OmegaHaarAnchorIndex}
variable (D : R252RankData p a d)

def stepPhase : Z := r240ModeCoord D.l D.r

theorem unit_step : r173RotationUnit (stepPhase D) :=
    r240_mode_coord_unit D.l D.r D.norm

theorem sector_step (x y : F) :
    let v := r173RotationMul (stepPhase D) (x,y)
    omegaHaarCompletion_responseStep p a d (r252Plane D x y) = r252Plane D v.1 v.2 :=
    r240_mode_plane_step p a d D.l D.r D.U D.mode D.norm x y

theorem recover_angle (j k n : TreeN) (side : Bool) :
    let x := (window p c (stepPhase D) j k n side).1
    let a₁ := PairedRadiation.atOut p c x (TreeN.succ (k+j))
    let a₀ := PairedRadiation.atOut p c x (k+j)
    (two*two)*dot a₁ a₀ + 𝟙 = two*D.l := by
    have hu : two*h = 𝟙 := by rw [omegaRealTwo, right_distrib, one_mul, c109_half_double]
    have hv : (two*two)*(h*h) = 𝟙 := by rw [mul_mul_mul_comm, hu, one_mul]
    dsimp only
    rw [(real_pair p c _ (unit_step D) j k n side).1, mul_left_comm, hv, mul_one]
    change two*D.l + -𝟙 + 𝟙 = two*D.l
    rw [add_assoc, neg_add_cancel, add_zero]

theorem half_sine_square :
    (D.r*((𝟙 + -D.l)*D.l))*(D.r*((𝟙 + -D.l)*D.l)) = (𝟙 + -D.l)*D.l := by
    rw [mul_mul_mul_comm, ← mul_assoc, D.norm, one_mul]

theorem square_contrast (j k n : TreeN) :
    let δ := contrast p c (stepPhase D) j k n
    δ*δ = (two*two)*((𝟙 + -D.l)*D.l) := by
    dsimp only
    rw [contrast_eq p c _ (unit_step D)]
    change (two*(D.r*((𝟙 + -D.l)*D.l)))*(two*(D.r*((𝟙 + -D.l)*D.l))) = _
    rw [mul_mul_mul_comm, half_sine_square]

theorem distinguish (j k n : TreeN) :
    intensity p c (stepPhase D) j k n true ≠ intensity p c (stepPhase D) j k n false := by
    intro he
    have hz := contrast_eq p c _ (unit_step D) j k n
    rw [contrast, he, add_neg_cancel] at hz
    have ht : D.r*(stepPhase D).2 = two := by
        change D.r*(two*(D.r*((𝟙 + -D.l)*D.l))) = two
        rw [mul_left_comm, ← mul_assoc D.r, D.norm, mul_one]
    rw [← hz, mul_zero] at ht
    have htwo : h*two = 𝟙 := by rw [omegaRealTwo, left_distrib, mul_one, c109_half_double]
    rw [← ht, mul_zero] at htwo
    exact r171Positive_ne_zero _ (TreeR.zero_lt_one (K := QStar)) htwo.symm

theorem commutator_square (X : R174Vector p)
    (hx : ∃ Y, omegaHaarCompletion_commutator p a d Y = X) :
    omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d X) =
        omegaHaarCompletion_scale p (-((𝟙 + -D.l)*D.l)) X := by
    obtain ⟨x,y,rfl⟩ := (r252_C_image D X).mp hx
    rw [r252_C_from_J D, r252_C_from_J D, r252_J_scale, r252_J_square,
        r252_support_on_plane, omegaHaarCompletion_scale_mul, half_sine_square]
    apply omegaHaarCompletion_pair_ext p
    intro Y
    rw [omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_scale_right, mul_neg, neg_mul]

theorem contrast_operator (j k n : TreeN) (X : R174Vector p)
    (hx : ∃ Y, omegaHaarCompletion_commutator p a d Y = X) :
    let δ := contrast p c (stepPhase D) j k n
    omegaHaarCompletion_scale p (δ*δ) X =
      omegaHaarCompletion_scale p (-(two*two))
        (omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d X)) := by
    dsimp only
    rw [square_contrast c D j k n, commutator_square D X hx,
        omegaHaarCompletion_scale_mul, neg_mul_neg]

end Geometry

theorem path_bridge (u : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (e : Child (r248Arity b)) (w : R248Word b) (j k n : TreeN) :
    let D := r252RebaseData (r252PathData u b d hlt e w) p
    let z := stepPhase D
    let l := ofQ (r249Lambda b d (Word.depth (e::w)))
    let δ := contrast p c z j k n
    (∀ x y, let t := r173RotationMul z (x,y)
            omegaHaarCompletion_responseStep p (r249Base u b) (r249Deep u b d (e::w))
              (r252Plane D x y) = r252Plane D t.1 t.2) ∧
    intensity p c z j k n true ≠ intensity p c z j k n false ∧
    δ*δ = (two*two)*((𝟙 + -l)*l) ∧
    ∀ X, (∃ Y, omegaHaarCompletion_commutator p (r249Base u b)
      (r249Deep u b d (e::w)) Y = X) →
      omegaHaarCompletion_scale p (δ*δ) X =
        omegaHaarCompletion_scale p (-(two*two))
          (omegaHaarCompletion_commutator p (r249Base u b) (r249Deep u b d (e::w))
            (omegaHaarCompletion_commutator p (r249Base u b) (r249Deep u b d (e::w)) X)) := by
    let D := r252RebaseData (r252PathData u b d hlt e w) p
    exact ⟨sector_step D, distinguish c D j k n, square_contrast c D j k n,
        contrast_operator c D j k n⟩

theorem signed_path (u : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (e : Child (r248Arity b)) (w : R248Word b) (j k n : TreeN) :
    let D := r252RebaseData (r252PathData u b d hlt e w) p
    let l := ofQ (r249Lambda b d (Word.depth (e::w)))
    let z := stepPhase D
    z.1 = two*l + -𝟙 ∧ contrast p c z j k n = two*r84C_sqrtR ((𝟙 + -l)*l) := by
    let D := r252RebaseData (r252PathData u b d hlt e w) p
    have hn : (𝟘 : F) ≤ (𝟙 + -D.l)*D.l := by
        have hx := TreeR.ofQ_le_ofQ (TOField.le_of_lt (r249C_factor_pos b d hlt e w))
        simp only [TreeR.ofQ_mul, TreeR.ofQ_add, TreeR.ofQ_neg, TreeR.ofQ_one] at hx
        exact hx
    let l := r249Lambda b d (Word.depth (e::w))
    have hr : (𝟘 : F) ≤ D.r := r84C_sqrtR_nonneg (ofQ (inv ((𝟙 + -l)*l)))
    have hs := r84C_sqrtR_unique _ _ hn (r84C_mul_nonneg hr hn) (half_sine_square D)
    refine ⟨rfl, (contrast_eq p c _ (unit_step D) j k n).trans ?_⟩
    exact congrArg (fun x : F => two*x) hs

theorem smallest (e : Child (r248Arity TreeN.zero)) (j k n : TreeN) :
    let z := stepPhase (r252PathData p TreeN.zero TreeN.one (TreeN.zero_lt_succ _) e [])
    let t := ofQ PaperFNativeBinary.quarterQ*r162SqrtSevenReal
    z.1 = ofQ PaperFNativeBinary.phaseC ∧ z.2 = t ∧
    intensity p c z j k n true = h*(𝟙+t) ∧
    intensity p c z j k n false = h*(𝟙 + -t) := by
    have he := PaperFNativeBinary.binary_second e
    have hf := levels p c (ffFoilAdjacentCoord TreeN.zero) (c109_coord_unit TreeN.zero e) j k n
    rw [he] at hf
    exact ⟨PaperFNativeBinary.binary_first, he, hf⟩

theorem four_cross (x y : F) :
    (x*h + y*h)*(x*h + y*h) + -((x*h + -(y*h))*(x*h + -(y*h))) = x*y := by
    rw [polarized, mul_mul_mul_comm x h y h, ← left_distrib, half_sq,
        ← left_distrib, c109_half_double, mul_one]

theorem power_gap (u v : Z) :
    power (spin false) u v + -(power (spin true) u v) = det u v := by
    simp only [power,spin,ite_true,Bool.false_eq_true,ite_false,mul_zero,
        add_zero,zero_add,mul_neg,neg_neg,r173RotationNorm]
    have rev (x y : F) :
            (x*h + -(y*h))*(x*h + -(y*h)) + -((x*h + y*h)*(x*h + y*h)) = -(x*y) := by
        rw [← four_cross x y, neg_add, neg_neg, add_comm]
    rw [neg_add,add_add_add_comm,four_cross,rev,det,mul_comm v.1]

def reading (z u v : Z) (j k n : TreeN) (d : Bool) : F :=
    r173RotationNorm (delayed p c u v (window p c z j k n d) (k+j))

theorem tap_contrast (z u v : Z) (hz : r173RotationUnit z) (j k n : TreeN) :
    reading p c z u v j k n true + -(reading p c z u v j k n false) = z.2*det u v := by
    have hh (side : Bool) :
          reading p c z u v j k n side = power (spin side) (realRow z v u) (imagRow z u) := by
        obtain ⟨e,f⟩ := adjacent p c z (spin side) j k n
        rw [reading,delayed,window,e,f,swapped,RealAnalyzer.phase_power z v u hz]
    have hm := power_gap (realRow z v u) (imagRow z u)
    rw [determinant, exchange u v, mul_neg] at hm
    rw [hh,hh,← neg_neg (z.2*det u v),← hm,neg_add,neg_neg,add_comm]

theorem tap_operator {a d : OmegaHaarAnchorIndex} (D : R252RankData p a d) (u v : Z)
    (j k n : TreeN) (X : R174Vector p)
    (hx : ∃ Y, omegaHaarCompletion_commutator p a d Y = X) :
    let z := stepPhase D
    let δ := reading p c z u v j k n true + -(reading p c z u v j k n false)
    omegaHaarCompletion_scale p (δ*δ) X =
        omegaHaarCompletion_scale p ((det u v*det u v)*(-(two*two)))
          (omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d X)) := by
    dsimp only
    rw [tap_contrast p c _ u v (unit_step D), ← contrast_eq p c _ (unit_step D) j k n,
        mul_mul_mul_comm, mul_comm, ← omegaHaarCompletion_scale_mul,
        contrast_operator c D j k n X hx, omegaHaarCompletion_scale_mul]

section Return
variable {p : N} {a d : OmegaHaarAnchorIndex}
variable (D : R252RankData p a d)

theorem project_plane (x y : F) :
    r247P p a (r252Plane D x y) = r252Plane D x 𝟘 := by
    unfold r247P r252Plane omegaHaarSpectralPlane
    rw [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale, D.mode.1,
        omegaHaarSpectralComplex_mode_transverse p a d D.r D.l D.U D.mode,
        omegaHaarCompletion_scale_zeroVector, omegaHaarCompletion_scale_zero]

theorem return_contrast (x : F) (j k n : TreeN) :
    let P := r247P p a
    let R := omegaHaarCompletion_responseStep p a d
    let X := r252Plane D x 𝟘
    let δ := contrast p c (stepPhase D) j k n
    P (R (R (P X))) = omegaHaarCompletion_add p (P (R (P (R (P X)))))
      (omegaHaarCompletion_scale p (-(δ*δ)) X) := by
    dsimp only
    rw [project_plane D, sector_step D, sector_step D, project_plane D,
        project_plane D, sector_step D, project_plane D, contrast_eq p c _ (unit_step D)]
    simp only [r173RotationMul,mul_zero,neg_zero,add_zero,r252Plane,omegaHaarSpectralPlane,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    rw [omegaHaarCompletion_scale_mul, ← omegaHaarCompletion_scale_add_scalar,
        neg_mul,mul_assoc (stepPhase D).2]

end Return

end CNNA.PaperAHand
