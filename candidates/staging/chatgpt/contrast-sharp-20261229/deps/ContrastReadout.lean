import ContrastScalar
import PaperA_Handedness
import PaperA_TwoAngles
import LocalStar.BarycentricMetric

open CSR CRing TField TOField LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.BlindCircular CNNA.RealAnalyzer CNNA.PaperAHand

namespace CNNA.Contrast

set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "Z" => r173RotationCoord

structure Trial where
    p : N
    origin : N
    c : Ports
    b : TreeN
    d : TreeN
    lt : TreeN.PathLT b d
    edge : Child (r248Arity b)
    tail : R248Word b
    u : Z
    v : Z
    calibration : TreeR.ApartW (det u v)
    j : TreeN
    k : TreeN
    n : TreeN

namespace Trial

def depth (t : Trial) := Word.depth (t.edge :: t.tail)

def angle (t : Trial) : QStar := r249Lambda t.b t.d t.depth

def phase (t : Trial) : Z :=
    stepPhase (r252RebaseData (r252PathData t.origin t.b t.d t.lt t.edge t.tail) t.p)

def normalized (t : Trial) : F :=
    (reading t.p t.c t.phase t.u t.v t.j t.k t.n true +
        -reading t.p t.c t.phase t.u t.v t.j t.k t.n false) *
        TreeR.rinv (det t.u t.v) t.calibration

def observed (t : Trial) : F := t.normalized * t.normalized

theorem normalize (t : Trial) : t.normalized = t.phase.2 := by
    have hu : r173RotationUnit t.phase :=
        unit_step (r252RebaseData (r252PathData t.origin t.b t.d t.lt t.edge t.tail) t.p)
    rw [normalized, tap_contrast t.p t.c t.phase t.u t.v hu,
        mul_assoc, TreeR.mul_rinv, mul_one]

theorem measured (t : Trial) : t.observed = TreeR.ofQ (signal t.angle) := by
    let D := r252RebaseData (r252PathData t.origin t.b t.d t.lt t.edge t.tail) t.p
    have he := square_contrast t.c D t.j t.k t.n
    dsimp only at he
    rw [contrast_eq t.p t.c _ (unit_step D)] at he
    rw [observed, normalize]
    simp only [signal, TreeR.ofQ_mul, TreeR.ofQ_add, TreeR.ofQ_neg, TreeR.ofQ_one]
    exact he

theorem cap (t : Trial) : 𝟘 < t.angle ∧ (𝟙+(𝟙+𝟙))*t.angle < 𝟙 :=
    ⟨r249C_lambda_pos t.b t.d t.lt t.edge t.tail, strict_third t.b t.d t.depth t.lt⟩

theorem recover (t : Trial) :
    TreeR.ofQ t.angle = c109Half * (𝟙 + -r84C_sqrtR (𝟙 + -t.observed)) := by
    let x := t.angle
    let s := 𝟙 + -(x+x)
    have hs : (𝟘 : F) ≤ TreeR.ofQ s := TreeR.ofQ_le_ofQ (gap_nonneg x x t.cap.2 t.cap.2)
    have hm : TreeR.ofQ s * TreeR.ofQ s = 𝟙 + -t.observed := by
        rw [← TreeR.ofQ_mul, show s*s = 𝟙 + -signal t.angle from square_identity x,
            TreeR.ofQ_add, TreeR.ofQ_one, TreeR.ofQ_neg, t.measured]
    have hn : (𝟘 : F) ≤ 𝟙 + -t.observed := by
        rw [← hm]
        exact r84C_mul_nonneg hs hs
    rw [← r84C_sqrtR_unique _ _ hn hs hm]
    unfold s x
    rw [TreeR.ofQ_add, TreeR.ofQ_one, TreeR.ofQ_neg, TreeR.ofQ_add,
        neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add,
        left_distrib, ← right_distrib, c109_half_double, one_mul]

theorem same_angle (s t : Trial) (h : s.observed = t.observed) : s.angle = t.angle := by
    apply TreeR.ofQ_injective
    rw [s.recover, t.recover, h]

theorem calibrated_bound (s t : Trial) :
    (omegaRealTwo*omegaRealTwo)*SComplex.absR (TreeR.ofQ s.angle + -TreeR.ofQ t.angle) ≤
        (𝟙+omegaRealTwo)*SComplex.absR (s.observed + -t.observed) := by
    have hi := TreeR.ofQ_le_ofQ (stability s.angle t.angle s.cap.2 t.cap.2)
    rw [s.measured, t.measured, ← TreeR.ofQ_neg, ← TreeR.ofQ_add, ← TreeR.ofQ_neg,
        ← TreeR.ofQ_add, SComplex.absR_ofQ, SComplex.absR_ofQ]
    simp only [TreeR.ofQ_mul, TreeR.ofQ_add, TreeR.ofQ_one] at hi
    exact hi

theorem widths (s t v w : Trial)
    (hs : s.depth = TreeN.one) (ht : t.depth = TreeN.one)
    (hv : v.depth = TreeN.two) (hw : w.depth = TreeN.two)
    (hb : v.b = s.b) (hd : v.d = s.d) (hc : w.b = t.b) (he : w.d = t.d)
    (h₁ : s.observed = t.observed) (h₂ : v.observed = w.observed) :
    s.b = t.b ∧ s.d = t.d := by
    have h := same_angle s t h₁
    have g := same_angle v w h₂
    rw [angle, angle, hs, ht] at h
    rw [angle, angle, hv, hw, hb, hd, hc, he] at g
    exact PaperA.two_angles_determine_widths s.lt h g

end Trial
end CNNA.Contrast
