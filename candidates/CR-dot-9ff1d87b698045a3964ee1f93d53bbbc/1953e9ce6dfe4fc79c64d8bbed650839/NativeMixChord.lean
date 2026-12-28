import NativeMixOriented

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixChord
open ConjugateCompiler NativeMixTurn NativeMixBasis NativeMixScaledOrbit NativeMixOriented NativeMixOrbit
open PolyId
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => r73HaarSqDist
local notation "d" => r86C_haarDist
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "cap" => MarkerModulus.precision
local notation "C" => r173RotationCoord

def delta (q w : C) : C := (q.1 + -w.1,q.2 + -w.2)
def chord (q w : C) : F := r173RotationNorm (delta q w)

theorem chord_mul (q q' w : C) :
    chord (r173RotationMul q w) (r173RotationMul q' w) = chord q q' * r173RotationNorm w := by
    have hh : delta (r173RotationMul q w) (r173RotationMul q' w) =
        r173RotationMul (delta q q') w := by
      apply Prod.ext
      · change (q.1*w.1 + -(q.2*w.2)) + -(q'.1*w.1 + -(q'.2*w.2)) =
          (q.1 + -q'.1)*w.1 + -((q.2 + -q'.2)*w.2)
        rw [right_distrib,neg_mul,right_distrib,neg_mul,neg_add,neg_neg,neg_add,neg_neg,add_add_add_comm]
      · change (q.2*w.1+q.1*w.2) + -(q'.2*w.1+q'.1*w.2) =
          (q.2 + -q'.2)*w.1+(q.1 + -q'.1)*w.2
        rw [right_distrib,right_distrib,neg_mul,neg_mul,neg_add,add_add_add_comm]
    unfold chord
    rw [hh,r173Rotation_norm_mul]

theorem scaled_columns (p : N) (b f : H p) (beta r : F) (w : C) :
    scaled p b f beta r w = A p (S p w.1 (z p b f beta)) (S p w.2 (S p r f)) := by
    unfold scaled plane
    rw [omegaHaarCompletion_scale_mul,mul_comm r w.2]

theorem scaled_pair (p : N) (b f : H p) (beta r : F) (q w : C)
    (hb : B p b b = 𝟙) (hf : B p f f = 𝟙) (hbf : B p b f = beta)
    (hr : r*r = mass beta) :
    B p (scaled p b f beta r q) (scaled p b f beta r w) =
      mass beta*(q.1*w.1+q.2*w.2) := by
    obtain ⟨h1,h2,h3⟩ := equal_columns p b f beta r hb hf hbf hr
    rw [scaled_columns,scaled_columns]
    repeat first | rw [omegaHaarCompletion_pair_add_left] | rw [omegaHaarCompletion_pair_add_right] |
      rw [omegaHaarCompletion_pair_scale_left] | rw [omegaHaarCompletion_pair_scale_right]
    rw [h1,omegaHaarCompletion_pair_comm p (z p b f beta) f,z_pair_f p b f beta hf hbf,hf,← hr]
    simp only [mul_zero,add_zero,zero_add,mul_one]
    let X := PE.var o
    let Y := PE.var (s o)
    let U := PE.var (s (s o))
    let V := PE.var (s (s (s o)))
    let R := PE.var (s (s (s (s o))))
    have hc : polyCheck (X*(U*(R*R))+Y*(R*(V*R))) ((R*R)*(X*U+Y*V)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [q.1,q.2,w.1,w.2,r]) hc

theorem scaled_dist (p : N) (b f : H p) (beta r : F) (q w : C)
    (hb : B p b b = 𝟙) (hf : B p f f = 𝟙) (hbf : B p b f = beta)
    (hr : r*r = mass beta) :
    D p (scaled p b f beta r q) (scaled p b f beta r w) = mass beta*chord q w := by
    unfold r73HaarSqDist
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
    rw [scaled_pair p b f beta r _ _ hb hf hbf hr,scaled_pair p b f beta r _ _ hb hf hbf hr,
      scaled_pair p b f beta r _ _ hb hf hbf hr,scaled_pair p b f beta r _ _ hb hf hbf hr]
    unfold chord delta r173RotationNorm
    let T := PE.var o
    let X := PE.var (s o)
    let Y := PE.var (s (s o))
    let U := PE.var (s (s (s o)))
    let V := PE.var (s (s (s (s o))))
    have hc : polyCheck ((T*(X*X+Y*Y) + -(T*(X*U+Y*V))) +
      -(T*(U*X+V*Y) + -(T*(U*U+V*V)))) (T*((X + -U)*(X + -U)+(Y + -V)*(Y + -V))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [mass beta,q.1,q.2,w.1,w.2]) hc

theorem target_on_scaled (p : N) (g h : Mark) (beta : QStar) (r : F) (k : TreeN) (q : QStar) (v : F)
    (he : B p (normal p g) (normal p h) = ofQ beta)
    (hr : r*r = mass (ofQ beta)) (hr0 : 𝟘 ≤ r) (hm : mass (ofQ beta) ≤ 𝟙)
    (ha : 𝟘 ≤ cosine beta) (ha1 : cosine beta < 𝟙)
    (hq : 𝟘 ≤ q) (hq1 : q ≤ 𝟙) (hv : 𝟘 ≤ v) (hu : ofQ q*ofQ q+v*v = 𝟙)
    (hgap : RationalQuarterCrossing.gap (cosine beta) ≤ eps (K := QStar) (NativeMixAngleBudget.precision (k+k))) :
    let n := RationalTargetCrossing.index (cosine beta) q
    ∀ x : C, r173RotationUnit x →
      d p (program p (oriented g h beta n) (scaled p (normal p g) (normal p h) (ofQ beta) r x))
        (scaled p (normal p g) (normal p h) (ofQ beta) r (r173RotationMul (ofQ q,v) x)) ≤ cap k := by
    dsimp only
    intro x hx
    apply StrongMarker.norm_of_sq
    rw [oriented_lift p g h beta r x he hr,scaled_dist p _ _ _ _ _ _ (normal_unit p g) (normal_unit p h) he hr,
      chord_mul]
    change r173RotationNorm x = 𝟙 at hx
    rw [hx,mul_one]
    have hc := NativeMixAngleBudget.target_accuracy (cosine beta) q (sine beta r) v (k+k) ha ha1 hq hq1
      (sine_nonneg beta r hr0) (sine_sq beta r hr) hv hu hgap
    change chord _ (ofQ q,v) ≤ cap (k+k) at hc
    have hnon : (𝟘 : F) ≤ mass (ofQ beta) := by rw [← hr]; exact omegaReal_square_nonneg r
    have ht := TreeR.mul_le_mul_of_nonneg_left hnon hc
    have h' := TreeR.mul_le_mul_of_nonneg_left (ofQ_le_ofQ (eps_nonneg (k+k))) hm
    rw [mul_one,mul_comm (ofQ (eps (K := QStar) (k+k)))] at h'
    exact TreeR.le_trans ht h'

end LocalStar.Rootless.NativeMixChord
