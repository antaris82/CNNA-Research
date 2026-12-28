import NativeMixFixedBasis

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixFixedPlane
open ConjugateCompiler NativeMixOrbit NativeMixScaledOrbit NativeMixOriented NativeMixChord NativeMixFixedBasis
open NativeMixTurn SComplex

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "d" => r86C_haarDist
local notation "cap" => MarkerModulus.precision
local notation "run" => PrimitiveConjugateMark.run
local notation "s" => TreeN.succ
local notation "C" => r173RotationCoord

def frame (p : N) (e f : H p) (x : C) : H p :=
    A p (S p x.1 e) (S p x.2 f)

theorem unit_abs (x : C) (hx : r173RotationUnit x) :
    absR x.1 ≤ 𝟙 ∧ absR x.2 ≤ 𝟙 := by
    change x.1*x.1+x.2*x.2 = 𝟙 at hx
    have h1 := TreeR.add_le_add_left (x.1*x.1) (omegaReal_square_nonneg x.2)
    rw [add_zero,hx] at h1
    have h2 := TreeR.add_le_add_right (x.2*x.2) (omegaReal_square_nonneg x.1)
    rw [zero_add,hx] at h2
    constructor
    · apply RationalTargetLift.square_order _ _ (TreeR.le_of_lt TreeR.zero_lt_one)
      rw [r85D_absR_square,mul_one]
      exact h1
    · apply RationalTargetLift.square_order _ _ (TreeR.le_of_lt TreeR.zero_lt_one)
      rw [r85D_absR_square,mul_one]
      exact h2

theorem program_dist (p : N) (G : List Mark) (x y : H p) :
    d p (program p G x) (program p G y) = d p x y := by
    unfold r86C_haarDist r85D_energyNorm
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,PlaneCompiler.program_pair]

theorem frame_error (p : N) (e b f : H p) (beta r : F) (m : TreeN) (x : C)
    (hx : r173RotationUnit x) (hf : B p f f = 𝟙) (hr : r*r = mass beta) (hr0 : 𝟘 ≤ r)
    (hbeta : beta*beta ≤ cap (m+m)) (hbeta' : beta*beta ≤ cap m) (hb : d p b e ≤ cap m) :
    d p (scaled p b f beta r x) (frame p e f x) ≤ cap m+(cap m+cap m) := by
    have hz : d p (z p b f beta) b ≤ cap m := by
      apply StrongMarker.norm_of_sq
      rw [z_sqdist p b f beta hf]
      exact hbeta
    have he := TreeR.le_trans (r87C_haarDist_triangle p (z p b f beta) b e) (TreeR.add_le_add hz hb)
    have hfr := scaled_second_close p f beta r m hf hr hr0 hbeta'
    obtain ⟨h1,h2⟩ := unit_abs x hx
    rw [scaled_columns]
    unfold frame
    apply TreeR.le_trans (FiniteMarkerPackets.sum_dist p _ _ _ _)
    rw [FiniteMarkerPackets.scale_dist,FiniteMarkerPackets.scale_dist]
    have hn1 := TreeR.le_trans (r86C_haarDist_nonneg p _ _) he
    have hn2 := TreeR.le_trans (r86C_haarDist_nonneg p _ _) hfr
    have h3 := TreeR.mul_le_mul_of_nonneg_left (absR_nonneg x.1) he
    have h4 := TreeR.mul_le_mul_of_nonneg_left hn1 h1
    rw [mul_one,mul_comm (cap m+cap m)] at h4
    have h5 := TreeR.mul_le_mul_of_nonneg_left (absR_nonneg x.2) hfr
    have h6 := TreeR.mul_le_mul_of_nonneg_left hn2 h2
    rw [mul_one,mul_comm (cap m)] at h6
    rw [← add_assoc]
    exact TreeR.add_le_add (TreeR.le_trans h3 h4) (TreeR.le_trans h5 h6)

theorem frame_bound (p : N) (e b f : H p) (beta r : F) (k : TreeN) (x : C)
    (hx : r173RotationUnit x) (hf : B p f f = 𝟙) (hr : r*r = mass beta) (hr0 : 𝟘 ≤ r)
    (hbeta : beta*beta ≤ cap ((s (s k))+(s (s k)))) (hbeta' : beta*beta ≤ cap (s (s k))) 
    (hb : d p b e ≤ cap (s (s k))) :
    d p (scaled p b f beta r x) (frame p e f x) ≤ cap k := by
    let m := s (s k)
    apply TreeR.le_trans (frame_error p e b f beta r m x hx hf hr hr0 hbeta hbeta' hb)
    have hn : (𝟘 : F) ≤ cap m := ofQ_le_ofQ (eps_nonneg m)
    have ht := TreeR.add_le_add_left (cap m) hn
    rw [add_zero] at ht
    have hh := TreeR.add_le_add ht (TreeR.le_refl (cap m+cap m))
    apply TreeR.le_trans hh
    unfold m
    rw [FiniteMarker.cap_double,FiniteMarker.cap_double]
    exact TreeR.le_refl _

theorem fixed_plane (p : N) (g h : Mark) (e : H p) (beta : QStar) (r : F) (k : TreeN) (q : QStar) (v : F)
    (he : B p (normal p g) (normal p h) = ofQ beta)
    (hr : r*r = mass (ofQ beta)) (hr0 : 𝟘 ≤ r)
    (ha : 𝟘 ≤ cosine beta) (ha1 : cosine beta < 𝟙)
    (hq : 𝟘 ≤ q) (hq1 : q ≤ 𝟙) (hv : 𝟘 ≤ v) (hu : ofQ q*ofQ q+v*v = 𝟙)
    (hgap : RationalQuarterCrossing.gap (cosine beta) ≤ eps (K := QStar) (NativeMixAngleBudget.precision ((s (s k))+(s (s k)))))
    (hbeta : ofQ beta*ofQ beta ≤ cap ((s (s (s (s k))))+(s (s (s (s k))))))
    (hbeta' : ofQ beta*ofQ beta ≤ cap (s (s (s (s k)))))
    (hb : d p (normal p g) e ≤ cap (s (s (s (s k))))) :
    ∃ word : List OmegaHaarAnchorIndex, ∀ x : C, r173RotationUnit x →
      d p (run p word (frame p e (normal p h) x))
        (frame p e (normal p h) (r173RotationMul (ofQ q,v) x)) ≤ cap k := by
    let m := s (s k)
    let n := RationalTargetCrossing.index (cosine beta) q
    let G := oriented g h beta n
    let f := normal p h
    let b := normal p g
    let angle := (ofQ q,v)
    obtain ⟨word,hw⟩ := PlaneCompiler.compile_plane p G e f m
    refine ⟨word,fun x hx => ?_⟩
    obtain ⟨h1,h2⟩ := unit_abs x hx
    have hp : r173RotationUnit (r173RotationMul angle x) := r173Rotation_mul_unit _ _ hu hx
    have hfin := frame_bound p e b f (ofQ beta) r m x hx (normal_unit p h) hr hr0 hbeta hbeta' hb
    have hfout := frame_bound p e b f (ofQ beta) r m (r173RotationMul angle x) hp (normal_unit p h) hr hr0 hbeta hbeta' hb
    have hangle := target_on_scaled p g h beta r m q v he hr hr0 (mass_le_one _) ha ha1 hq hq1 hv hu hgap x hx
    have hcomp := hw x.1 x.2 h1 h2
    change d p (run p word (frame p e f x)) (program p G (frame p e f x)) ≤ cap m at hcomp
    apply TreeR.le_trans (r87C_haarDist_triangle p _ (program p G (frame p e f x)) _)
    apply TreeR.le_trans (TreeR.add_le_add hcomp (r87C_haarDist_triangle p _
      (program p G (scaled p b f (ofQ beta) r x)) _))
    rw [program_dist,r87C_haarDist_comm p (frame p e f x)]
    apply TreeR.le_trans (TreeR.add_le_add (TreeR.le_refl _) (TreeR.add_le_add hfin
      (r87C_haarDist_triangle p _ (scaled p b f (ofQ beta) r (r173RotationMul angle x)) _)))
    apply TreeR.le_trans (TreeR.add_le_add (TreeR.le_refl _) (TreeR.add_le_add (TreeR.le_refl _)
      (TreeR.add_le_add hangle hfout)))
    rw [← add_assoc,← add_assoc]
    have hh : cap m+ (cap m+ (cap m+cap m)) = cap k := by
      rw [← add_assoc (cap m) (cap m) (cap m+cap m)]
      unfold m
      rw [FiniteMarker.cap_double,FiniteMarker.cap_double]
    rw [← hh]
    rw [add_assoc,add_assoc]
    exact TreeR.le_refl _

end LocalStar.Rootless.NativeMixFixedPlane
