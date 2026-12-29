import NativeMixNormal
import Rootless_Global.G639HaarAmbientRotation

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeMixAmbient
open ConjugateCompiler NativeMixOrbit NativeMixScaledOrbit NativeMixTurn NativeMixBasis NativeMixFixedPlane NativeMixNormal NativeMixOriented
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "C" => r173RotationCoord

theorem ideal_fixed (p : N) (g : Mark) (x : H p) (h : B p x (normal p g) = 𝟘) :
    ideal p g x = x := by
    rw [ideal_rank]
    apply ff_outlet_rank_pass
    rw [omegaHaarCompletion_pair_comm]
    exact h

theorem repeats_fixed (p : N) (g h : Mark) (x : H p)
    (hg : B p x (normal p g) = 𝟘) (hh : B p x (normal p h) = 𝟘) (n : TreeN) :
    program p (repeats g h n) x = x := by
    induction n with
    | nil => rfl
    | cons i n ih =>
      cases i
      change program p (appL (twice g h) (repeats g h n)) x = x
      rw [program_append,ih]
      change ideal p h (ideal p g (ideal p h (ideal p g x))) = x
      rw [ideal_fixed p g x hg,ideal_fixed p h x hh,ideal_fixed p g x hg,ideal_fixed p h x hh]

theorem oriented_fixed (p : N) (g h : Mark) (x : H p) (beta : QStar)
    (hg : B p x (normal p g) = 𝟘) (hh : B p x (normal p h) = 𝟘) (n : TreeN) :
    program p (oriented g h beta n) x = x := by
    unfold oriented
    cases backward beta
    · exact repeats_fixed p g h x hg hh n
    · change ideal p h (program p (appL (repeats g h n) [h]) x) = x
      rw [program_append]
      change ideal p h (program p (repeats g h n) (ideal p h x)) = x
      rw [ideal_fixed p h x hh,repeats_fixed p g h x hg hh n,ideal_fixed p h x hh]

theorem orth_normal (p : N) (b f x : H p) (beta : QStar) (r : F)
    (hr : r*r = mass (ofQ beta)) (hm : massQ beta ≠ 𝟘)
    (hx : B p x (unitCol p b f beta r) = 𝟘) (hf : B p x f = 𝟘) :
    B p x b = 𝟘 := by
    have hz : B p x (z p b f (ofQ beta)) = 𝟘 := by
      rw [← unit_col_scale p b f beta r hr hm,omegaHaarCompletion_pair_scale_right,hx,mul_zero]
    unfold z at hz
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,hf,mul_zero,neg_zero,add_zero] at hz
    exact hz

theorem decompose (p : N) (u f x : H p) :
    A p (r174PlaneComplement p u f x) (r174PlaneProjection p u f x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold r174PlaneComplement
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,add_assoc,neg_add_cancel,add_zero]

theorem ambient_exact (p : N) (g h : Mark) (beta : QStar) (r : F)
    (he : B p (normal p g) (normal p h) = ofQ beta) (hr : r*r = mass (ofQ beta))
    (hm : massQ beta ≠ 𝟘) (n : TreeN) (x : H p) :
    let u := unitCol p (normal p g) (normal p h) beta r
    let f := normal p h
    program p (oriented g h beta n) x =
      r174AmbientRotation p u f (r240Powers (ofQ (cosine beta),sine beta r) n) x := by
    dsimp only
    let u := unitCol p (normal p g) (normal p h) beta r
    let f := normal p h
    let R := r240Powers (ofQ (cosine beta),sine beta r) n
    let G := oriented g h beta n
    have hf := unit_col_orth p (normal p g) f beta r (normal_unit p g) (normal_unit p h) he hr hm
    obtain ⟨hu,hv⟩ := r174Complement_coord p u f x hf
    have hc := orth_normal p (normal p g) f (r174PlaneComplement p u f x) beta r hr hm hu hv
    have hh := oriented_fixed p g h (r174PlaneComplement p u f x) beta hc hv n
    change program p G x = r174AmbientRotation p u f R x
    calc
      _ = program p G (A p (r174PlaneComplement p u f x) (r174PlaneProjection p u f x)) :=
        congrArg (program p G) (decompose p u f x).symm
      _ = A p (program p G (r174PlaneComplement p u f x)) (program p G (r174PlaneProjection p u f x)) :=
        EdgeLift.maps_add p _ (PlaneCompiler.program_pair p G) _ _
      _ = _ := by
        rw [hh]
        unfold r174AmbientRotation r174PlaneProjection r173RotationAction
        change A p (r174PlaneComplement p u f x)
          (program p G (frame p u f (B p x u,B p x f))) = _
        rw [unit_frame_action p g h beta r _ he hr hm n]
        rfl

end LocalStar.Rootless.NativeMixAmbient
