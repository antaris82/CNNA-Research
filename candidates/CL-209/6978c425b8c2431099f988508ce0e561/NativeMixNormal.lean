import NativeMixGivens

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixNormal
open ConjugateCompiler NativeMixOrbit NativeMixScaledOrbit NativeMixTurn NativeMixBasis NativeMixFixedBasis NativeMixFixedPlane
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "d" => r86C_haarDist
local notation "cap" => MarkerModulus.precision
local notation "C" => r173RotationCoord

def massQ (beta : QStar) : QStar := 𝟙 + -(beta*beta)
def factor (beta : QStar) (r : F) : F := r * ofQ (inv (massQ beta))
def unitCol (p : N) (b f : H p) (beta : QStar) (r : F) : H p :=
    S p (factor beta r) (z p b f (ofQ beta))

theorem mass_lift (beta : QStar) : ofQ (massQ beta) = mass (ofQ beta) := by
    unfold massQ mass
    rw [ofQ_add,ofQ_neg,ofQ_mul,ofQ_one]

theorem factor_norm (beta : QStar) (r : F) (hr : r*r = mass (ofQ beta))
    (hm : massQ beta ≠ 𝟘) : r*factor beta r = 𝟙 := by
    unfold factor
    rw [← mul_assoc,hr,← mass_lift,← ofQ_mul,mul_inv_cancel' hm,ofQ_one]

theorem unit_col_scale (p : N) (b f : H p) (beta : QStar) (r : F)
    (hr : r*r = mass (ofQ beta)) (hm : massQ beta ≠ 𝟘) :
    S p r (unitCol p b f beta r) = z p b f (ofQ beta) := by
    unfold unitCol
    rw [omegaHaarCompletion_scale_mul,factor_norm beta r hr hm,omegaHaarCompletion_scale_one]

theorem unit_col_orth (p : N) (b f : H p) (beta : QStar) (r : F)
    (hb : B p b b = 𝟙) (hf : B p f f = 𝟙) (hbf : B p b f = ofQ beta)
    (hr : r*r = mass (ofQ beta)) (hm : massQ beta ≠ 𝟘) :
    r170OrthonormalFrame p (unitCol p b f beta r) f := by
    refine ⟨?_,hf,?_⟩
    · unfold unitCol
      rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_self,z_energy p b f (ofQ beta) hb hf hbf,← hr]
      have h := factor_norm beta r hr hm
      have hh : factor beta r*(factor beta r*(r*r)) = (r*factor beta r)*(r*factor beta r) := by
        open PolyId in
        let X := PE.var TreeN.zero
        let Y := PE.var TreeN.one
        have hc : polyCheck (X*(X*(Y*Y))) ((Y*X)*(Y*X)) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [factor beta r,r]) hc
      rw [hh,h,mul_one]
    · unfold unitCol
      rw [omegaHaarCompletion_pair_scale_right,z_pair_f p b f (ofQ beta) hf hbf,mul_zero]

theorem scaled_to_unit (p : N) (b f : H p) (beta : QStar) (r : F) (x : C)
    (hr : r*r = mass (ofQ beta)) (hm : massQ beta ≠ 𝟘) :
    S p (factor beta r) (scaled p b f (ofQ beta) r x) =
      frame p (unitCol p b f beta r) f x := by
    rw [NativeMixChord.scaled_columns]
    unfold frame unitCol
    rw [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
      omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]
    rw [mul_comm (factor beta r) x.1,mul_comm (factor beta r) x.2,mul_assoc x.2,
      mul_comm (factor beta r) r,factor_norm beta r hr hm,mul_one]

theorem unit_frame_action (p : N) (g h : Mark) (beta : QStar) (r : F) (x : C)
    (he : B p (normal p g) (normal p h) = ofQ beta) (hr : r*r = mass (ofQ beta))
    (hm : massQ beta ≠ 𝟘) (n : TreeN) :
    program p (NativeMixOriented.oriented g h beta n) (frame p (unitCol p (normal p g) (normal p h) beta r) (normal p h) x) =
      frame p (unitCol p (normal p g) (normal p h) beta r) (normal p h)
        (r173RotationMul (r240Powers (ofQ (cosine beta),NativeMixOriented.sine beta r) n) x) := by
    rw [← scaled_to_unit p _ _ beta r x hr hm,EdgeLift.maps_scale p _ (PlaneCompiler.program_pair p _),
      NativeMixOriented.oriented_scaled p g h beta r x he hr n,scaled_to_unit p _ _ beta r _ hr hm]

theorem normalized_close (p : N) (b f : H p) (beta : QStar) (r : F) (m : TreeN)
    (hb : B p b b = 𝟙) (hf : B p f f = 𝟙) (hbf : B p b f = ofQ beta)
    (hr : r*r = mass (ofQ beta)) (hr0 : 𝟘 ≤ r) (hm : massQ beta ≠ 𝟘)
    (hbeta : ofQ beta*ofQ beta ≤ cap m) :
    d p (unitCol p b f beta r) (z p b f (ofQ beta)) ≤ cap m := by
    rw [← unit_col_scale p b f beta r hr hm,r87C_haarDist_comm]
    exact scaled_second_close p _ _ _ m (unit_col_orth p b f beta r hb hf hbf hr hm).1 hr hr0 hbeta

end LocalStar.Rootless.NativeMixNormal
