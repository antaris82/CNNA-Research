import Phase3_0184.GenesisDRPProtectedBridge
import Phase3_0200.FoilNativeFlow

open CSR CRing TField TOField TreeR ListOps LocalStar.Rootless
namespace LocalStar.Rootless.RegisterExistingComplex
open Energy FTree Ground

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "i2" => s (s o)
local notation "i4" => s (s i2)
private abbrev portRoot (g : FFLateralSite) : N := (ffBufferRead g.node g.arity g.out).root
private abbrev portA (g : FFLateralSite) := ffBufferRead g.node g.arity g.out
private abbrev portB (g : FFLateralSite) := ffRecordForeign g (s g.arity)
private abbrev firstChild (g : FFLateralSite) : Child (r248Arity g.arity) := Child.first (TreeN.zero_lt_succ (s g.arity))
private abbrev normalizer (g : FFLateralSite) := ffFoilAdjacentNormalizer g.arity
private abbrev angle (g : FFLateralSite) := ffRecordAngle g (s g.arity)
local notation "base" => portRoot
local notation "pA" => portA
local notation "pB" => portB
local notation "first" => firstChild
local notation "r" => normalizer
local notation "l" => angle

theorem register_anchor_left (g : FFLateralSite) :
    ffDRPRegisterCut g false = ⟨omegaStep o g.node i2,i4⟩ := rfl

theorem register_anchor_right (g : FFLateralSite) :
    ffDRPRegisterCut g true = ⟨omegaStep o g.node i4,i4⟩ := rfl

theorem register_width (g : FFLateralSite) (b : Bool) :
    r248Arity (ffDRPRegisterCut g b).b = s (s i4) := by cases b <;> rfl

theorem port_angle (g : FFLateralSite) : l g = ofQ (ffGapAdjacent g.arity) := by
    change ofQ (r248CEnergy g.arity (s g.arity)) =
        ofQ (((inv (r249P g.arity)*inv (r249P g.arity))*𝟘+𝟙)*r248CEnergy g.arity (s g.arity))
    rw [mul_zero,zero_add,one_mul]

theorem port_normalizer (g : FFLateralSite) :
    (r g*r g)*((𝟙 + -l g)*l g) = 𝟙 := by
    rw [port_angle]
    exact ff_foil_adjacent_normalizes g.arity (first g)

theorem port_native_J_rebase (p : N) (g : FFLateralSite) (x : H (base g)) :
    omegaHaarCompletion_rebase (base g) p (ffFoilAdjacentJ (base g) g.arity (first g) x) =
    omegaHaarSpectralComplex p (pA g) (pB g) (r g) (omegaHaarCompletion_rebase (base g) p x) := by
    change omegaHaarCompletion_rebase (base g) p
      (omegaHaarSpectralComplex (base g) (pA g) (pB g) (r g) x) = _
    unfold omegaHaarSpectralComplex omegaHaarCompletion_commutator
    simp only [omegaHaarCompletion_rebase_scale,omegaHaarCompletion_rebase_difference,omegaHaarCompletion_reminimize_rebase]

theorem port_native_J_square (p : N) (g : FFLateralSite) (x y : R) :
    let J := omegaHaarSpectralComplex p (pA g) (pB g) (r g)
    let v := omegaHaarSpectralPlane p (pA g) (pB g) (r g) (ffLateralOut p g o) x y
    J (J v) = omegaHaarCompletion_neg p v := by
    dsimp only
    exact omegaHaarSpectralPlane_complex_square p (pA g) (pB g) (r g) (l g) _
      (ff_record_foreign_angle_mode p g _ (TreeN.le_of_lt (TreeN.lt_succ_self _))) (port_normalizer g) x y

theorem port_native_rotor (p : N) (g : FFLateralSite) (x y : R) :
    let C := omegaHaarSpectralPlane p (pA g) (pB g) (r g) (ffLateralOut p g o)
    let z := r173RotationMul (ffFoilAdjacentCoord g.arity) (x,y)
    omegaHaarCompletion_responseStep p (pA g) (pB g) (C x y) = C z.1 z.2 := by
    dsimp only
    have he := r240_mode_plane_step p (pA g) (pB g) (l g) (r g) (ffLateralOut p g o)
      (ff_record_foreign_angle_mode p g _ (TreeN.le_of_lt (TreeN.lt_succ_self _))) (port_normalizer g) x y
    rw [port_angle] at he
    exact he


theorem port_mouth_rebase (p : N) (g : FFLateralSite) :
    omegaHaarCompletion_rebase (base g) p (r249Eta (base g) g.arity [first g]) = ffLateralOut p g o := by
    rw [r249_eta_cons]
    change omegaHaarCompletion_rebase (base g) p (omegaHaarCompletion_add (base g)
      (omegaHaarCompletion_scale (base g) (ofQ (inv (r249P g.arity))) (omegaHaarCompletion_zero (base g)))
      (r249Eval (base g) g.arity [] (first g))) = _
    rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    unfold ffLateralOut ffBufferMode p3jbBlock
    change omegaHaarCompletion_rebase (base g) p (r249Eval (base g) g.arity [] (first g)) =
      omegaHaarCompletion_rebase g.node p (r249Eval g.node g.arity [g.out] (first g))
    have he : r249Eval g.node g.arity [g.out] (first g) =
      omegaHaarCompletion_rebase (base g) g.node (r249Eval (base g) g.arity [] (first g)) := by
        change r228Block g.node (r249Base g.node g.arity) [g.out] (r249Amplitude g.arity (first g)) =
          r248Ancestor g.node (base g) g.arity (r249Amplitude g.arity (first g))
        exact (r228_block_reanchor g.node (r249Base g.node g.arity) [g.out] (r249Amplitude g.arity (first g))
          (r249_amp_balanced _ _)).trans (r249_ancestor_rebase g.node (base g) g.arity _
          (r249_amp_balanced _ _)).symm
    rw [he,omegaHaarCompletion_rebase_comp]

theorem port_native_chart_rebase (p : N) (g : FFLateralSite) (x y : R) :
    omegaHaarCompletion_rebase (base g) p (ffFoilAdjacentChart (base g) g.arity (first g) x y) =
      omegaHaarSpectralPlane p (pA g) (pB g) (r g) (ffLateralOut p g o) x y := by
    let v := r249Eta (base g) g.arity [first g]
    change omegaHaarCompletion_rebase (base g) p (omegaHaarCompletion_add (base g)
      (omegaHaarCompletion_scale (base g) x v)
      (omegaHaarCompletion_scale (base g) y (ffFoilAdjacentJ (base g) g.arity (first g) v))) = _
    rw [omegaHaarCompletion_rebase_add,omegaHaarCompletion_rebase_scale,omegaHaarCompletion_rebase_scale,
      port_native_J_rebase,show omegaHaarCompletion_rebase (base g) p v = ffLateralOut p g o from port_mouth_rebase p g]
    rfl

theorem port_native_transverse (p : N) (g : FFLateralSite) :
    omegaHaarSpectralComplex p (pA g) (pB g) (r g) (ffLateralOut p g o) =
      omegaHaarCompletion_scale p (-(r g)) (ffRecordTransverse p g (s g.arity)) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [r240_mode_V_pair p (pA g) (pB g) (l g) (r g) _ _
      (ff_record_foreign_angle_mode p g _ (TreeN.le_of_lt (TreeN.lt_succ_self _))),omegaHaarCompletion_pair_scale_right,neg_mul]
    rfl

end LocalStar.Rootless.RegisterExistingComplex
