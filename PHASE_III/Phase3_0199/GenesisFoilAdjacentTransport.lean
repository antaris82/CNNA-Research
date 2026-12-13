import Phase3_0166.GenesisSpectralReadout
import Phase3_0163.GenesisResponseGapSelection
import Rootless_Global.G572HaarSpectralCliffordPlane
import ConsolidatedR84.SqrtTotal

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "L" => ffGapAdjacent
local notation "G" => ffAngleEnergyQ
local notation "A" => r249Base
local notation "D" => (fun (o : N) (b : TreeN) (c : Child (r248Arity b)) => r249Deep o b (TreeN.succ b) [c])
local notation "U" => (fun (o : N) (b : TreeN) (c : Child (r248Arity b)) => r249Eta o b [c])

def ffFoilAdjacentNormalizer (b : TreeN) : F := r84C_sqrtR (TreeR.ofQ (inv (G (L b))))

theorem ff_foil_adjacent_defect_pos (b : TreeN) (c : Child (r248Arity b)) :
    (𝟘 : QStar) < G (L b) := by
  have h := p3cy_adjacent_angle_strict b c
  change (𝟘 : QStar) < L b ∧ L b < 𝟙 at h
  have hs := TOField.add_lt_add_left (-(L b)) h.2
  change -(L b)+L b < -(L b)+𝟙 at hs
  rw [neg_add_cancel,add_comm] at hs
  exact TOField.mul_pos hs h.1

theorem ff_foil_adjacent_normalizes (b : TreeN) (c : Child (r248Arity b)) :
    (ffFoilAdjacentNormalizer b*ffFoilAdjacentNormalizer b)*
      ((𝟙 + -TreeR.ofQ (L b))*TreeR.ofQ (L b)) = 𝟙 := by
  have hp := ff_foil_adjacent_defect_pos b c
  have hn : (𝟘 : F) ≤ TreeR.ofQ (inv (G (L b))) := by
    rw [← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos hp))
  unfold ffFoilAdjacentNormalizer
  rw [r84C_sqrtR_square _ hn]
  have he : (𝟙 + -TreeR.ofQ (L b))*TreeR.ofQ (L b) = TreeR.ofQ (G (L b)) := by
    unfold ffAngleEnergyQ
    rw [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_one,TreeR.ofQ_neg]
  rw [he,← TreeR.ofQ_mul,inv_mul_cancel' (LocalStar.ne_zero_of_pos hp),TreeR.ofQ_one]

def ffFoilAdjacentChart (o : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) : H o :=
  omegaHaarSpectralPlane o (A o b) (D o b c) (ffFoilAdjacentNormalizer b) (U o b c) x y

def ffFoilAdjacentJ (o : N) (b : TreeN) (c : Child (r248Arity b)) : H o → H o :=
  omegaHaarSpectralComplex o (A o b) (D o b c) (ffFoilAdjacentNormalizer b)

def ffFoilAdjacentRead (o : N) (b : TreeN) (c : Child (r248Arity b)) (z : H o) : F × F :=
  (B o (U o b c) z,B o (ffFoilAdjacentJ o b c (U o b c)) z)

theorem ff_foil_adjacent_read_chart (o : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    ffFoilAdjacentRead o b c (ffFoilAdjacentChart o b c x y) = (x,y) := by
  have he := p3cy_adjacent_angle_unit o b c
  rw [← omegaHaarCompletion_pair_self] at he
  apply Prod.ext
  · change B o (U o b c) (omegaHaarSpectralPlane o (A o b) (D o b c)
      (ffFoilAdjacentNormalizer b) (U o b c) x y) = x
    rw [omegaHaarSpectralPlane_pair_left,he,mul_one]
  · change B o (omegaHaarSpectralComplex o (A o b) (D o b c) (ffFoilAdjacentNormalizer b) (U o b c))
      (omegaHaarSpectralPlane o (A o b) (D o b c) (ffFoilAdjacentNormalizer b) (U o b c) x y) = y
    rw [omegaHaarSpectralPlane_pair_right o (A o b) (D o b c) (ffFoilAdjacentNormalizer b)
      (TreeR.ofQ (L b)) (U o b c) (p3cy_adjacent_angle_mode o b c) (ff_foil_adjacent_normalizes b c),he,mul_one]

theorem ff_foil_adjacent_chart_pair (o : N) (b : TreeN) (c : Child (r248Arity b)) (x y s t : F) :
    B o (ffFoilAdjacentChart o b c x y) (ffFoilAdjacentChart o b c s t) = x*s+y*t := by
  change B o (omegaHaarCompletion_add o (omegaHaarCompletion_scale o x (U o b c))
    (omegaHaarCompletion_scale o y (ffFoilAdjacentJ o b c (U o b c)))) (ffFoilAdjacentChart o b c s t) = _
  have hr := ff_foil_adjacent_read_chart o b c s t
  have h₁ : B o (U o b c) (ffFoilAdjacentChart o b c s t) = s := congrArg Prod.fst hr
  have h₂ : B o (ffFoilAdjacentJ o b c (U o b c)) (ffFoilAdjacentChart o b c s t) = t := congrArg Prod.snd hr
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left,h₁,h₂]

theorem ff_foil_adjacent_chart_complex (o : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    ffFoilAdjacentJ o b c (ffFoilAdjacentChart o b c x y) = ffFoilAdjacentChart o b c (-y) x :=
  omegaHaarSpectralPlane_complex o (A o b) (D o b c) (ffFoilAdjacentNormalizer b)
    (TreeR.ofQ (L b)) (U o b c) (p3cy_adjacent_angle_mode o b c) (ff_foil_adjacent_normalizes b c) x y

def ffFoilAdjacentTransport (o : N) (b d : TreeN) (c : Child (r248Arity b)) (e : Child (r248Arity d)) (z : H o) : H o :=
  let xy := ffFoilAdjacentRead o b c z
  ffFoilAdjacentChart o d e xy.1 xy.2

theorem ff_foil_adjacent_transport_chart (o : N) (b d : TreeN) (c : Child (r248Arity b))
    (e : Child (r248Arity d)) (x y : F) :
    ffFoilAdjacentTransport o b d c e (ffFoilAdjacentChart o b c x y) = ffFoilAdjacentChart o d e x y := by
  unfold ffFoilAdjacentTransport
  rw [ff_foil_adjacent_read_chart]

theorem ff_foil_adjacent_transport_pair (o : N) (b d : TreeN) (c : Child (r248Arity b))
    (e : Child (r248Arity d)) (x y s t : F) :
    B o (ffFoilAdjacentTransport o b d c e (ffFoilAdjacentChart o b c x y))
      (ffFoilAdjacentTransport o b d c e (ffFoilAdjacentChart o b c s t)) =
    B o (ffFoilAdjacentChart o b c x y) (ffFoilAdjacentChart o b c s t) := by
  rw [ff_foil_adjacent_transport_chart,ff_foil_adjacent_transport_chart,
    ff_foil_adjacent_chart_pair,ff_foil_adjacent_chart_pair]

theorem ff_foil_adjacent_transport_comp (o : N) (b d f : TreeN) (c : Child (r248Arity b))
    (e : Child (r248Arity d)) (g : Child (r248Arity f)) (z : H o) :
    ffFoilAdjacentTransport o d f e g (ffFoilAdjacentTransport o b d c e z) =
      ffFoilAdjacentTransport o b f c g z := by
  change ffFoilAdjacentTransport o d f e g (ffFoilAdjacentChart o d e
    (ffFoilAdjacentRead o b c z).1 (ffFoilAdjacentRead o b c z).2) = _
  exact ff_foil_adjacent_transport_chart o d f e g _ _

theorem ff_foil_adjacent_transport_J (o : N) (b d : TreeN) (c : Child (r248Arity b))
    (e : Child (r248Arity d)) (x y : F) :
    ffFoilAdjacentTransport o b d c e (ffFoilAdjacentJ o b c (ffFoilAdjacentChart o b c x y)) =
      ffFoilAdjacentJ o d e (ffFoilAdjacentTransport o b d c e (ffFoilAdjacentChart o b c x y)) := by
  rw [ff_foil_adjacent_chart_complex,ff_foil_adjacent_transport_chart,ff_foil_adjacent_transport_chart,
    ff_foil_adjacent_chart_complex]

theorem ff_foil_adjacent_transport_return (o : N) (b d : TreeN) (c : Child (r248Arity b))
    (e : Child (r248Arity d)) (x y : F) :
    ffFoilAdjacentTransport o d b e c (ffFoilAdjacentTransport o b d c e (ffFoilAdjacentChart o b c x y)) =
      ffFoilAdjacentChart o b c x y := by
  rw [ff_foil_adjacent_transport_comp,ff_foil_adjacent_transport_chart]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_adjacent_defect_pos
#print axioms LocalStar.Rootless.ff_foil_adjacent_normalizes
#print axioms LocalStar.Rootless.ff_foil_adjacent_read_chart
#print axioms LocalStar.Rootless.ff_foil_adjacent_chart_pair
#print axioms LocalStar.Rootless.ff_foil_adjacent_chart_complex
#print axioms LocalStar.Rootless.ff_foil_adjacent_transport_chart
#print axioms LocalStar.Rootless.ff_foil_adjacent_transport_pair
#print axioms LocalStar.Rootless.ff_foil_adjacent_transport_comp
#print axioms LocalStar.Rootless.ff_foil_adjacent_transport_J
#print axioms LocalStar.Rootless.ff_foil_adjacent_transport_return
