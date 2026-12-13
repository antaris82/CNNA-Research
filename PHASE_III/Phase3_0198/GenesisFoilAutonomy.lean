import Phase3_0097.CoreDistance
import Phase3_0166.GenesisSpectralReadout
import Phase3_0163.GenesisResponseGapSelection
import Phase3_0197.GenesisFoilLogicalBoundary

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

open Energy FTree Ground

section Interface
variable {X Y : Type}

theorem ff_foil_autonomy_fibre (read : X → Y) (step : X → X) (top : Y → Y)
    (h : ∀ x, read (step x) = top (read x)) (x y : X)
    (he : read x = read y) : read (step x) = read (step y) :=
  (h x).trans ((congrArg top he).trans (h y).symm)

theorem ff_foil_autonomy_section_iff (read : X → Y) (step : X → X) (lift : Y → X)
    (hs : ∀ y, read (lift y) = y) :
    (∀ x y, read x = read y → read (step x) = read (step y)) ↔
    (∀ x, read (step x) = read (step (lift (read x)))) := by
  constructor
  · intro h x
    exact h x (lift (read x)) (hs (read x)).symm
  · intro h x y he
    exact (h x).trans ((congrArg (fun z => read (step (lift z))) he).trans (h y).symm)

theorem ff_foil_autonomy_unique (read : X → Y) (step : X → X) (lift : Y → X)
    (hs : ∀ y, read (lift y) = y) (a b : Y → Y)
    (ha : ∀ x, read (step x) = a (read x))
    (hb : ∀ x, read (step x) = b (read x)) (y : Y) : a y = b y := by
  have h := (ha (lift y)).symm.trans (hb (lift y))
  rw [hs y] at h
  exact h

theorem ff_foil_autonomy_read_no_factor (read : X → Y) (step : X → X)
    (x y : X) (he : read x = read y) (hn : read (step x) ≠ read (step y)) :
    ¬ ∃ top : Y → Y, ∀ z, read (step z) = top (read z) := by
  intro h
  obtain ⟨top,ht⟩ := h
  exact hn (ff_foil_autonomy_fibre read step top ht x y he)

end Interface

theorem ff_foil_wave_read_autonomy (q : TreeN) (k : QStar) (n : TreeN)
    (u v : R186DiracCore q) (c : Child q) (w : Word (Child q))
    (h : p3cuCoreRead u (c::w) = p3cuCoreRead v (c::w)) :
    p3cuCoreRead (p3cuCoreIterate q k n u) (c::w) =
      p3cuCoreRead (p3cuCoreIterate q k n v) (c::w) := by
  change ( (p3cuCoreIterate q k n u).2.fn (c::w), (p3cuCoreIterate q k n u).1.fn (c::w)) =
    ((p3cuCoreIterate q k n v).2.fn (c::w), (p3cuCoreIterate q k n v).1.fn (c::w))
  rw [p3cu_core_iterate_read q k n u c w,p3cu_core_iterate_read q k n v c w]
  exact congrArg (p3ctWaveIterate k (omegaHaarWordRate q (c::w)) n) h

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "C" => omegaHaarCompletion_commutator
local notation "F" => TreeR.ofQ

theorem ff_foil_residual_commutator_pair (o : N) (a d : OmegaHaarAnchorIndex)
    (l : QStar) (x : H o) (h : OmegaHaarAngleMode o a d (F l) x) :
    B o (C o a d x) (C o a d x) = F (ffAngleEnergyQ l) * B o x x := by
  rw [← ff_spectral_cross_paired o a d x x,ff_spectral_cross_mode o a d l x h,
    omegaHaarCompletion_pair_scale_right]

theorem ff_foil_residual_scaled_pair (o : N) (a d : OmegaHaarAnchorIndex)
    (l r : QStar) (x : H o) (h : OmegaHaarAngleMode o a d (F l) x) :
    B o (S o (F r) (C o a d x)) (S o (F r) (C o a d x)) =
      F (r*r*ffAngleEnergyQ l) * B o x x := by
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    ff_foil_residual_commutator_pair o a d l x h,← mul_assoc,← mul_assoc,
    ← TreeR.ofQ_mul,← TreeR.ofQ_mul]

theorem ff_foil_residual_adjacent_scaled_pair (o : N) (b : TreeN) (c : Child (r248Arity b)) :
    let x := r249Eta o b [c]
    let a := r249Base o b
    let d := r249Deep o b (TreeN.succ b) [c]
    let l := ffGapAdjacent b
    let p := r249P b
    B o (S o (F p) (C o a d x)) (S o (F p) (C o a d x)) = F (p*p*ffAngleEnergyQ l) := by
  have he := p3cy_adjacent_angle_unit o b c
  rw [← omegaHaarCompletion_pair_self] at he
  change B o (S o (F (r249P b)) (C o (r249Base o b) (r249Deep o b (TreeN.succ b) [c]) (r249Eta o b [c])))
    (S o (F (r249P b)) (C o (r249Base o b) (r249Deep o b (TreeN.succ b) [c]) (r249Eta o b [c]))) =
      F (r249P b*r249P b*ffAngleEnergyQ (ffGapAdjacent b))
  rw [ff_foil_residual_scaled_pair o _ _ (ffGapAdjacent b) (r249P b) _ (p3cy_adjacent_angle_mode o b c),he,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_autonomy_fibre
#print axioms LocalStar.Rootless.ff_foil_autonomy_section_iff
#print axioms LocalStar.Rootless.ff_foil_autonomy_unique
#print axioms LocalStar.Rootless.ff_foil_autonomy_read_no_factor
#print axioms LocalStar.Rootless.ff_foil_wave_read_autonomy
#print axioms LocalStar.Rootless.ff_foil_residual_commutator_pair
#print axioms LocalStar.Rootless.ff_foil_residual_scaled_pair
#print axioms LocalStar.Rootless.ff_foil_residual_adjacent_scaled_pair
