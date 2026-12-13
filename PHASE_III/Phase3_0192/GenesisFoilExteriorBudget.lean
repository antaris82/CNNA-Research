import Phase3_0176.GenesisPhaseStationarity
import Phase3_0190.GenesisFoilResidualRace
import Phase3_0007.ChainCoordinates

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "L" => ffLateralLimit
local notation "I" => cnnaMemory_iter
local notation "Y" => ffLateralIn
local notation "X" => ffLateralOut

def ffFoilFreshEnergy (p : N) (g : FFLateralSite) (x : H p) (n : TreeN) : F :=
  SComplex.sumRL (p3gPrefix n) (fun j => B p (Y p g j) x * B p (Y p g j) x)

theorem ff_foil_fresh_prefix_balance (p : N) (g : FFLateralSite) (x : H p) (n : TreeN) :
    E p (P p (ffPhaseOutput g) (I p (L p g false) n x)) =
      E p (P p (ffPhaseOutput g) x) + ffFoilFreshEnergy p g x n := by
  induction n with
  | nil =>
    change E p (P p (ffPhaseOutput g) x) = E p (P p (ffPhaseOutput g) x) + 𝟘
    rw [add_zero]
  | cons k n ih =>
    cases k
    change E p (P p (ffPhaseOutput g) (I p (L p g false) (s n) x)) =
      E p (P p (ffPhaseOutput g) x) +
        (B p (Y p g n) x * B p (Y p g n) x + ffFoilFreshEnergy p g x n)
    rw [ff_stationarity_capture_step p g n x,ih,add_assoc,
      add_comm (ffFoilFreshEnergy p g x n) (B p (Y p g n) x * B p (Y p g n) x)]

private theorem foil_lateral_iter_energy (p : N) (g : FFLateralSite) (x : H p) (n : TreeN) :
    E p (I p (L p g false) n x) = E p x := by
  induction n with
  | nil => rfl
  | cons k n ih =>
    cases k
    change E p (L p g false (I p (L p g false) n x)) = E p x
    rw [ff_lateral_limit_energy,ih]

theorem ff_foil_fresh_prefix_budget (p : N) (g : FFLateralSite) (x : H p) (n : TreeN) :
    E p (P p (ffPhaseOutput g) x) + ffFoilFreshEnergy p g x n ≤ E p x := by
  rw [← ff_foil_fresh_prefix_balance p g x n,← foil_lateral_iter_energy p g x n]
  exact omegaHaarCompletion_reminimize_energy_le p (ffPhaseOutput g) (I p (L p g false) n x)

theorem ff_foil_fresh_total_bound (p : N) (g : FFLateralSite) (x : H p) (n : TreeN) :
    ffFoilFreshEnergy p g x n ≤ E p x := by
  have h := TreeR.add_le_add_right (ffFoilFreshEnergy p g x n)
      (omegaHaarCompletion_energy_nonneg p (P p (ffPhaseOutput g) x))
  rw [zero_add] at h
  exact TreeR.le_trans h (ff_foil_fresh_prefix_budget p g x n)

theorem ff_foil_lateral_sample_read (p : N) (g : FFLateralSite) (x : H p) (n : TreeN) :
    B p (X p g o) (I p (L p g false) (s n) x) = B p (Y p g n) x := by
  change B p (X p g o) (L p g false (I p (L p g false) n x)) = _
  rw [ff_lateral_limit_entry_pullback,ff_stationarity_inlet_pullback,TreeN.add_zero]

theorem ff_foil_inlet_prefix_realization (p : N) (g : FFLateralSite) (l : List TreeN)
    (hl : NodupL l) (c : TreeN → F) (n : TreeN) (hn : InL n l) :
    B p (X p g o) (I p (L p g false) (s n) (p3bFiniteLinearSum p l (Y p g) c)) = c n := by
  rw [ff_foil_lateral_sample_read]
  have hg : ffCycleGram p (Y p g) := ff_buffer_arm_gram p g.node g.arity g.inlet
  rw [p3b_orthogonal_coefficient p l hl (Y p g) c (fun j k _ _ h => hg.2 j k h) n hn,
    hg.1,mul_one]

theorem ff_foil_race_cell_cut_fixed (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity))
    (a b : F) : P p (ffBufferRead g.node g.arity c) (ffFoilRaceCell p g.node g.arity c a b) =
      ffFoilRaceCell p g.node g.arity c a b := by
  unfold ffFoilRaceCell
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,ff_buffer_read_same,ff_buffer_read_same]

theorem ff_foil_race_cell_frozen (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity))
    (hc : c.idx ≠ g.out.idx) (hi : c.idx ≠ g.inlet.idx) (a b : F) (n : TreeN) :
    I p (L p g false) n (ffFoilRaceCell p g.node g.arity c a b) =
      ffFoilRaceCell p g.node g.arity c a b := by
  let r := ffFoilRaceCell p g.node g.arity c a b
  have h := ff_lateral_other_cut_fixed p g false c hc hi r
  rw [show P p (ffBufferRead g.node g.arity c) r = r from ff_foil_race_cell_cut_fixed p g c a b] at h
  change I p (L p g false) n r = r
  induction n with
  | nil => rfl
  | cons k n ih =>
    cases k
    change L p g false (I p (L p g false) n r) = r
    rw [ih]
    exact h

theorem ff_foil_race_cell_fresh_orthogonal (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity))
    (hc : c.idx ≠ g.out.idx) (a b t : F) (j : TreeN) :
    B p (ffFoilRaceCell p g.node g.arity c a b) (S p t (X p g j)) = 𝟘 := by
  have hf := ff_foil_race_cell_cut_fixed p g c a b
  rw [omegaHaarCompletion_pair_scale_right,← hf,omegaHaarCompletion_reminimize_selfAdjoint]
  change t * B p (ffFoilRaceCell p g.node g.arity c a b)
    (P p (ffBufferRead g.node g.arity c) (X p g j)) = 𝟘
  rw [show P p (ffBufferRead g.node g.arity c) (X p g j) = omegaHaarCompletion_zero p from
    ff_buffer_read_cross p g.node g.arity c g.out hc j,omegaHaarCompletion_pair_zero_right,mul_zero]

theorem ff_foil_race_cell_fresh_energy (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity))
    (hc : c.idx ≠ g.out.idx) (a b t : F) (j : TreeN) :
    E p (A p (ffFoilRaceCell p g.node g.arity c a b) (S p t (X p g j))) = (a*a+b*b)+t*t := by
  let x := ffFoilRaceCell p g.node g.arity c a b
  let y := S p t (X p g j)
  have hxy : B p x y = 𝟘 := ff_foil_race_cell_fresh_orthogonal p g c hc a b t j
  have hyx : B p y x = 𝟘 := by rw [omegaHaarCompletion_pair_comm,hxy]
  calc
    E p (A p x y) = E p x + E p y := by
      rw [← omegaHaarCompletion_pair_self p (A p x y),omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hxy,hyx,add_zero,zero_add,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    _ = (a*a+b*b)+t*t := by
      change E p (ffFoilRaceCell p g.node g.arity c a b) + E p (S p t (X p g j)) = _
      rw [ff_foil_race_cell_energy,omegaHaarCompletion_energy_scale,
        ← omegaHaarCompletion_pair_self p (X p g j),show B p (X p g j) (X p g j) = 𝟙 from
        (ff_buffer_arm_gram p g.node g.arity g.out).1 j,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_fresh_prefix_balance
#print axioms LocalStar.Rootless.ff_foil_fresh_prefix_budget
#print axioms LocalStar.Rootless.ff_foil_fresh_total_bound
#print axioms LocalStar.Rootless.ff_foil_lateral_sample_read
#print axioms LocalStar.Rootless.ff_foil_inlet_prefix_realization
#print axioms LocalStar.Rootless.ff_foil_race_cell_cut_fixed
#print axioms LocalStar.Rootless.ff_foil_race_cell_frozen
#print axioms LocalStar.Rootless.ff_foil_race_cell_fresh_orthogonal
#print axioms LocalStar.Rootless.ff_foil_race_cell_fresh_energy
