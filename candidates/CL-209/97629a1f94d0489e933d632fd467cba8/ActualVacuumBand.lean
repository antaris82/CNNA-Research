import FiniteVacuumBand
import GGlobalClockDraft
import Phase3_0203.FoilO6QuadratureUncertainty

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ActualVacuumBand
open Energy FTree Ground
open PaperG.Dynamics FiniteVacuumBand

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "X" => ffLateralOut
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero

def signal (p : N) (g : FFLateralSite) (r : QStar) (m : TreeN) : H p :=
  ffO6Quadrature p g (ffO6TaperWeight (ofQ r) m) m (X p g o)

def calibratedCut (p : N) (g : FFLateralSite) (k : TreeN) (ω : QStar) (u : H p) : H p :=
  r181AlgebraRep p (r181AlgebraScale p (ofQ ω) (clockCut p g k)) u

theorem signal_in_first_excited_mode (p : N) (g : FFLateralSite) (r : QStar) (m : TreeN)
    (hm : TreeN.PathLT o m) :
    signal p g r m = S p (ffO6TaperWeight (ofQ r) m o) (X p g (s o)) := by
  let w := ffO6TaperWeight (ofQ r) m
  have hu : ffO6WeightedWindow p g w false m (X p g o) = S p (w o) (X p g (s o)) :=
    ff_o6_window_inside p g w false m o hm
  have hl : ffO6WeightedWindow p g w true m (X p g o) = Z p :=
    ff_o6_window_lower_first p g w m
  unfold signal ffO6Quadrature
  rw [hu, hl, omegaHaarCompletion_add_zero]

theorem clock_cut_positive (p : N) (g : FFLateralSite) (k : TreeN) (ω : QStar)
    (hω : 𝟘 ≤ ω) (u : H p) :
    𝟘 ≤ B p u (calibratedCut p g k ω u) := by
  unfold calibratedCut
  rw [r181AlgebraScale_rep, omegaHaarCompletion_pair_scale_right]
  exact r84C_mul_nonneg (TreeR.ofQ_le_ofQ hω) (clockCut_positive p g k u)

theorem vacuum_atom_data (p : N) (g : FFLateralSite) (r ω : QStar) (m k : TreeN)
    (hr : 𝟘 ≤ r) (hm : TreeN.PathLT o m) (hk : TreeN.PathLT (s o) k) :
    calibratedCut p g k ω (X p g o) = Z p ∧
    calibratedCut p g k ω (signal p g r m) = S p (ofQ ω) (signal p g r m) ∧
    B p (signal p g r m) (X p g o) = 𝟘 ∧ E p (signal p g r m) = ofQ r := by
  have hc₀ : ffO6LadderCount o = 𝟘 := by
    change ofQ (natCast (K := QStar) o) = _
    exact ofQ_zero
  have hc₁ : ffO6LadderCount (s o) = 𝟙 := by
    change ofQ (natCast (K := QStar) TreeN.one) = _
    rw [natCast_one, ofQ_one]
  obtain ⟨_, hzero, hweight, _, _⟩ :=
    ff_o6_taper_vacuum_energies p g (ofQ r) (TreeR.ofQ_le_ofQ hr) m hm
  refine ⟨?_, ?_, hzero, hweight⟩
  · rw [calibratedCut, r181AlgebraScale_rep,
      (clockCut_mode p g k o).2 (TreeN.lt_trans (TreeN.zero_lt_succ _) hk),
      hc₀, omegaHaarCompletion_scale_zero, omegaHaarCompletion_scale_zeroVector]
  · rw [signal_in_first_excited_mode p g r m hm, calibratedCut, r181AlgebraScale_rep,
      r181AlgebraRep_scale, (clockCut_mode p g k (s o)).2 hk, hc₁, omegaHaarCompletion_scale_one]

theorem vacuum_band_read_in (p : N) (g : FFLateralSite) (r ω a b : QStar) (m k : TreeN)
    (hr : 𝟘 ≤ r) (hm : TreeN.PathLT o m) (hk : TreeN.PathLT (s o) k)
    (h : a ≤ ω ∧ ω ≤ b) :
    ofQ (bandMass a b [(ω,r)]) = E p (signal p g r m) := by
  rw [bandMass, bandMass, add_zero, inBand, ite_eq_left h,
    (vacuum_atom_data p g r ω m k hr hm hk).2.2.2]

theorem vacuum_band_read_out (r ω a b : QStar)
    (h : ¬ (a ≤ ω ∧ ω ≤ b)) :
    ofQ (bandMass a b [(ω,r)]) = 𝟘 := by
  rw [bandMass, bandMass, add_zero, inBand, ite_eq_right h, ofQ_zero]

theorem vacuum_weight_le_band_probe (p : N) (g : FFLateralSite) (r ω a b : QStar) (m k : TreeN)
    (hr : 𝟘 ≤ r) (hm : TreeN.PathLT o m) (hk : TreeN.PathLT (s o) k)
    (ha : 𝟘 < a) (hb : 𝟘 < b) (h : a ≤ ω ∧ ω ≤ b) :
    E p (signal p g r m) ≤ ofQ ((a+b) * rationalProbe a b [(ω,r)]) := by
  have hl : legal [(ω,r)] := by
    intro x hx
    have he := List.mem_singleton.mp hx
    rw [he]
    exact ⟨TOField.le_trans (TOField.le_of_lt ha) h.1, hr⟩
  rw [← vacuum_band_read_in p g r ω a b m k hr hm hk h]
  exact TreeR.ofQ_le_ofQ (finite_band_error a b _ ha hb _ hl (TOField.le_refl _))

end LocalStar.Rootless.ActualVacuumBand

#print axioms LocalStar.Rootless.ActualVacuumBand.signal_in_first_excited_mode
#print axioms LocalStar.Rootless.ActualVacuumBand.clock_cut_positive
#print axioms LocalStar.Rootless.ActualVacuumBand.vacuum_atom_data
#print axioms LocalStar.Rootless.ActualVacuumBand.vacuum_band_read_in
#print axioms LocalStar.Rootless.ActualVacuumBand.vacuum_band_read_out
#print axioms LocalStar.Rootless.ActualVacuumBand.vacuum_weight_le_band_probe
