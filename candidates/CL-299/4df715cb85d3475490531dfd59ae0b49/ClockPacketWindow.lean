import NativeClockFilter
import OmegaCellTreeN

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.NativeClockFilter CNNA.ClockAxis CNNA.ModeClock CNNA.ClockReadoutBound
open CNNA.OmegaCellTreeN CNNA.TreeCellCoordinates CNNA.PaperFNativeSampling
namespace CNNA.ClockPacketWindow

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

def readout (b d : TreeN) (q x : C) : F :=
    read (S (shift b q) (gap b) (factor (traceHalf b q*traceHalf b q) d)) B x

theorem clock_read_nonnegative (b d : TreeN) (q x : C) (hq : r173RotationUnit q) :
        𝟘 ≤ readout b d q x := by
    obtain ⟨hp,he⟩ := actual_band_positive b q x hq d
    rw [readout,he]
    exact c109_mul_nonneg (TreeR.le_of_lt hp) (c109_add_nonneg (c109_mul_self_nonneg x.1) (c109_mul_self_nonneg x.2))

theorem path_lattice_supported (z v : C) (J : TreeN) (f : PathProfile) (hf : pathSupported J f)
        (n : TreeN) : pathSupported (J+n) (pathLattice z v f n) := by
    induction n with
    | nil =>
      change pathSupported (J+o) f
      rwa [TreeN.add_zero]
    | cons c n ih =>
      cases c
      change pathSupported (J+s n) (pathEvolve z v (pathLattice z v f n))
      rw [TreeN.add_succ]
      exact path_finite_speed z v _ _ ih

theorem actual_read (p : N) (c : CNNA.SixArm.Site) (b d J T : TreeN)
        (q z v : C) (hz : r173RotationUnit z) (hv : r173RotationUnit v)
        (f : PathProfile) (hf : pathSupported J f) (t a : TreeN) (ht : t ≤ₚ T) :
        readout b d q (pathCell p c (orbit p c (J+T) z v (pathPacket p c J f) t) a) =
        readout b d q (pathLattice z v f t a) := by
    rw [path_packet_exact p c J T z v hz hv f hf t ht,
      path_packet_read p c (J+t) _ (path_lattice_supported z v J f hf t)]

theorem prefix_congr (f g : TreeN → F) (n : TreeN)
        (h : ∀ i, i <ₚ n → f i=g i) : sumN f n=sumN g n := by
    induction n with
    | nil => rfl
    | cons c n ih =>
      cases c
      change f n+sumN f n=g n+sumN g n
      rw [h n (TreeN.lt_succ_self _),ih (fun i hi => h i (TreeN.lt_trans hi (TreeN.lt_succ_self _)))]

theorem actual_window (p : N) (c : CNNA.SixArm.Site) (b d J T n : TreeN)
        (q z v : C) (hz : r173RotationUnit z) (hv : r173RotationUnit v)
        (f : PathProfile) (hf : pathSupported J f) (a : TreeN → TreeN) (hn : n ≤ₚ T) :
        sumN (fun t => readout b d q (pathCell p c (orbit p c (J+T) z v (pathPacket p c J f) t) (a t))) n =
        sumN (fun t => readout b d q (pathLattice z v f t (a t))) n := by
    apply prefix_congr
    intro t ht
    exact actual_read p c b d J T q z v hz hv f hf t (a t)
      (TreeN.le_trans (TreeN.le_of_lt ht) hn)

theorem actual_window_nonnegative (p : N) (c : CNNA.SixArm.Site) (b d J T n : TreeN)
        (q z v : C) (hq : r173RotationUnit q) (f : PathProfile) (a : TreeN → TreeN) :
        𝟘 ≤ sumN (fun t => readout b d q (pathCell p c (orbit p c (J+T) z v (pathPacket p c J f) t) (a t))) n :=
    sum_nonnegative _ n (fun _ => clock_read_nonnegative _ _ _ _ hq)

end CNNA.ClockPacketWindow
