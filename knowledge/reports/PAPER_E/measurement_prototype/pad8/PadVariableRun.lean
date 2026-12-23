import PadRowwise
import PadRun
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService
namespace CNNA.PaperEPadding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "num" => (TreeR.natR : TreeN → F)
variable (g : FFLateralSite)
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
local notation "U" => r173RotationOne
local notation "drv" => CNNA.PaperEActivation.drive
variable {p : N} {c : Site} {z : TreeZ} {n a b k : TreeN} {κ K : F}
variable {T R : H p → H p} {d : TreeN → TreeN}

def variableEpoch (a b : TreeN) (d : TreeN → TreeN) (i : Bool) (k : TreeN) (e : Bool) :=
    clock (lag (path a b i) d) (checkpoint (path a b i) k e)

def variableBudget (a b n : TreeN) (d : TreeN → TreeN) := (a+b) + clock d (tick n)

theorem variable_reserve (a b : TreeN) (d : TreeN → TreeN) (i e : Bool) (hl : L (s k) n) :
    L (variableEpoch a b d i k e) (variableBudget a b n d) := by
    have hu := short (a := path a b i) (e := e) hl
    rw [station,TreeN.add_comm] at hu
    have hv := clock_mono (lag (path a b i) d) hu
    rw [clock_add] at hv
    have h : L (path a b i) (a+b) := by cases i; exact TreeN.le_add a b; exact TreeN.le_add_left b a
    exact TreeN.le_trans hv (TreeN.add_le_add_right _ h)

theorem variable_used (hh : Native p c U U T R) (z : TreeZ) (a b n : TreeN)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (d : TreeN → TreeN) (r : Bool → TreeN → TreeN)
    (hr : ∀ i, RowRelease p g κ K (received p c (routed p c T z a b) n z i) (r i) (station (path a b i) n))
    (hd : ∀ i, RowDominates (r i) (lag (path a b i) d) (station (path a b i) n))
    {k : TreeN} (hl : L (s k) n) (i e : Bool) (m : TreeN) :
    let xs := used p c g T z a b n κ K d i k e m
    Rest p g xs (book i e k).1 ∧ mass p g xs = num (book i e k).1 ∧ FullSlots p g xs (book i e k).1 := by
    have hc : Captures p c q n (routed p c T z a b) z i (path a b i) := by
        apply capture hh
        cases i
        · exact simultaneous q n hh z false a
        · exact simultaneous q n hh z true b
    have hs := short (a := path a b i) (e := e) hl
    have hrs : RowRelease p g κ K (received p c (routed p c T z a b) n z i) (r i) (checkpoint (path a b i) k e) :=
        fun t ht => hr i t (TreeN.lt_of_lt_of_le ht hs)
    have hds : RowDominates (r i) (lag (path a b i) d) (checkpoint (path a b i) k e) :=
        fun t ht => hd i t (TreeN.lt_of_lt_of_le ht hs)
    obtain ⟨j,hlo,hhi,_,hstate⟩ := rowwise p g hk hg (input_data hc).1 _ hrs hds
    have hj := forced (at_contact hc hl e) (contact_interior apparatus.out i e k) hlo hhi
    have hb := inserted hh z a b (tick n) i d (dark p n)
    have hshort := hs
    rw [station,TreeN.add_comm] at hshort
    have hflat : Flat (received p c (routed p c T z a b) n z i)
        (drv p c (routed p c T z a b) (wire p c z n d) i) (lag (path a b i) d)
        (checkpoint (path a b i) k e) := fun t ht => hb t (TreeN.le_trans ht hshort)
    have eq := machine_bridge g κ K hflat m
    dsimp only [used]
    rw [eq,padded,← hj]
    exact ⟨hstate,exact_mass p g hstate⟩

theorem variable_one_run (hh : Native p c U U T R) (z : TreeZ) (a b n : TreeN)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (d : TreeN → TreeN) (r : Bool → TreeN → TreeN)
    (hr : ∀ i, RowRelease p g κ K (received p c (routed p c T z a b) n z i) (r i) (station (path a b i) n))
    (hd : ∀ i, RowDominates (r i) (lag (path a b i) d) (station (path a b i) n)) :
    let X := travel (CNNA.PaperERegeneration.machine p c g (routed p c T z a b) κ K)
      (CNNA.PaperEActivation.start p g (wire p c z n d) (variableBudget a b n d))
    ∀ k, L (s k) n →
        (∀ i e, let xs := (X (variableEpoch a b d i k e)).used i
            Rest p g xs (book i e k).1 ∧ mass p g xs = num (book i e k).1 ∧ FullSlots p g xs (book i e k).1) ∧
        mass p g ((X (variableEpoch a b d false k false)).used false) +
        mass p g ((X (variableEpoch a b d true k false)).used true) = num k := by
    intro X k hl
    have h (i e : Bool) :
        let xs := (X (variableEpoch a b d i k e)).used i
        Rest p g xs (book i e k).1 ∧ mass p g xs = num (book i e k).1 ∧ FullSlots p g xs (book i e k).1 := by
        obtain ⟨m,hm⟩ := TreeN.exists_of_le (variable_reserve a b d i e hl)
        unfold X
        rw [hm]
        exact variable_used g hh z a b n hk hg d r hr hd hl i e m
    refine ⟨h,?_⟩
    rw [(h false false).2.1,(h true false).2.1,← TreeR.natR_add]
    exact congrArg num (total_after_zero apparatus.out k)

end CNNA.PaperEPadding
