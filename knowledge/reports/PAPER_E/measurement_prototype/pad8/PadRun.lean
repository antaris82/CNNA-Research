import PadBlocks
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion
open CNNA.PaperEService
namespace CNNA.PaperEPadding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "Ready" => ffDRPPhaseReady
local notation "num" => (TreeR.natR : TreeN → F)
variable (p : N) (g : FFLateralSite)

open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
variable {p} {c : Site} {W : H p → H p} {z : TreeZ} {n a b k t u : TreeN} {i : Bool} {κ K : F}
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "drv" => CNNA.PaperEActivation.drive
local notation "loc" => CNNA.PaperESpace.port
local notation "w" => CNNA.PaperESpace.stream
variable {T R : H p → H p} {d : TreeN → TreeN} {f : TreeN → C} {J : TreeN}

def budget (a b n E : TreeN) := (a+b) + clock (gaps E) (tick n)

def epoch (a b E : TreeN) (i : Bool) (k : TreeN) (e : Bool) :=
    clock (lag (path a b i) (gaps E)) (checkpoint (path a b i) k e)

def system (p : N) (c : Site) (g : FFLateralSite) (T : H p → H p) (z : TreeZ)
    (a b n : TreeN) (κ K : F) (E : TreeN) :=
    travel (CNNA.PaperERegeneration.machine p c g (routed p c T z a b) κ K)
      (CNNA.PaperEActivation.start p g (wire p c z n (gaps E)) (budget a b n E))

theorem enough_reserve (a b E : TreeN) (i e : Bool) (hl : L (s k) n) :
    L (epoch a b E i k e) (budget a b n E) := by
    have hu := short (a := path a b i) (e := e) hl
    rw [station,TreeN.add_comm] at hu
    have hv := clock_mono (lag (path a b i) (gaps E)) hu
    rw [clock_add] at hv
    have h : L (path a b i) (a+b) := by
        cases i
        · exact TreeN.le_add a b
        · exact TreeN.le_add_left b a
    exact TreeN.le_trans hv (TreeN.add_le_add_right _ h)

theorem one_run (hh : Native p c U U T R) (z : TreeZ) (a b n : TreeN)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ) :
    ∃ D, ∀ E, L D E →
      let X := system p c g T z a b n κ K E
      ∀ k, L (s k) n →
        (∀ i e, let xs := (X (epoch a b E i k e)).used i
          Rest p g xs (book i e k).1 ∧ mass p g xs = num (book i e k).1 ∧
          FullSlots p g xs (book i e k).1) ∧
        mass p g ((X (epoch a b E false k false)).used false) +
        mass p g ((X (epoch a b E true k false)).used true) = num k := by
    obtain ⟨D,hD⟩ := finite_blocks g hh z a b n hk hg hκ
    refine ⟨D,?_⟩
    intro E hE X k hl
    have h (i e : Bool) :
        let xs := (X (epoch a b E i k e)).used i
        Rest p g xs (book i e k).1 ∧ mass p g xs = num (book i e k).1 ∧
        FullSlots p g xs (book i e k).1 := by
        obtain ⟨r,hr⟩ := TreeN.exists_of_le (enough_reserve a b E i e hl)
        unfold X system
        rw [hr]
        exact hD E hE k hl i e r
    refine ⟨h,?_⟩
    rw [(h false false).2.1,(h true false).2.1,← TreeR.natR_add]
    exact congrArg num (total_after_zero apparatus.out k)

end CNNA.PaperEPadding
