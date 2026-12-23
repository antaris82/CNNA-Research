import Clicks
import BinaryGain
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow
namespace CNNA.PaperEActivation
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound
local notation "num" => (TreeR.natR : TreeN → F)
local notation "L" => TreeN.PathLE
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.IntrinsicCounter CNNA.PaperFOutletLimit CNNA.PaperETrain
local notation "C" => r173RotationCoord
local notation "G" => ffDRPRecordGain apparatus u
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperEFront CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap
open CNNA.PaperESpace CNNA.PaperECapture
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
open CNNA.PaperEExact

variable {p : N} {c : Site} {T R : H p → H p}

def Both (p : N) (c : Site) (T : H p → H p) (g : FFLateralSite) (q : C) (K : F)
    (n m d : TreeN) :=
  let r := m+d
  let V := recordStep p c T (Z r) (-Z r)
  Protocol p c g V K q n 𝟘 r r ∧ Protocol p c g V K q n (-Z d) m (r+d)

theorem certified_settings (hh : Native p c U U T R) (g : FFLateralSite)
    (b : Signed) (n m d : TreeN) (hb : certified b n = true) :
    Both p c T g ideal (kappa b) n m d :=
  two_settings hh ((certified_iff b n).mp hb) g m d

theorem finite_prototype (p : N) (c : Site) :
    ∃ T R : H p → H p, Native p c U U T R ∧
    ∀ n, ∃ a : TreeN, ∀ b j, L a b → L a j → ∀ g m d,
    Both p c T g ideal (TreeR.natR b) n m d ∧
    Both p c T g (launch p cubicWindow j) (TreeR.natR b) n m d := by
  obtain ⟨T,R,hh,_⟩ := ballistic_exists p c
  refine ⟨T,R,hh,fun n => ?_⟩
  obtain ⟨a,ha⟩ := finite_gain n
  obtain ⟨e,he⟩ := uniform_gain (launch_limit p cubicWindow cubic_long_window) n
  refine ⟨TreeN.maxN a e,fun b j hb hj g m d => ⟨?_,?_⟩⟩
  · exact two_settings hh (ha b (TreeN.le_trans (TreeN.le_maxN_left _ _) hb)) g m d
  · exact two_settings hh (he b j (TreeN.le_trans (TreeN.le_maxN_right _ _) hb)
      (TreeN.le_trans (TreeN.le_maxN_right _ _) hj)) g m d

end CNNA.PaperEActivation
