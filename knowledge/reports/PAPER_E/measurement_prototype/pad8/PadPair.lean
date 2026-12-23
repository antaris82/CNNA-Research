import PadTape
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
def Settled (p : N) (g : FFLateralSite) (κ K : F) (Z : TreeN → F)
    (d : TreeN → TreeN) (a : TreeN) (i : Bool) (k : TreeN) (e : Bool) :=
    let xs := tape p g κ P K Z (clock d (checkpoint a k e))
    Rest p g xs (book i e k).1 ∧ mass p g xs = num (book i e k).1 ∧
        FullSlots p g xs (book i e k).1

theorem short {e : Bool} (hl : L (s k) n) :
    L (checkpoint a k e) (station a n) := by
    refine TreeN.le_trans ?_ (station_mono a hl)
    cases e with
    | false => exact TreeN.le_refl _
    | true => exact TreeN.add_le_add_right a (TreeN.le_succ _)

theorem one_arm (hc : Captures p c q n W z i a) (hk : 𝟘 ≤ K)
    (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ) :
    ∃ D, ∀ d, Spaced (received p c W n z i) d D →
      ∀ k, L (s k) n → ∀ e, Settled p g κ K (expand d (received p c W n z i)) d a i k e := by
    obtain ⟨hw,hh⟩ := input_data hc
    obtain ⟨D,hD⟩ := finite p g hk hg hκ hw hh (station a n)
    refine ⟨D,?_⟩
    intro d hd k hl e
    obtain ⟨j,hlo,hhi,hj⟩ := hD (checkpoint a k e) (short hl)
    have h := forced (at_contact hc hl e) (contact_interior apparatus.out i e k) hlo hhi
    unfold Settled
    rw [padded,← h]
    exact ⟨hj d hd,exact_mass p g (hj d hd)⟩

theorem both (ha : Captures p c q n W z false a) (hb : Captures p c q n W z true b)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ) :
    ∃ D, ∀ dA dB, Spaced (received p c W n z false) dA D →
      Spaced (received p c W n z true) dB D → ∀ k, L (s k) n →
      (∀ e, Settled p g κ K (expand dA (received p c W n z false)) dA a false k e ∧
        Settled p g κ K (expand dB (received p c W n z true)) dB b true k e) ∧
      mass p g (tape p g κ P K (expand dA (received p c W n z false))
        (clock dA (station a (s k)))) +
      mass p g (tape p g κ P K (expand dB (received p c W n z true))
        (clock dB (station b (s k)))) = num k := by
    obtain ⟨r,hr⟩ := one_arm g ha hk hg hκ
    obtain ⟨h,hh⟩ := one_arm g hb hk hg hκ
    refine ⟨r+h,?_⟩
    intro dA dB hA hB k hl
    have eA := hr dA (weaken hA (TreeN.le_add r h)) k hl
    have eB := hh dB (weaken hB (TreeN.le_add_left h r)) k hl
    refine ⟨fun e => ⟨eA e,eB e⟩,?_⟩
    have he (x y v w : F) (h1 : x = v) (h2 : y = w) : x+y = v+w := by rw [h1,h2]
    exact (he _ _ _ _ (eA false).2.1 (eB false).2.1).trans
        ((TreeR.natR_add _ _).symm.trans (congrArg num (total_after_zero apparatus.out k)))

theorem machine_bridge {d : TreeN → TreeN} {Y : TreeN → F} {x : H p}
    (κ K : F) (h : Flat Y (CNNA.PaperEActivation.drive p c W x i) d t) (r : TreeN) :
    (travel (CNNA.PaperERegeneration.machine p c g W κ K)
      (CNNA.PaperEActivation.start p g x (clock d t+r)) (clock d t)).used i =
    tape p g κ P K (expand d Y) (clock d t) := by
    rw [CNNA.PaperERegeneration.realized,padded]
    exact tape_equal p g κ K h

end CNNA.PaperEPadding
