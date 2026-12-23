import PadFlat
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

def Prep (f : TreeN → C) (d : TreeN → TreeN) (J D : TreeN) :=
    ∀ t, L (s t) J → f (s t) = (𝟘,𝟘) ∨ L D (d t)

theorem constant (f : TreeN → C) (J D : TreeN) : Prep f (fun _ => D) J D :=
    fun _ _ => Or.inr (TreeN.le_refl _)

def wire (p : N) (c : Site) (z : TreeZ) (n : TreeN) (d : TreeN → TreeN) :=
    shifted p c z (clock d (tick n)) (paddedStream d (w p q n))

def used (p : N) (c : Site) (g : FFLateralSite) (T : H p → H p) (z : TreeZ)
    (a b n : TreeN) (κ K : F) (d : TreeN → TreeN) (i : Bool) (k : TreeN) (e : Bool)
    (r : TreeN) :=
    let u := clock (lag (path a b i) d) (checkpoint (path a b i) k e)
    (travel (CNNA.PaperERegeneration.machine p c g (routed p c T z a b) κ K)
      (CNNA.PaperEActivation.start p g (wire p c z n d) (u+r)) u).used i

theorem dark (p : N) (n : TreeN) : w p q n o = (𝟘,𝟘) := by
    rw [CNNA.PaperESpace.stream,initial_dark,initial_dark]

variable (hh : Native p c U U T R)
include hh

theorem enough (z : TreeZ) (a b : TreeN) (i : Bool)
    {D : TreeN} (hf : f o = (𝟘,𝟘)) (hd : Prep f d J D) :
    Spaced (signal p c T z a b J f i) (lag (path a b i) d) D := by
    intro t
    rcases TreeN.le_or_lt (path a b i) t with he|he
    · obtain ⟨k,rfl⟩ := TreeN.exists_of_le he
      rw [lag_add]
      rcases TreeN.le_or_lt (s k) J with hl|hl
      · rcases hd k hl with hf'|hD
        · left
          rw [arrives hh z a b f i hl,hf']
          have hz : mode (𝟘,𝟘) i = 𝟘 := by cases i <;> rfl
          rw [hz,dose,zero_mul,zero_mul,zero_add]
        · exact Or.inr hD
      · left
        rw [input_step hh]
        have he : field p c T z a b (shifted p c z J f) i (s (path a b i + k)) = 𝟘 := by
            rw [← TreeN.add_succ]
            have ha := shift_delivered_out hh z f b a hl
            cases i
            · have h₀ := congrArg Prod.snd ha; exact h₀
            · have h₀ := congrArg Prod.fst ha; exact h₀
        rw [he,dose,zero_mul,zero_mul,zero_add]
    · left
      rw [pre hh z J f (TreeN.succ_le_of_lt he) hf,pre hh z J f (TreeN.le_of_lt he) hf]

theorem actual (z : TreeZ) (a b n : TreeN) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ) :
    ∃ D, ∀ d, Prep (w p q n) d (tick n) D → ∀ k, L (s k) n → ∀ i e r,
        let xs := used p c g T z a b n κ K d i k e r
        Rest p g xs (book i e k).1 ∧ mass p g xs = num (book i e k).1 ∧
        FullSlots p g xs (book i e k).1 := by
    have hc (i : Bool) : Captures p c q n (routed p c T z a b) z i (path a b i) := by
        apply capture hh
        cases i
        · exact simultaneous q n hh z false a
        · exact simultaneous q n hh z true b
    obtain ⟨D,hD⟩ := both g (hc false) (hc true) hk hg hκ
    refine ⟨D,?_⟩
    intro d hd k hl i e r
    have hs (j : Bool) : Spaced (received p c (routed p c T z a b) n z j)
          (lag (path a b j) d) D := enough hh z a b j (dark p n) hd
    have h := hD _ _ (hs false) (hs true) k hl
    have h₁ : Settled p g κ K (expand (lag (path a b i) d)
        (received p c (routed p c T z a b) n z i)) (lag (path a b i) d) (path a b i) i k e := by
        cases i
        · exact (h.1 e).1
        · exact (h.1 e).2
    have hb := inserted hh z a b (tick n) i d (dark p n)
    have hshort := short (a := path a b i) (e := e) hl
    rw [station,TreeN.add_comm] at hshort
    have hflat : Flat (received p c (routed p c T z a b) n z i)
        (drv p c (routed p c T z a b) (wire p c z n d) i) (lag (path a b i) d)
        (checkpoint (path a b i) k e) := fun t ht => hb t (TreeN.le_trans ht hshort)
    have eq := machine_bridge g κ K hflat r
    dsimp only [used]
    rw [eq]
    exact h₁

end CNNA.PaperEPadding
