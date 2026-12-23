import ServiceTrain
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion
namespace CNNA.PaperEService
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

def checkpoint (a k : TreeN) (e : Bool) :=
    if e then s (s (s (tick k))) + a else station a (s k)

theorem at_contact (hc : Captures p c q n W z i a) (hl : L (s k) n) (e : Bool) :
    received p c W n z i (checkpoint a k e) =
        P * (num (book i e k).1 + eval (book i e k).2) := by
    have hu : num (book i e k).1 + eval (book i e k).2 =
        crossing q i e k := by
        rw [crossing_input]
        exact CNNA.PaperELimit.ledger i e k
    rw [hu]
    cases e with
    | false => exact station_dose hc hl
    | true =>
        change received p c W n z i (s (s (s (tick k))) + a) = P * earlyInput q i k
        rw [received,CNNA.PaperEActivation.drive,current_bank hc,CNNA.PaperETrain.delay]
        exact (substeps p q hl i).2.2.1

theorem local_exact (hc : Captures p c q n W z i a) (hk : 𝟘 ≤ K)
    (hg : 𝟙 ≤ K*P) (hl : L (s k) n) {e : Bool} {xs : List (H p)}
    (hr : Runs p g κ K (received p c W n z i) (checkpoint a k e) u xs) :
    Rest p g xs (book i e k).1 ∧ mass p g xs = num (book i e k).1 ∧
        FullSlots p g xs (book i e k).1 := by
    obtain ⟨j,hj,hlo,hhi⟩ := invariant p g hk hg (input_data hc).1 hr
    have h := forced (at_contact hc hl e) (contact_interior apparatus.out i e k) hlo hhi
    rw [← h]
    exact ⟨hj,exact_mass p g hj⟩

theorem pair_exact (ha : Captures p c q n W z false a) (hb : Captures p c q n W z true b)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hl : L (s k) n) {v : TreeN} {xs ys : List (H p)}
    (hA : Runs p g κ K (received p c W n z false) (station a (s k)) u xs)
    (hB : Runs p g κ K (received p c W n z true) (station b (s k)) v ys) :
    ∃ j l, Rest p g xs j ∧ Rest p g ys l ∧ j+l = k ∧
        mass p g xs + mass p g ys = num k := by
    obtain ⟨h₁,e₁,_⟩ := local_exact g ha hk hg hl (e := false) hA
    obtain ⟨h₂,e₂,_⟩ := local_exact g hb hk hg hl (e := false) hB
    have hsum : (book false false k).1 + (book true false k).1 = k :=
        total_after_zero apparatus.out k
    refine ⟨_,_,h₁,h₂,hsum,?_⟩
    rw [e₁,e₂,← TreeR.natR_add,hsum]

end CNNA.PaperEService
