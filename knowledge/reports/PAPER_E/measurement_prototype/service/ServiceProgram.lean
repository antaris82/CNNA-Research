import ServiceClock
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

def localPoll (k l y m : Quad) := probe (permission k l y m)
def newMass (k l y m : Quad) (d : TreeN) :=
    qadd (heat k (fraction (product l (excess y m))) d) m

theorem next_poll (hc : Captures p c q n W z i a) {k l m : Quad}
    (hk : 𝟘 ≤ eval l) (hg : 𝟙 ≤ eval l*P) (hκ : 𝟙 < eval k) {xs : List (H p)}
    (hr : Runs p g (eval k) (eval l) (received p c W n z i) t u xs)
    (hm : eval m = mass p g xs) :
    let y := wave i n a (s t)
    let f := localPoll k l y m
    (∃ budget d, f budget = some d) ∧
    ∀ budget d, f budget = some d →
        let zs := serve p g (eval k) (eval l) (eval y) xs d
        Runs p g (eval k) (eval l) (received p c W n z i) (s t) (s u+d) zs ∧
        eval (newMass k l y m d) = mass p g zs := by
    let y := wave i n a (s t)
    have he : eval y = received p c W n z i (s t) := received_eval hc _
    have hw := (input_data hc).1
    have hu := permission_iff p g k l y m hm
    constructor
    · obtain ⟨d,hd,_⟩ := progress p g hk hg hκ hw (input_data hc).2 hr
      rw [← he] at hd
      exact ⟨d,(probe_sound (permission k l y m) d).2 ((hu d).mpr hd)⟩
    · intro b d hh
      have ok := (hu d).mp ((probe_sound (permission k l y m) b).1 d hh)
      constructor
      · rw [he] at ok
        rw [received_eval hc]
        exact .next hr ok
      · obtain ⟨j,hj,_,hj'⟩ := invariant p g hk hg hw hr
        have h₀ : eval y ≤ (mass p g xs+𝟙)*P+P := by
            rw [he,(exact_mass p g hj).1]
            exact TreeR.le_trans (hw.2 t).2 (TreeR.add_le_add_right P hj')
        let v := CNNA.PaperEActivation.fresh p g P (eval l) (eval y) xs
        have hv : Live p g v := live_contact p g _ _ (ready_live p g)
        have hv' : eval (fraction (product l (excess y m))) = lamp p g v := by
            rw [fraction_eval,product_eval,excess,eval_add,eval_neg,product_eval,price_eval,
                eval_add,eval_const,ofQ_one,hm]
            exact (fresh_lamp p g _ _).symm
        have ho : OpenCell p g v j (tickAt p g (eval k) (eval l) (eval y) xs) :=
            .front (rest_shift p g _ hj)
        have h₁ : eval y ≤ (mass p g (tickAt p g (eval k) (eval l) (eval y) xs)+𝟙)*P := by
            rw [open_mass p g ho,← (exact_mass p g hj).1]
            exact paid p g hk hg h₀
        have h₂ := (during p g (κ := eval k) hk ho hv h₁ d).1
        change eval (newMass k l y m d) = mass p g (serve p g (eval k) (eval l) (eval y) xs d)
        rw [newMass,eval_add,heat_exact p g k _ hv hv',hm,(exact_mass p g hj).1,serve,
            open_mass p g h₂]

end CNNA.PaperEService
