import Phase3_0271.ServiceState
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

open CNNA.PaperEFront

def waitAt (κ K y : F) (xs : List (H p)) := travel (tickAt p g κ K y) xs

theorem wait_cost (κ K y : F) (xs : List (H p)) (d : TreeN) :
    cost p (waitAt p g κ K y xs d) = num d * (𝟙+𝟙) + cost p xs := by
    induction d with
    | nil =>
        change cost p xs = (𝟘:F)*(𝟙+𝟙)+cost p xs
        rw [zero_mul,zero_add]
    | cons h n ih =>
        cases h
        change cost p (tickAt p g κ K y (waitAt p g κ K y xs n)) = num (s n)*_+_
        rw [tick_cost,ih,nextNum,right_distrib,one_mul,← add_assoc,add_comm (𝟙+𝟙) (num n * _)]

variable {xs : List (H p)} {j : TreeN} {v : H p} {κ K y : F}

theorem during (hk : 𝟘 ≤ K) (h : OpenCell p g v j xs) (hv : Live p g v)
    (hy : y ≤ (mass p g xs+𝟙)*P) (d : TreeN) :
    let zs := waitAt p g κ K y xs d
    OpenCell p g (orbit p g κ v d) j zs ∧ y ≤ (mass p g zs+𝟙)*P := by
    induction d with
    | nil => exact ⟨h,hy⟩
    | cons b d ih =>
        cases b
        let zs := waitAt p g κ K y xs d
        have hh : OpenCell p g (orbit p g κ v (s d)) j (tickAt p g κ K y zs) := by
            rw [tickAt,passive p g hk ih.2]
            exact .later (open_shift p g κ ih.1)
        refine ⟨hh,TreeR.le_trans ih.2 ?_⟩
        change (mass p g zs+𝟙)*P ≤ (mass p g (tickAt p g κ K y zs)+𝟙)*P
        rw [open_mass p g hh,open_mass p g ih.1,mul_comm _ P,mul_comm _ P]
        exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos)
            (TreeR.add_le_add_right _ (TreeR.add_le_add_right _
                (renew_mono p g κ (live_orbit p g κ hv d))))

def Release (κ K y : F) (xs : List (H p)) : TreeN → Prop
    | [] => y ≤ (mass p g xs+𝟙)*P
    | _::d => 𝟙 ≤ κ * lamp p g (orbit p g κ (fresh p g P K y xs) d)

def serve (κ K y : F) (xs : List (H p)) (d : TreeN) :=
    waitAt p g κ K y (tickAt p g κ K y xs) d

theorem available (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ)
    (hu : y ≤ (mass p g xs+𝟙)*P + P)
    (cut : y ≤ (mass p g xs+𝟙)*P ∨ (mass p g xs+𝟙)*P < y) :
    ∃ d, Release p g κ K y xs d := by
    rcases cut with h|h
    · exact ⟨o,h⟩
    · obtain ⟨d,hd⟩ := finished p g hκ (live_contact p g _ _ (ready_live p g))
          (starts p g hk hg hu h)
      refine ⟨s (d+o),?_⟩
      change 𝟙 ≤ κ * lamp p g (orbit p g κ (fresh p g P K y xs) (d+o))
      rw [fresh,(hd o).2.1,mul_one]
      exact TreeR.le_of_lt hκ

theorem transaction (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (h : Rest p g xs j) (hu : y ≤ (num j+𝟙)*P + P)
    {d : TreeN} (hr : Release p g κ K y xs d) :
    (y ≤ (num j+𝟙)*P ∧ Rest p g (serve p g κ K y xs d) j) ∨
    (¬ y ≤ (num j+𝟙)*P) ∧ Rest p g (serve p g κ K y xs d) (s j) := by
    have hm := (exact_mass p g h).1
    rw [← hm] at hu ⊢
    cases d with
    | nil =>
        refine Or.inl ⟨hr,?_⟩
        change Rest p g (tickAt p g κ K y xs) j
        rw [tickAt,passive p g hk hr]
        exact .cold (rest_shift p g κ h)
    | cons b d =>
        cases b
        let v := fresh p g P K y xs
        have hv : Live p g v := live_contact p g _ _ (ready_live p g)
        have hw : OpenCell p g v j (tickAt p g κ K y xs) := .front (rest_shift p g κ h)
        have hh : y ≤ (mass p g (tickAt p g κ K y xs)+𝟙)*P := by
            rw [open_mass p g hw,← hm]
            exact paid p g hk hg hu
        have ha := saturated p g (live_orbit p g κ hv d) hr
        refine Or.inr ⟨fun hz => ?_,close_cell p g
            (during p g (κ := κ) hk hw hv hh (s d)).1
            (live_orbit p g κ hv (s d)) ha.1⟩
        have he : orbit p g κ v d = Ready p g := by
            clear ha hr
            induction d with
            | nil => exact passive p g hk hz
            | cons b d ih =>
                change renew p g κ (orbit p g κ v d) = _
                rw [ih,renew_dark]
        change 𝟙 ≤ κ * lamp p g (orbit p g κ v d) at hr
        rw [he,lamp_ready,mul_zero] at hr
        exact TreeR.not_lt_of_le hr TreeR.zero_lt_one

end CNNA.PaperEService
