import ServicePair
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService
namespace CNNA.DotServiceBudget
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "num" => (TreeR.natR : TreeN → F)
variable (p : N) (g : FFLateralSite)

private theorem num_nonneg (n : TreeN) : (𝟘:F) ≤ num n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        rw [show UnitChild.only :: n = s n from rfl,nextNum]
        exact TreeR.le_trans ih (by
            have h := TreeR.add_le_add_right (num n) (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
            rwa [zero_add,add_comm 𝟙] at h)

private theorem add_one_reassociate (x y : F) : (x+𝟙)+y = (x+y)+𝟙 := by
    rw [add_assoc,add_comm 𝟙 y,← add_assoc]

variable {κ K : F} {Y : TreeN → F} {t u : TreeN} {xs : List (H p)}

theorem service_tick_lower (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hw : Window Y)
    (hr : Runs p g κ K Y t u xs) : num t + mass p g xs ≤ num u := by
    induction hr with
    | start =>
        change (𝟘:F)+𝟘 ≤ 𝟘
        rw [zero_add]
        exact TreeR.le_refl _
    | @next t u d xs hr release ih =>
        obtain ⟨j,hj,_,hhi⟩ := invariant p g hk hg hw hr
        have hu := TreeR.le_trans (hw.2 t).2 (TreeR.add_le_add_right P hhi)
        have old := (exact_mass p g hj).1
        cases d with
        | nil =>
            have hz : Rest p g (serve p g κ K (Y (s t)) xs o) j := by
                change Rest p g (tickAt p g κ K (Y (s t)) xs) j
                rw [tickAt,passive p g hk release]
                exact .cold (rest_shift p g κ hj)
            rw [old] at ih
            change num (s t) + mass p g (serve p g κ K (Y (s t)) xs o) ≤ num (s u + o)
            rw [(exact_mass p g hz).1,TreeN.add_zero,nextNum,nextNum,add_one_reassociate]
            exact TreeR.add_le_add_right 𝟙 ih
        | cons b d =>
            cases b
            rw [show UnitChild.only :: d = s d from rfl] at release ⊢
            obtain (⟨_,hz⟩|⟨_,hz⟩) := transaction p g hk hg hj hu release
            · rw [old] at ih
              rw [(exact_mass p g hz).1,TreeR.natR_add,nextNum,nextNum,add_one_reassociate]
              apply TreeR.le_trans (TreeR.add_le_add_right 𝟙 ih)
              have hn : (𝟘:F) ≤ num (s d) := num_nonneg (s d)
              have he := TreeR.add_le_add_left (num u+𝟙) hn
              rwa [add_zero] at he
            · rw [old] at ih
              rw [(exact_mass p g hz).1,TreeR.natR_add,nextNum t,nextNum u,nextNum j,nextNum d]
              have hh := TreeR.add_le_add_right 𝟙 (TreeR.add_le_add_right 𝟙 ih)
              have ha : (num t+𝟙)+(num j+𝟙) = ((num t+num j)+𝟙)+𝟙 := by
                  rw [← add_assoc,add_one_reassociate]
              rw [ha]
              apply TreeR.le_trans hh
              rw [← add_assoc]
              exact TreeR.add_le_add_right 𝟙 (by
                  have hn := TreeR.add_le_add_left (num u+𝟙) (num_nonneg d)
                  rwa [add_zero] at hn)

theorem pending_lower (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hw : Window Y)
    (hr : Runs p g κ K Y t u xs) : mass p g xs ≤ num u + -num t := by
    have h := TreeR.add_le_add_right (-num t) (service_tick_lower p g hk hg hw hr)
    rwa [add_right_comm (num t),add_neg_cancel,zero_add] at h

open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
variable {p} {c : Site} {W : H p → H p} {z : TreeZ} {n a b k v : TreeN} {ys : List (H p)}

theorem pair_pending_lower (ha : Captures p c q n W z false a) (hb : Captures p c q n W z true b)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hl : L (s k) n)
    (hA : Runs p g κ K (received p c W n z false) (station a (s k)) u xs)
    (hB : Runs p g κ K (received p c W n z true) (station b (s k)) v ys) :
    num k ≤ (num u + -num (station a (s k))) + (num v + -num (station b (s k))) := by
    obtain ⟨j,l,_,_,_,hm⟩ := pair_exact g ha hb hk hg hl hA hB
    rw [← hm]
    exact TreeR.add_le_add (pending_lower p g hk hg (input_data ha).1 hA)
        (pending_lower p g hk hg (input_data hb).1 hB)

theorem pair_capacity_obstruction (ha : Captures p c q n W z false a) (hb : Captures p c q n W z true b)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hl : L (s k) n)
    (hA : Runs p g κ K (received p c W n z false) (station a (s k)) u xs)
    (hB : Runs p g κ K (received p c W n z true) (station b (s k)) v ys)
    {B : F} (hBnd : B+B < num k) :
    ¬ ((num u + -num (station a (s k)) ≤ B) ∧ (num v + -num (station b (s k)) ≤ B)) := by
    intro h
    exact TreeR.not_lt_of_le (TreeR.le_trans (pair_pending_lower g ha hb hk hg hl hA hB)
        (TreeR.add_le_add h.1 h.2)) hBnd

end CNNA.DotServiceBudget
