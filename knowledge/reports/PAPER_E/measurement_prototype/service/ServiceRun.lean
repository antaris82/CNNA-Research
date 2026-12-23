import ServiceHold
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

inductive Runs (κ K : F) (Y : TreeN → F) : TreeN → TreeN → List (H p) → Prop where
  | start : Runs κ K Y o o []
  | next {t u d : TreeN} {xs : List (H p)} : Runs κ K Y t u xs →
      Release p g κ K (Y (s t)) xs d →
      Runs κ K Y (s t) (s u+d) (serve p g κ K (Y (s t)) xs d)

def Window (Y : TreeN → F) :=
    Y o = 𝟘 ∧ ∀ t, Y t ≤ Y (s t) ∧ Y (s t) ≤ Y t + P

def Cut (Y : TreeN → F) :=
    ∀ t j, Y t ≤ (num j+𝟙)*P ∨ (num j+𝟙)*P < Y t

variable {xs : List (H p)} {κ K : F} {Y : TreeN → F} {u t : TreeN}

theorem bill (h : Runs p g κ K Y t u xs) : cost p xs = num u * (𝟙+𝟙) := by
    induction h with
    | start => exact (zero_mul _).symm
    | @next t u d xs _ _ ih =>
        rw [serve,wait_cost,tick_cost,ih,TreeR.natR_add,nextNum,right_distrib,
            right_distrib,one_mul,add_comm (num d * _) ,add_comm (𝟙+𝟙)]

theorem invariant (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hw : Window Y)
    (h : Runs p g κ K Y t u xs) :
    ∃ j, Rest p g xs j ∧ num j*P ≤ Y t ∧ Y t ≤ (num j+𝟙)*P := by
    induction h with
    | start =>
        refine ⟨o,.empty,?_⟩
        rw [hw.1,show num o = 𝟘 from rfl,zero_mul,zero_add,one_mul]
        exact ⟨TreeR.le_refl _,TreeR.le_of_lt price_pos⟩
    | @next t u d xs h hr ih =>
        obtain ⟨j,hj,hlo,hhi⟩ := ih
        have hu := TreeR.le_trans (hw.2 t).2 (TreeR.add_le_add_right P hhi)
        rcases transaction p g hk hg hj hu hr with ⟨he,hz⟩|⟨he,hz⟩
        · exact ⟨j,hz,TreeR.le_trans hlo (hw.2 t).1,he⟩
        · refine ⟨s j,hz,?_⟩
          rw [nextNum,right_distrib (num j+𝟙),one_mul]
          exact ⟨TreeR.le_of_not_lt (fun hf => he (TreeR.le_of_lt hf)),hu⟩

theorem progress (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ) (hw : Window Y)
    (hc : Cut Y) (h : Runs p g κ K Y t u xs) :
    ∃ d, Release p g κ K (Y (s t)) xs d ∧
        Runs p g κ K Y (s t) (s u+d) (serve p g κ K (Y (s t)) xs d) := by
    obtain ⟨j,hj,_,hhi⟩ := invariant p g hk hg hw h
    have hu := TreeR.le_trans (hw.2 t).2 (TreeR.add_le_add_right P hhi)
    have hh := hc (s t) j
    rw [← (exact_mass p g hj).1] at hu hh
    obtain ⟨d,hd⟩ := available p g hk hg hκ hu hh
    exact ⟨d,hd,.next h hd⟩

theorem total (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ) (hw : Window Y)
    (hc : Cut Y) (t : TreeN) : ∃ u xs, Runs p g κ K Y t u xs := by
    induction t with
    | nil => exact ⟨o,[],.start⟩
    | cons b t ih =>
        cases b
        obtain ⟨u,xs,h⟩ := ih
        obtain ⟨d,_,hd⟩ := progress p g hk hg hκ hw hc h
        exact ⟨_,_,hd⟩

end CNNA.PaperEService
