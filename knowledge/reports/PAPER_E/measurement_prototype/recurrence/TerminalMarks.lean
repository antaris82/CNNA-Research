import SampledBands
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperETracking
open CNNA.PaperEBarrier CNNA.DotWindowCounting
namespace CNNA.PaperEEmpty
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "Lt" => TreeN.PathLT
local notation "out" => CNNA.PaperEActivation.output

variable {p : N} {g : FFLateralSite} {K : F} {y : TreeN → F}

def MarkedThrough (p : N) (g : FFLateralSite) (K : F) (y : TreeN → F) (t : TreeN) :=
  ∃ (m : TreeN) (b : F), Marking p g K y t m b

theorem finite_path {t : TreeN} (h : MarkedThrough p g K y t) :
    ∃ (C : TreeN → TreeN) (b : TreeN → F), ∀ j, L j t → Marking p g K y j (C j) (b j) := by
  induction t with
  | nil =>
    refine ⟨fun _ => o,fun _ => 𝟘,fun j hj => ?_⟩
    rw [TreeN.le_antisymm hj (TreeN.zero_le _)]
    exact .start
  | cons d t ih =>
    cases d
    obtain ⟨m,e,hl⟩ := h
    have hh : MarkedThrough p g K y t := by
      cases hl with
      | complete a _ => exact ⟨_,_,a⟩
      | short a _ => exact ⟨_,_,a⟩
    obtain ⟨C,b,hc⟩ := ih hh
    refine ⟨fun j => if j = s t then m else C j,
      fun j => if j = s t then e else b j,fun j hj => ?_⟩
    dsimp only
    by_cases he : j = s t
    · rw [ite_eq_left he,ite_eq_left he,he]
      exact hl
    · rw [ite_eq_right he,ite_eq_right he]
      rcases TreeN.eq_or_lt_of_le hj with hj|hj
      · exact False.elim (he hj)
      · exact hc _ (TreeN.le_of_lt_succ hj)

theorem no_completion {t t' m : TreeN} {b b' : F}
    (h : Marking p g K y t m b) (h' : Marking p g K y t' m b')
    {j : TreeN} (hl : L t j) (hu : Lt j t') :
    lamp p g (out p g P K y j) < 𝟙 := by
  obtain ⟨C,d,hc⟩ := finite_path (show MarkedThrough p g K y t' from ⟨_,_,h'⟩)
  have he := hc (s j) (TreeN.succ_le_of_lt hu)
  generalize C (s j) = w at he
  generalize d (s j) = f at he
  have hh := (marking_mono he h' (TreeN.succ_le_of_lt hu)).1
  cases he with
  | @complete _ a _ hp _ =>
    have hv := (marking_mono h hp hl).1
    have hm : Lt m (a+u) := by
      rw [TreeN.add_one]
      exact TreeN.lt_succ_of_le hv
    exact False.elim (TreeN.not_lt_of_le hh hm)
  | short _ hx => exact hx

theorem short_path (C D : TreeN → TreeN) (m : TreeN)
    (hc : ∀ j, Lt j m → L (C j) (C (s j)))
    (hd : ∀ j, Lt j m → L (D j) (D (s j)))
    (h : ¬ L (C o + D o + m) (C m + D m)) :
    ∃ j, Lt j m ∧ C (s j) = C j ∧ D (s j) = D j := by
  rcases path_window (fun j => C j + D j) m with ⟨j,hj,e⟩|hl|⟨j,hj,he⟩
  · have u₁ := hc j hj
    have u₂ := hd j hj
    refine ⟨j,hj,TreeN.le_antisymm ?_ u₁,TreeN.le_antisymm ?_ u₂⟩
    · apply TreeN.le_of_not_lt
      intro hk
      have hh := TreeN.lt_of_lt_of_le (TreeN.add_lt_add_right (D j) hk)
        (TreeN.add_le_add_left (C (s j)) u₂)
      rw [e] at hh
      exact TreeN.lt_irrefl _ hh
    · apply TreeN.le_of_not_lt
      intro hk
      have hh := TreeN.lt_of_le_of_lt (TreeN.add_le_add_right (D j) u₁)
        (TreeN.add_lt_add_left (C (s j)) hk)
      rw [e] at hh
      exact TreeN.lt_irrefl _ hh
  · exact False.elim (h hl)
  · exact False.elim (TreeN.not_lt_of_le
      (TreeN.le_trans (TreeN.add_le_add_right (D j) (hc j hj))
        (TreeN.add_le_add_left (C (s j)) (hd j hj))) he)

end CNNA.PaperEEmpty
