import Phase3_0271.DotPartialLamp
import Phase3_0271.ActiveTape
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation
namespace CNNA.DotActiveDetector
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound

def Packed (p : N) (g : FFLateralSite) : List (H p) → Prop
  | [] => True
  | v::xs => (∃ (r b : F) (n : TreeN),
      v = A p (S p r (Ready p g)) (S p b (Rec p g (s n)))) ∧ Packed p g xs

theorem packed_shift (p : N) (g : FFLateralSite) (xs : List (H p))
    (h : Packed p g xs) : Packed p g (shift p g xs) ∧ mass p g (shift p g xs) = mass p g xs := by
  induction xs with
  | nil => exact ⟨trivial,rfl⟩
  | cons v xs ih =>
    obtain ⟨⟨r,b,n,hv⟩,ht⟩ := h
    obtain ⟨hp,hm⟩ := ih ht
    change Packed p g (Roll p g v :: shift p g xs) ∧
      lamp p g (Roll p g v) + mass p g (shift p g xs) = lamp p g v + mass p g xs
    rw [hm,hv,lamp_rotate]
    constructor
    · change (∃ r' b' n', Roll p g (A p (S p r (Ready p g)) (S p b (Rec p g (s n)))) =
          A p (S p r' (Ready p g)) (S p b' (Rec p g (s n')))) ∧ Packed p g (shift p g xs)
      refine ⟨⟨r,b,s n,?_⟩,hp⟩
      rw [round_add,round_scale,round_scale,ff_drp_phase_release_round_ready,ff_drp_phase_release_round_old]
    · rfl

theorem walk_packed (p : N) (g : FFLateralSite) (P K : F) (Y : TreeN → F) (t : TreeN) :
    Packed p g (walk p g P K Y t) := by
  induction t with
  | nil => trivial
  | cons d t ih =>
    cases d
    change Packed p g (fresh p g P K (Y (s t)) (walk p g P K Y t) ::
      shift p g (walk p g P K Y t))
    constructor
    · refine ⟨reserve (K*(Y (s t) + -((mass p g (walk p g P K Y t)+𝟙)*P))),amplitude (K*(Y (s t) + -((mass p g (walk p g P K Y t)+𝟙)*P))),o,?_⟩
      exact contact_form p g K _
    · exact (packed_shift p g _ ih).1

theorem mass_recurrence (p : N) (g : FFLateralSite) (P K : F) (Y : TreeN → F) (t : TreeN) :
    mass p g (walk p g P K Y (s t)) =
      mass p g (walk p g P K Y t) +
        fraction (K*(Y (s t) + -((mass p g (walk p g P K Y t)+𝟙)*P))) := by
  change lamp p g (fresh p g P K (Y (s t)) (walk p g P K Y t)) +
    mass p g (shift p g (walk p g P K Y t)) = _
  rw [(packed_shift p g _ (walk_packed p g P K Y t)).2,fresh,lamp_fresh,add_comm]
  rfl

end CNNA.DotActiveDetector
