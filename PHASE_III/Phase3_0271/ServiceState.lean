import Phase3_0271.ServiceGuard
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

inductive Rest : List (H p) → TreeN → Prop where
  | empty : Rest [] o
  | cold {xs j} : Rest xs j → Rest (Ready p g :: xs) j
  | hot {xs j v} : Rest xs j → Live p g v → Stored p g v → Rest (v :: xs) (s j)

theorem nextNum (j : TreeN) : num (s j) = num j + 𝟙 := by
    rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one]

variable {xs : List (H p)} {j : TreeN} {v : H p}

theorem exact_mass (h : Rest p g xs j) :
    mass p g xs = num j ∧ FullSlots p g xs j := by
    induction h with
    | empty => exact ⟨rfl,.none⟩
    | cold _ ih =>
        rw [mass,lamp_ready,zero_add]
        exact ⟨ih.1,.skip ih.2⟩
    | hot _ hv hs ih =>
        have e := stored_lamp p g hs hv.2
        rw [mass,e,ih.1,add_comm,nextNum]
        exact ⟨rfl,.keep hs e ih.2⟩

theorem rest_shift (κ : F) (h : Rest p g xs j) : Rest p g (recoat p g κ xs) j := by
    induction h with
    | empty => exact .empty
    | cold _ ih =>
        simp only [recoat,List.map_cons,renew_dark]
        exact .cold ih
    | hot _ hv hs ih =>
        exact .hot ih (live_contact p g _ _ hv) (contact_span p g _ _ hs (fun h => False.elim h))

inductive OpenCell (v : H p) (j : TreeN) : List (H p) → Prop where
  | front {xs : List (H p)} : Rest p g xs j → OpenCell v j (v::xs)
  | later {xs : List (H p)} : OpenCell v j xs → OpenCell v j (Ready p g :: xs)

theorem open_mass (h : OpenCell p g v j xs) :
    mass p g xs = lamp p g v + num j := by
    induction h with
    | front h => rw [mass,(exact_mass p g h).1]
    | later _ ih => rw [mass,lamp_ready,zero_add,ih]

theorem close_cell (h : OpenCell p g v j xs) (hv : Live p g v) (hs : Stored p g v) :
    Rest p g xs (s j) := by
    induction h with
    | front h => exact .hot h hv hs
    | later _ ih => exact .cold ih

theorem open_shift (κ : F) (h : OpenCell p g v j xs) :
    OpenCell p g (renew p g κ v) j (recoat p g κ xs) := by
    induction h with
    | front h => exact .front (rest_shift p g κ h)
    | later _ ih =>
        simp only [recoat,List.map_cons,renew_dark]
        exact .later ih

end CNNA.PaperEService
