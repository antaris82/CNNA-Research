import PadHold
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService
namespace CNNA.PaperEPadding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "num" => (TreeR.natR : TreeN → F)
local notation "L" => TreeN.PathLE
variable (p : N) (g : FFLateralSite)
def clock (d : TreeN → TreeN) : TreeN → TreeN
    | [] => o
    | _::t => s (clock d t) + d t

def pointer (d : TreeN → TreeN) : TreeN → TreeN × TreeN
    | [] => (o,o)
    | _::u =>
      match pointer d u with
      | (t,[]) => (s t,d t)
      | (t,_::r) => (t,r)

def expand (d : TreeN → TreeN) (Y : TreeN → F) (u : TreeN) := Y (pointer d u).1

def Flat (Y Z : TreeN → F) (d : TreeN → TreeN) (n : TreeN) :=
    ∀ t, L (s t) n → ∀ r, L r (d t) → Z (s (clock d t)+r) = Y (s t)

variable {κ K : F} {Y Z : TreeN → F} {d : TreeN → TreeN} {t u n : TreeN}

theorem point_next (d : TreeN → TreeN) (u : TreeN) :
    pointer d (s u) = match pointer d u with
      | (j,[]) => (s j,d j)
      | (j,_::r) => (j,r) := rfl

theorem point_add (r b : TreeN) (h : pointer d u = (t,r+b)) :
    pointer d (u+r) = (t,b) := by
    induction r generalizing u with
    | nil =>
        change pointer d u = (t,o+b) at h
        rw [TreeN.zero_add] at h
        change pointer d (u+o) = _
        rw [TreeN.add_zero]; exact h
    | cons h' r ih =>
        cases h'
        change pointer d u = (t,s r+b) at h
        rw [TreeN.succ_add] at h
        change pointer d (u+s r) = _
        rw [TreeN.add_succ,← TreeN.succ_add]
        apply ih
        rw [point_next,h]
        rfl

theorem point_end (d : TreeN → TreeN) (t : TreeN) :
    pointer d (clock d t) = (t,o) := by
    induction t with
    | nil => rfl
    | cons b t ih =>
        cases b
        change pointer d (s (clock d t)+d t) = (s t,o)
        apply point_add
        rw [point_next,ih,TreeN.add_zero]
        rfl

theorem expanded (d : TreeN → TreeN) (Y : TreeN → F) (n : TreeN) :
    Flat Y (expand d Y) d n := by
    intro t _ r hr
    obtain ⟨b,hb⟩ := TreeN.exists_of_le hr
    have e : pointer d (s (clock d t)) = (s t,r+b) := by
        rw [point_next,point_end,← hb]; rfl
    rw [expand,point_add r b e]

theorem tape_equal (κ K : F) (h : Flat Y Z d n) :
    tape p g κ P K Z (clock d n) = sample p g κ K Y d n := by
    induction n with
    | nil => rfl
    | cons b t ih =>
        cases b
        have h₀ : Flat Y Z d t := fun k hk => h k (TreeN.le_trans hk (TreeN.le_succ t))
        have hh (r : TreeN) (hr : L r (d t)) :
            tape p g κ P K Z (s (clock d t)+r) =
                serve p g κ K (Y (s t)) (sample p g κ K Y d t) r := by
            induction r with
            | nil =>
                have hz := h t (TreeN.le_refl _) o (TreeN.zero_le _)
                rw [TreeN.add_zero] at hz
                change tape p g κ P K Z (s (clock d t)+o) = _
                rw [TreeN.add_zero]
                change tickAt p g κ K (Z (s (clock d t))) (tape p g κ P K Z (clock d t)) = _
                rw [hz,ih h₀]
                rfl
            | cons q r ir =>
                cases q
                have hz := h t (TreeN.le_refl _) (s r) hr
                rw [TreeN.add_succ] at hz
                change tape p g κ P K Z (s (clock d t)+s r) = _
                rw [TreeN.add_succ]
                change tickAt p g κ K (Z (s (s (clock d t)+r)))
                    (tape p g κ P K Z (s (clock d t)+r)) = _
                rw [hz,ir (TreeN.le_trans (TreeN.le_succ _) hr)]
                rfl
        exact hh _ (TreeN.le_refl _)

theorem padded (κ K : F) (Y : TreeN → F) (d : TreeN → TreeN) (n : TreeN) :
    tape p g κ P K (expand d Y) (clock d n) = sample p g κ K Y d n :=
    tape_equal p g κ K (expanded d Y n)

end CNNA.PaperEPadding
