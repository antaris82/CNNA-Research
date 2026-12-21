import Phase3_0250.CL160SameRecord

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.PersistentRecordFeedback CNNA.ClosedReturn
namespace CNNA.SameRecord

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair

variable (p : N) (c : Ports) (b : TreeN)
local notation "T" => CNNA.ClosedReturn.round p c b
local notation "U" => UnaryPath.iterate T
local notation "e" => outputEnergy p c b

abbrev ReadHistory := TreeN → F × (TreeN → F)

def history (z : V p) : ReadHistory := fun n =>
    (B p (U n z) (U n z),fun j => tailRead p c j (U n z))

def Stops (z : V p) : Prop := ∃ m, ∀ n, TreeN.PathLE m n → e z n = 𝟘

theorem orbit_eq (z : V p) (n : TreeN) : U n z = orbit p c b z n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        exact congrArg T ih

theorem history_eq : history p c b (quiet p c b) = history p c b (live p c b) := by
    funext n
    apply Prod.ext (equal_energy p c b n)
    funext j
    change tailRead p c j (U n (quiet p c b)) = tailRead p c j (U n (live p c b))
    rw [orbit_eq,orbit_eq,same_tail]

theorem stops_iff (z : V p) (hz : CNNA.ClosedReturn.clean p c z) :
    Stops p c b z ↔ activeEnergy p c z = 𝟘 := by
    constructor
    · rintro ⟨m,hm⟩
      exact (dark_criterion p c b z hz).mp
          ⟨m,hm m (TreeN.le_refl _),hm (s m) (TreeN.le_of_lt (TreeN.lt_succ_self _))⟩
    · intro he
      exact ⟨o,fun n _ => (always_dark p c b z hz).mpr he n⟩

private theorem indistinguishable {α β : Type} (f : α → β) (g : α → Prop) (x y : α)
    (h : f x = f y) (hx : g x) (hy : ¬ g y) (predict : β → Prop)
    (test : ∀ z, (z = x ∨ z = y) → (predict (f z) ↔ g z)) : False := by
    have u := (test x (Or.inl rfl)).mpr hx
    rw [h] at u
    exact hy ((test y (Or.inr rfl)).mp u)

theorem stops_off : Stops p c b (quiet p c b) :=
    (stops_iff p c b (quiet p c b) (off_budget p c b).1).mpr (off_budget p c b).2

theorem never_stops_on : ¬ Stops p c b (live p c b) := by
    intro h
    have e₁ := (stops_iff p c b (live p c b) (on_budget p c b).1).mp h
    have he := (on_budget p c b).2.symm.trans e₁
    have hh := TreeR.zero_lt_one (K := QStar)
    rw [he] at hh
    exact TreeR.lt_irrefl _ hh

theorem no_history_decision (predict : ReadHistory → Prop)
    (test : ∀ z, (z = quiet p c b ∨ z = live p c b) →
        (predict (history p c b z) ↔ Stops p c b z)) : False :=
    indistinguishable (history p c b) (Stops p c b) (quiet p c b) (live p c b)
        (history_eq p c b) (stops_off p c b) (never_stops_on p c b) predict test

end CNNA.SameRecord
