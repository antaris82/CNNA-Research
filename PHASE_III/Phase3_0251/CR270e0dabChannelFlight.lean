import Phase3_0251.CR270e0dabChannelFlux
import Phase3_0250.CL160ReturnBoundary

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.ClosedReturn
namespace CNNA.MaxwellChannel

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "Y" => ffLateralOut p h
local notation "W" => ffLateralIn p h
local notation "T" => round p c b

local notation "R" => outgoing p c
local notation "I" => incoming p c
local notation "E" => electric p c
local notation "M" => magnetic p c
local notation "U" => UnaryPath.iterate T
local notation "J" => flux p c
local notation "X" => activeEnergy p c
local notation "D" => density p c
local notation "e" => outputEnergy p c b

theorem flight (z : V p) (j n : TreeN) :
    R (U (j+s n) z) j = ClosedReturn.fresh p c (U (s n) z) := by
    induction j with
    | nil => rfl
    | cons hd j ih =>
        cases hd
        change R (T (U (j+s n) z)) (s j) = _
        rw [shift_out,ih]

theorem delayed_flux (z : V p) (hz : ClosedReturn.clean p c z) (j n : TreeN) :
    J (U (j+s n) z) j = e z n := by
    have hi : I (U (j+s n) z) (s j) = 𝟘 := (clean_orbit p c b z hz _).2 _
    unfold flux
    rw [flight,hi,mul_zero,neg_zero,add_zero]
    rfl

theorem delayed_density (z : V p) (hz : ClosedReturn.clean p c z) (j n : TreeN) :
    D (U (j+s n) z) j = e z n :=
    (clean_flux p c _ (clean_orbit p c b z hz _) j).2.symm.trans (delayed_flux p c b z hz j n)

def passing (z : V p) (j : TreeN) : TreeN → F
    | [] => 𝟘
    | _ :: n => passing z j n + J (U (j+s n) z) j

theorem passing_eq (z : V p) (hz : ClosedReturn.clean p c z) (j : TreeN) :
    passing p c b z j = emitted p c b z := by
    funext n
    induction n with
    | nil => rfl
    | cons hd n ih =>
        cases hd
        change passing p c b z j n + J (U (j+s n) z) j = emitted p c b z n + e z n
        rw [ih,delayed_flux p c b z hz]

theorem all_cuts (z : V p) (hz : ClosedReturn.clean p c z) (j : TreeN) :
    ConvergesTo (passing p c b z j) (X z) := by
    rw [passing_eq p c b z hz]
    exact total_emitted p c b z hz

theorem fixed_fades (z : V p) (hz : ClosedReturn.clean p c z) (j : TreeN)
    (t : F) (ht : 𝟘 < t) :
    ∃ m, ∀ n, TreeN.PathLE m n → D (U n z) j < t := by
    obtain ⟨k,hk⟩ := below_threshold p c b z hz t ht
    refine ⟨j+s k,?_⟩
    intro n hn
    let d := TreeN.diff (j+s k) n
    have he : j+s (k+d) = n := by
        rw [← TreeN.succ_add,← TreeN.add_assoc]
        exact TreeN.add_diff hn
    rw [← he,delayed_density p c b z hz]
    exact hk (k+d) (TreeN.le_add k d)

theorem moving_pulse (z : V p) (hz : ClosedReturn.clean p c z) (hp : 𝟘 < X z) :
    ∃ n, (n = o ∨ n = s o) ∧ 𝟘 < e z n ∧ ∀ j, D (U (j+s n) z) j = e z n := by
    rcases (lifetime p c b z hz hp).1 o with h0 | h1
    · exact ⟨o,Or.inl rfl,h0,fun j => delayed_density p c b z hz j _⟩
    · exact ⟨s o,Or.inr rfl,h1,fun j => delayed_density p c b z hz j _⟩

theorem no_uniform_fading (z : V p) (hz : ClosedReturn.clean p c z) (hp : 𝟘 < X z) :
    ¬ ∀ t : F, 𝟘 < t → ∃ m, ∀ n, TreeN.PathLE m n → ∀ j, D (U n z) j < t := by
    intro hu
    obtain ⟨k,_,ht,hk⟩ := moving_pulse p c b z hz hp
    obtain ⟨m,hm⟩ := hu (e z k) ht
    have hh := hm (m+s k) (TreeN.le_add m _) m
    rw [hk] at hh
    exact TreeR.lt_irrefl _ hh

end CNNA.MaxwellChannel
