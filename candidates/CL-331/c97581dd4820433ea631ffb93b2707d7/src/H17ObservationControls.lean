import H17OriginalTable
import GateLedger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperELag
open CNNA.PaperETemporal.GateLedger

namespace CNNA.H17Statistics

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half

set_option maxHeartbeats 150000

def accepted (h : TreeN → Bool) (i : Outcome) (n : TreeN) : F :=
    if h n then original i n else first i

theorem accepted_partition (h : TreeN → Bool) (n : TreeN) :
    accepted h .none n+accepted h .aOnly n+(accepted h .bOnly n+accepted h .both n)=𝟙 := by
    unfold accepted
    cases hh : h n
    · change 𝟙+𝟘+(𝟘+𝟘)=𝟙
      rw [add_zero,add_zero,add_zero]
    · exact original_partition n

theorem missing_heralds (h : TreeN → Bool) (n : TreeN) (hn : h n=false) :
    accepted h .none n=𝟙 ∧ accepted h .aOnly n=𝟘 ∧ accepted h .bOnly n=𝟘 ∧ accepted h .both n=𝟘 := by
    unfold accepted
    rw [hn]
    exact ⟨rfl,rfl,rfl,rfl⟩

def quietGate (a b : Bool) : Gate :=
    ⟨o,o,false,false,false,false,a,b⟩

def corrBackground : List Gate := [quietGate true true,quietGate false false]
def antiBackground : List Gate := [quietGate true false,quietGate false true]

theorem correlated_observation :
    tally (fun g => g.extraA) corrBackground = u ∧
    tally (fun g => g.extraB) corrBackground = u ∧
    tally (fun g => g.extraA) antiBackground = u ∧
    tally (fun g => g.extraB) antiBackground = u ∧
    tally signals corrBackground = o ∧ tally signals antiBackground = o ∧
    tally observed corrBackground = u ∧ tally observed antiBackground = o :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end CNNA.H17Statistics
