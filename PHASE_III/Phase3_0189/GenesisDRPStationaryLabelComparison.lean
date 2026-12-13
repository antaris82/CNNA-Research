import Phase3_0185.GenesisDRPIntrinsicLists

namespace LocalStar.Rootless

local notation "n7" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))
local notation "n9" => (TreeN.succ (TreeN.succ n7))
local notation "n16" => (n9+n7)
local notation "n23" => (n16+n7)
local notation "n25" => (n16+n9)

def ffDRPBunched25 : List Bool := ffDRPRepeat false n9 ++ ffDRPRepeat true n16

def ffDRPSpaced25 : List Bool := (ffDRPRepeat [false,true] n9).flatten ++ ffDRPRepeat true n7

private def ffDRPCyclicTail : List Bool → List Bool
    | [] => []
    | a :: xs => xs ++ [a]

def ffDRPCyclicSame (x : List Bool) : TreeN :=
    LocalStar.countL ((x.zip (ffDRPCyclicTail x)).filter (fun (a,b) => a == b))

theorem ff_drp_phase_cycles_equal_counts :
    LocalStar.countL ffDRPBunched25 = n25 ∧ LocalStar.countL ffDRPSpaced25 = n25 ∧
    LocalStar.countL (ffDRPBunched25.filter (fun b => !b)) = n9 ∧
    LocalStar.countL (ffDRPSpaced25.filter (fun b => !b)) = n9 ∧
    LocalStar.countL (ffDRPBunched25.filter id) = n16 ∧
    LocalStar.countL (ffDRPSpaced25.filter id) = n16 := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ff_drp_phase_cycles_distinct_successions :
    ffDRPCyclicSame ffDRPBunched25 = n23 ∧ ffDRPCyclicSame ffDRPSpaced25 = n7 := by
    exact ⟨rfl,rfl⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_phase_cycles_equal_counts
#print axioms LocalStar.Rootless.ff_drp_phase_cycles_distinct_successions
