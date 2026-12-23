import LongTrigger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.LoadedContact
open CNNA.WeakTrain

namespace CNNA.InfiniteBlocks

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local infix:50 " ≤ₚ " => TreeN.PathLE

def offset : TreeN → TreeN
    | [] => o
    | _ :: k => offset k + twoPow k

def blocks (p : N) (c : Site) : TreeN → V p
    | [] => Z p
    | _ :: k => A p (blocks p c k) (packet p c (offset k) k)

theorem offset_succ (k : TreeN) : offset (s k) = offset k + twoPow k := rfl

theorem mono {i j : TreeN} (h : i ≤ₚ j) : offset i ≤ₚ offset j := by
    obtain ⟨m,rfl⟩ := TreeN.exists_of_le h
    clear h
    induction m with
    | nil =>
        change offset i ≤ₚ offset (i+o)
        rw [TreeN.add_zero]
        exact TreeN.le_refl _
    | cons h m ih =>
        cases h
        change offset i ≤ₚ offset (i+s m)
        rw [TreeN.add_succ,offset_succ]
        exact TreeN.le_trans ih (TreeN.le_add _ _)

end CNNA.InfiniteBlocks
