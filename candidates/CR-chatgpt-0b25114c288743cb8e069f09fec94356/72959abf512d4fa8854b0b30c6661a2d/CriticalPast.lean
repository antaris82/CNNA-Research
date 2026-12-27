import TimeControl
import Rootless_Global.G568HaarResponseCovariance

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless

namespace CNNA.CriticalPast

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "I" => OmegaHaarAnchorIndex
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "R" => omegaHaarCompletion_rebase
local notation "T" => omegaHaarCompletion_responseStep

variable (p : N) (a d : TreeN → I)

def past (x : H p) : TreeN → H p
    | [] => x
    | _ :: n => T p (d n) (a n) (past x n)

theorem coherent (x : H p) (n : TreeN) :
    T p (a n) (d n) (past p a d x (s n)) = past p a d x n :=
    omegaHaarCompletion_responseStep_inverse p (d n) (a n) _

theorem unique (x : H p) (f : TreeN → H p) (h : f o = x)
    (g : ∀ n, T p (a n) (d n) (f (s n)) = f n) : ∀ n, f n = past p a d x n := by
    intro n
    induction n with
    | nil => exact h
    | cons l n ih =>
        cases l
        change f (s n) = T p (d n) (a n) (past p a d x n)
        rw [← ih,← g n,omegaHaarCompletion_responseStep_inverse]

theorem observers (x y : H p) (n : TreeN) :
    B p (past p a d x n) (past p a d y n) = B p x y := by
    induction n with
    | nil => rfl
    | cons l n ih =>
        cases l
        change B p (T p (d n) (a n) _) (T p (d n) (a n) _) = _
        rw [omegaHaarCompletion_responseStep_pair,ih]

theorem bounded (x : H p) (n : TreeN) :
    E p (past p a d x n) = E p x := by
    rw [← omegaHaarCompletion_pair_self,observers,omegaHaarCompletion_pair_self]

theorem base (t : N) (x : H p) (n : TreeN) :
    R p t (past p a d x n) = past t a d (R p t x) n := by
    induction n with
    | nil => rfl
    | cons l n ih =>
        cases l
        change R p t (T p (d n) (a n) _) = T t (d n) (a n) _
        rw [omegaHaarCompletion_responseStep_rebase,ih]

theorem vanishing (x : H p) (e : F) (he : 𝟘 < e) :
    ∃ m : TreeN, ∀ j : I, TreeN.PathLT m (ffSideDepth j.root) → E p (P p j x) < e := by
    obtain ⟨k,hk⟩ := CNNA.UniformFoil.small_product 𝟙 e (TreeR.le_of_lt TreeR.zero_lt_one) he
    rw [one_mul] at hk
    obtain ⟨m,hm⟩ := ff_tail_uniform_sector p x k
    exact ⟨m,fun j hj => TreeR.lt_of_le_of_lt (hm j hj) hk⟩

theorem no_floor (x : H p) (n : TreeN) (e : F) (he : 𝟘 < e) :
    ¬ ∀ m : TreeN, ∃ j : I, TreeN.PathLT m (ffSideDepth j.root) ∧
        e ≤ E p (P p j (past p a d x n)) := by
    intro h
    obtain ⟨m,hm⟩ := vanishing p (past p a d x n) e he
    obtain ⟨j,hj,hk⟩ := h m
    exact TreeR.lt_irrefl e (TreeR.lt_of_le_of_lt hk (hm j hj))

end CNNA.CriticalPast
