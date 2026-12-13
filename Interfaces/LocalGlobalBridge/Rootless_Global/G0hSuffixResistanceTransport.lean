import Rootless_Global.G0gOriginRebase
import Foundation.WordAlgebra

namespace LocalStar
namespace Rootless

variable {b : TreeN}

def omegaSuffix (p w : Word (Child b)) : Word (Child b) := ListOps.appL w p

theorem omegaSuffix_nil (w : Word (Child b)) :
    omegaSuffix ([] : Word (Child b)) w = w := by
  unfold omegaSuffix
  exact ListOps.appL_nil w

theorem omegaSuffix_cons (p w : Word (Child b)) (c : Child b) :
    omegaSuffix p (c :: w) = c :: omegaSuffix p w := rfl

theorem omegaSuffix_comp (p q w : Word (Child b)) :
    omegaSuffix q (omegaSuffix p w) = omegaSuffix (ListOps.appL p q) w := by
  unfold omegaSuffix
  exact ListOps.appL_assoc w p q

theorem omegaSuffix_injective (p : Word (Child b)) :
    Function.Injective (omegaSuffix p) := by
  intro x y h
  exact WordAlg.appL_right_cancel h

theorem omegaSuffix_isDesc_iff (p x y : Word (Child b)) :
    Word.IsDesc (omegaSuffix p x) (omegaSuffix p y) ↔ Word.IsDesc x y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    apply WordAlg.appL_right_cancel (w := p)
    calc
      ListOps.appL y p =
          ListOps.appL k (ListOps.appL x p) := hk
      _ = ListOps.appL (ListOps.appL k x) p :=
          (ListOps.appL_assoc k x p).symm
  · intro h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    calc
      ListOps.appL y p = ListOps.appL (ListOps.appL k x) p :=
        congrArg (fun w : Word (Child b) => ListOps.appL w p) hk
      _ = ListOps.appL k (ListOps.appL x p) :=
        ListOps.appL_assoc k x p

theorem omegaSuffix_divergeAt
    {u v a a' m : Word (Child b)}
    (h : FTree.DivergeAt u v a a' m) (p : Word (Child b)) :
    FTree.DivergeAt (omegaSuffix p u) (omegaSuffix p v)
      a a' (omegaSuffix p m) := by
  refine ⟨?_, ?_, h.div⟩
  · change ListOps.appL u p =
        ListOps.appL a (ListOps.appL m p)
    calc
      ListOps.appL u p = ListOps.appL (ListOps.appL a m) p :=
        congrArg (fun w : Word (Child b) => ListOps.appL w p) h.left
      _ = ListOps.appL a (ListOps.appL m p) :=
        ListOps.appL_assoc a m p
  · change ListOps.appL v p =
        ListOps.appL a' (ListOps.appL m p)
    calc
      ListOps.appL v p = ListOps.appL (ListOps.appL a' m) p :=
        congrArg (fun w : Word (Child b) => ListOps.appL w p) h.right
      _ = ListOps.appL a' (ListOps.appL m p) :=
        ListOps.appL_assoc a' m p

theorem omegaSuffix_globalR (p u v : Word (Child b)) :
    FTree.globalR (omegaSuffix p u) (omegaSuffix p v) =
      FTree.globalR u v := by
  obtain ⟨a, a', m, h⟩ := FTree.lca_exists u v
  calc
    FTree.globalR (omegaSuffix p u) (omegaSuffix p v) =
        FTree.depthQ a + FTree.depthQ a' :=
      FTree.globalR_lca (omegaSuffix_divergeAt h p)
    _ = FTree.globalR u v := (FTree.globalR_lca h).symm

theorem omegaSuffix_gramG (p o u v : Word (Child b)) :
    FTree.gramG (omegaSuffix p o) (omegaSuffix p u)
      (omegaSuffix p v) = FTree.gramG o u v := by
  unfold FTree.gramG
  rw [omegaSuffix_globalR p o u, omegaSuffix_globalR p o v,
    omegaSuffix_globalR p u v]

def omegaSuffixTerminals (B : Ground.Terminals b) (p : Word (Child b)) :
    Ground.Terminals b where
  list := ListOps.mapL (omegaSuffix p) B.list
  nodup := Ground.nodup_mapL_of_inj
    (fun x y h => omegaSuffix_injective p h) B.nodup
  nonempty := by
    obtain ⟨w, hw⟩ := B.nonempty
    exact ⟨omegaSuffix p w, ListOps.inL_mapL (omegaSuffix p) hw⟩

theorem omegaSuffixTerminals_mem_iff
    (B : Ground.Terminals b) (p x : Word (Child b)) :
    ListOps.InL x (omegaSuffixTerminals B p).list ↔
      ∃ w, ListOps.InL w B.list ∧ x = omegaSuffix p w := by
  constructor
  · intro h
    exact ListOps.inL_mapL_inv h
  · intro h
    obtain ⟨w, hw, he⟩ := h
    cases he
    exact ListOps.inL_mapL (omegaSuffix p) hw

theorem omegaSuffixTerminals_mem_shift
    (B : Ground.Terminals b) (p w : Word (Child b)) :
    ListOps.InL (omegaSuffix p w) (omegaSuffixTerminals B p).list ↔
      ListOps.InL w B.list := by
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ :=
      (omegaSuffixTerminals_mem_iff B p (omegaSuffix p w)).mp h
    have hwu : w = u := omegaSuffix_injective p he
    exact hwu.symm ▸ hu
  · intro hw
    exact (omegaSuffixTerminals_mem_iff B p (omegaSuffix p w)).mpr
      ⟨w, hw, rfl⟩

def omegaSuffixTermPoint
    (B : Ground.Terminals b) (p : Word (Child b))
    (u : FTree.TermPt B) : FTree.TermPt (omegaSuffixTerminals B p) :=
  ⟨omegaSuffix p u.1,
    (omegaSuffixTerminals_mem_shift B p u.1).mpr u.2⟩

theorem omegaSuffixTermPoint_injective
    (B : Ground.Terminals b) (p : Word (Child b)) :
    Function.Injective (omegaSuffixTermPoint B p) := by
  intro u v h
  have he : omegaSuffix p u.1 = omegaSuffix p v.1 :=
    congrArg Subtype.val h
  have huv : u.1 = v.1 := omegaSuffix_injective p he
  cases u
  cases v
  cases huv
  rfl

theorem omegaSuffixTermPoint_surjective
    (B : Ground.Terminals b) (p : Word (Child b)) :
    Function.Surjective (omegaSuffixTermPoint B p) := by
  intro t
  obtain ⟨x, hx⟩ := t
  obtain ⟨w, hw, he⟩ :=
    (omegaSuffixTerminals_mem_iff B p x).mp hx
  refine ⟨⟨w, hw⟩, ?_⟩
  apply Subtype.ext
  exact he.symm

theorem omegaSuffixTermPoint_bijective
    (B : Ground.Terminals b) (p : Word (Child b)) :
    Function.Injective (omegaSuffixTermPoint B p) ∧
      Function.Surjective (omegaSuffixTermPoint B p) :=
  ⟨omegaSuffixTermPoint_injective B p,
    omegaSuffixTermPoint_surjective B p⟩

theorem omegaSuffix_termR
    (B : Ground.Terminals b) (p : Word (Child b))
    (u v : FTree.TermPt B) :
    FTree.termR (omegaSuffixTerminals B p)
        (omegaSuffixTermPoint B p u) (omegaSuffixTermPoint B p v) =
      FTree.termR B u v := by
  change FTree.globalR (omegaSuffix p u.1) (omegaSuffix p v.1) =
    FTree.globalR u.1 v.1
  exact omegaSuffix_globalR p u.1 v.1

theorem omegaSuffix_termGram
    (B : Ground.Terminals b) (p : Word (Child b))
    (o u v : FTree.TermPt B) :
    FTree.termGram (omegaSuffixTerminals B p)
        (omegaSuffixTermPoint B p o) (omegaSuffixTermPoint B p u)
        (omegaSuffixTermPoint B p v) =
      FTree.termGram B o u v := by
  change FTree.gramG (omegaSuffix p o.1) (omegaSuffix p u.1)
      (omegaSuffix p v.1) = FTree.gramG o.1 u.1 v.1
  exact omegaSuffix_gramG p o.1 u.1 v.1

end Rootless
end LocalStar
