import Rootless_Global.G92ComputedHullSplitSearch
import Rootless_Global.G93TreeNStrongInduction
import Rootless_Global.G94FiniteConstructiveWitnesses

open ListOps

namespace LocalStar
namespace Rootless

/-- Course-of-values data for strong recursion on unary paths, by
structural recursion (compiled, no `List.rec` in generated code). -/
private def omegaTreeN_strong_rec_aux (P : TreeN → Type)
    (step : ∀ n, (∀ m, TreeN.PathLT m n → P m) → P n) :
    ∀ n, P n × (∀ m, TreeN.PathLT m n → P m)
  | [] =>
      let hless : ∀ m, TreeN.PathLT m TreeN.zero → P m :=
        fun m hm => False.elim (TreeN.not_lt_zero m hm)
      (step TreeN.zero hless, hless)
  | c :: n =>
      let ih := omegaTreeN_strong_rec_aux P step n
      let hless : ∀ m, TreeN.PathLT m (c :: n) → P m := fun m hm =>
        match TreeN.compare m n with
        | TreeN.Trichotomy.lt hlt => ih.2 m hlt
        | TreeN.Trichotomy.eq heq => cast (congrArg P heq.symm) ih.1
        | TreeN.Trichotomy.gt hgt =>
            False.elim ((TreeN.not_lt_of_le (by
              rw [UnaryPath.cons_eq_extend c n] at hm
              exact TreeN.le_of_lt_succ hm)) hgt)
      (step (c :: n) hless, hless)

def omegaTreeN_strong_rec_data (P : TreeN → Type)
    (step : ∀ n, (∀ m, TreeN.PathLT m n → P m) → P n) :
    ∀ n, P n :=
  fun n => (omegaTreeN_strong_rec_aux P step n).1

private def omegaFiniteWitnessFunctions_aux
    {α β γ : Type} [DecidableEq α]
    (P : α → β → γ → Prop) (defaultβ : β) (defaultγ : γ) :
    (keys : List α) →
    (∀ k, InL k keys → Σ b : β, { c : γ // P k b c }) →
    Σ f : α → β, { g : α → γ // ∀ k, InL k keys → P k (f k) (g k) }
  | [], _ => ⟨fun _ => defaultβ, fun _ => defaultγ, fun _ hk => False.elim hk⟩
  | head :: tail, hExists =>
      match hExists head (Or.inl rfl),
        omegaFiniteWitnessFunctions_aux P defaultβ defaultγ tail
          (fun k hk => hExists k (Or.inr hk)) with
      | ⟨b, c, hbc⟩, ⟨f, g, hf⟩ =>
          ⟨(fun k => if k = head then b else f k),
            (fun k => if k = head then c else g k), by
              intro k hk
              by_cases heq : k = head
              · subst k
                simp only
                exact hbc
              · have htail : InL k tail := by
                  cases hk with
                  | inl he => exact (heq he).elim
                  | inr h => exact h
                simp only [ite_eq_right heq]
                exact hf k htail⟩

def omegaFiniteWitnessFunctions_data
    {α β γ : Type} [DecidableEq α]
    (keys : List α) (P : α → β → γ → Prop)
    (defaultβ : β) (defaultγ : γ)
    (hExists : ∀ k, InL k keys → Σ b : β, { c : γ // P k b c }) :
    Σ f : α → β, { g : α → γ //
      ∀ k, InL k keys → P k (f k) (g k) } :=
  omegaFiniteWitnessFunctions_aux P defaultβ defaultγ keys hExists

def omegaHullEdges_fixed_or_unfixed_endpoint_data
    (vs : List (OmegaNode TreeN.zero)) :
    (F : List (OmegaOrientedEdge TreeN.zero)) →
    PSum (∀ e, InL e F →
        InL e.1 vs ∧ InL (omegaStep TreeN.zero e.1 e.2) vs)
      (Σ' w : OmegaNode TreeN.zero, Σ' e : OmegaOrientedEdge TreeN.zero,
       InL e F ∧
       (w = e.1 ∨ w = omegaStep TreeN.zero e.1 e.2) ∧
       ¬ InL w vs)
  | [] => PSum.inl (fun _ he => False.elim he)
  | e :: F =>
      match hl : memB e.1 vs with
      | false =>
          PSum.inr ⟨e.1, e, Or.inl rfl, Or.inl rfl,
            (memB_false_iff e.1 vs).mp hl⟩
      | true =>
          match hr : memB (omegaStep TreeN.zero e.1 e.2) vs with
          | false =>
              PSum.inr ⟨omegaStep TreeN.zero e.1 e.2, e,
                Or.inl rfl, Or.inr rfl,
                (memB_false_iff (omegaStep TreeN.zero e.1 e.2) vs).mp hr⟩
          | true =>
              match omegaHullEdges_fixed_or_unfixed_endpoint_data vs F with
              | PSum.inl hfixed =>
                  PSum.inl (by
                    intro f hf
                    cases hf with
                    | inl he =>
                        rw [he]
                        exact ⟨(memB_iff e.1 vs).mp hl,
                          (memB_iff (omegaStep TreeN.zero e.1 e.2) vs).mp hr⟩
                    | inr hf => exact hfixed f hf)
              | PSum.inr ⟨w, f, hf, hend, hnot⟩ =>
                  PSum.inr ⟨w, f, Or.inr hf, hend, hnot⟩

def omegaComputedHull_fixed_or_split_data
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) :
    PSum (∀ e, InL e (omegaComputedTerminalHullEdges anchor vs) →
      InL e.1 vs ∧ InL (omegaStep TreeN.zero e.1 e.2) vs)
      (Σ' w : OmegaNode TreeN.zero,
        OmegaComputedHullVertex anchor vs w ∧ ¬ InL w vs) :=
  match omegaHullEdges_fixed_or_unfixed_endpoint_data vs
      (omegaComputedTerminalHullEdges anchor vs) with
  | PSum.inl h => PSum.inl h
  | PSum.inr ⟨w, e, he, hend, hnot⟩ =>
      PSum.inr ⟨w, Or.inr ⟨e, he, hend⟩, hnot⟩

end Rootless
end LocalStar
