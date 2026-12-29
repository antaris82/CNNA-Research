import NativeSuccessorCompiler

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeSuccessorWindow
open SuccessorSpareFrame
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Cut" => OmegaHaarAnchorIndex
local notation "d" => r86C_haarDist
local notation "run" => PrimitiveConjugateMark.run
local notation "cap" => MarkerModulus.precision
local notation "Chart" => ffFoilAdjacentChart
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero

def afterChart (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) : TreeN → H p
    | [] => Chart p b c x y
    | _::n => afterChart p (s b) (liftChild b c) x y n

def joinWords : List (List Cut) → List Cut
    | [] => []
    | w::ws => appL (joinWords ws) w

def budget (b k : TreeN) : TreeN → F
    | [] => 𝟘
    | _::n => cap (s (b+k))+budget (s b) k n

theorem budget_bound (b k n : TreeN) : budget b k n ≤ cap (b+k) := by
    induction n generalizing b with
    | nil => exact ofQ_le_ofQ (eps_nonneg _)
    | cons i n ih =>
      cases i
      change cap (s (b+k))+budget (s b) k n ≤ cap (b+k)
      have hh := TreeR.add_le_add (TreeR.le_refl (cap (s (b+k)))) (ih (s b))
      rw [TreeN.succ_add,FiniteMarker.cap_double] at hh
      exact hh

def StepBound (p : N) (b : TreeN) (c : Child (r248Arity b)) (k : TreeN) (word : List Cut) : Prop :=
    ∀ x y : F, x*x+y*y ≤ 𝟙 →
      d p (run p word (Chart p b c x y)) (Chart p (s b) (liftChild b c) x y) ≤ cap (s (b+k))

inductive ValidWindow (p : N) (k : TreeN) :
    (b : TreeN) → Child (r248Arity b) → TreeN → List (List Cut) → Prop where
    | nil (b : TreeN) (c : Child (r248Arity b)) : ValidWindow p k b c o []
    | cons (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) (w : List Cut) (ws : List (List Cut)) :
        StepBound p b c k w → ValidWindow p k (s b) (liftChild b c) n ws →
        ValidWindow p k b c (s n) (w::ws)

theorem exists_window (p : N) (b : TreeN) (c : Child (r248Arity b)) (n k : TreeN) :
    ∃ ws : List (List Cut), ValidWindow p k b c n ws := by
    induction n generalizing b with
    | nil => exact ⟨[],.nil b c⟩
    | cons i n ih =>
      cases i
      obtain ⟨w,hw⟩ := NativeSuccessorCompiler.step p b c (s (b+k))
      obtain ⟨ws,hs⟩ := ih (s b) (liftChild b c)
      exact ⟨w::ws,.cons b c n w ws hw hs⟩

theorem window_error (p : N) (b : TreeN) (c : Child (r248Arity b)) (n k : TreeN)
    (ws : List (List Cut)) (hw : ValidWindow p k b c n ws) :
    ∀ x y : F, x*x+y*y ≤ 𝟙 →
      d p (run p (joinWords ws) (Chart p b c x y)) (afterChart p b c x y n) ≤ budget b k n := by
    induction hw with
    | nil b c =>
      intro x y _
      change d p (Chart p b c x y) (Chart p b c x y) ≤ 𝟘
      rw [(r86C_haarDist_zero_iff p _ _).mpr rfl]
      exact TreeR.le_refl _
    | cons b c n w ws hstep hwin ih =>
      intro x y hxy
      change d p (run p (appL (joinWords ws) w) (Chart p b c x y))
        (afterChart p (s b) (liftChild b c) x y n) ≤ cap (s (b+k))+budget (s b) k n
      rw [PrimitiveConjugateMark.run_append]
      apply TreeR.le_trans (r87C_haarDist_triangle p _
        (run p (joinWords ws) (Chart p (s b) (liftChild b c) x y)) _)
      rw [PrimitiveConjugateMark.run_dist]
      exact TreeR.add_le_add (hstep x y hxy) (ih x y hxy)

theorem uniform_window (p : N) (b : TreeN) (c : Child (r248Arity b)) (n k : TreeN) :
    ∃ ws : List (List Cut), ValidWindow p k b c n ws ∧ budget b k n ≤ cap (b+k) ∧
      ∀ x y : F, x*x+y*y ≤ 𝟙 →
        d p (run p (joinWords ws) (Chart p b c x y)) (afterChart p b c x y n) ≤ cap (b+k) := by
    obtain ⟨ws,hw⟩ := exists_window p b c n k
    exact ⟨ws,hw,budget_bound b k n,fun x y h => TreeR.le_trans (window_error p b c n k ws hw x y h) (budget_bound b k n)⟩

theorem vanishing_window (p : N) (b m : TreeN) (c : Child (r248Arity b)) (n : TreeN)
    (h : TreeN.PathLE m b) :
    ∃ ws : List (List Cut), ValidWindow p o b c n ws ∧ budget b o n ≤ cap m ∧
      ∀ x y : F, x*x+y*y ≤ 𝟙 →
        d p (run p (joinWords ws) (Chart p b c x y)) (afterChart p b c x y n) ≤ cap m := by
    obtain ⟨ws,hw,hb,he⟩ := uniform_window p b c n o
    rw [TreeN.add_zero] at hb he
    have hh := ofQ_le_ofQ (eps_le_eps (K := QStar) h)
    exact ⟨ws,hw,TreeR.le_trans hb hh,fun x y hxy => TreeR.le_trans (he x y hxy) hh⟩

end LocalStar.Rootless.NativeSuccessorWindow
