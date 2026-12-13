import Phase3_0105.Memory
import Phase3_0103.MonitoredEffects
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "Q" => omegaHaarCompletion_residual p
local notation "E" => omegaHaarCompletion_energy p
local notation "Z" => omegaHaarCompletion_zero p
local notation "J" => (fun L X => r181ResponseEval p (r186HistoryExpr L) X)
local notation "ev" => r181AlgebraRep p
local notation "ω" => r185VectorState p

abbrev cnnaTraceRun (S : H → H) : TreeN → H → H := cnnaMemory_iter p S

theorem cnnaTrace_after_write (S : H → H) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (X : H) (k : TreeN) (R : R185Region) (allow : r186HistoryAllowed R L)
    (away : ∀ n a, R a → P a (cnnaTraceRun p S (TreeN.succ n) (J L X)) = Z) :
    cnnaTraceRun p (fun Y => S (J L Y)) (TreeN.succ k) X = cnnaTraceRun p S (TreeN.succ k) (J L X) := by
  induction k with
  | nil => rfl
  | cons u k ih =>
    change S (J L (cnnaTraceRun p (fun Y => S (J L Y)) (TreeN.succ k) X)) =
      S (cnnaTraceRun p S (TreeN.succ k) (J L X))
    rw [ih]
    exact congrArg S (r186History_commonKernel_fixed p R L allow _ (fun a ha => away k a ha))

theorem cnnaTrace_moving_cut (S : H → H) (a : TreeN → OmegaHaarAnchorIndex)
    (cov : ∀ n Y, P (a (TreeN.succ n)) (S Y) = S (P (a n) Y)) (k : TreeN) (Y : H) :
    P (a k) (cnnaTraceRun p S k Y) = cnnaTraceRun p S k (P (a TreeN.zero) Y) := by
  induction k with
  | nil => rfl
  | cons u k ih =>
    change P (a (TreeN.succ k)) (S (cnnaTraceRun p S k Y)) = S (cnnaTraceRun p S k (P (a TreeN.zero) Y))
    rw [cov, ih]

theorem cnnaTrace_iter_energy (S : H → H) (iso : ∀ Y, E (S Y) = E Y) (k : TreeN) (Y : H) :
    E (cnnaTraceRun p S k Y) = E Y := by
  induction k with
  | nil => rfl
  | cons u k ih =>
    change E (S (cnnaTraceRun p S k Y)) = E Y
    rw [iso, ih]

theorem cnnaTrace_keep_effect (S : H → H) (a : TreeN → OmegaHaarAnchorIndex)
    (cov : ∀ n Y, P (a (TreeN.succ n)) (S Y) = S (P (a n) Y))
    (iso : ∀ Y, E (S Y) = E Y) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (R : R185Region) (allow : r186HistoryAllowed R L)
    (C : R181ResponseAlgebra p) (X : H) (k : TreeN)
    (away : ∀ n d, R d → P d (cnnaTraceRun p S (TreeN.succ n) (J L (ev C X))) = Z) :
    E (P (a (TreeN.succ k)) (cnnaTraceRun p (fun Y => S (J L Y)) (TreeN.succ k) (ev C X))) =
      ω X (p3daGram p (r181AlgebraMul p (p3daKeep p (a TreeN.zero) L) C)) := by
  rw [cnnaTrace_after_write p S L (ev C X) k R allow away, cnnaTrace_moving_cut p S a cov,
    cnnaTrace_iter_energy p S iso, p3da_gram_read, r181AlgebraMul_rep, p3da_keep_eval]

theorem cnnaTrace_exit_effect (S : H → H) (a : TreeN → OmegaHaarAnchorIndex)
    (cov : ∀ n Y, P (a (TreeN.succ n)) (S Y) = S (P (a n) Y))
    (iso : ∀ Y, E (S Y) = E Y) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (R : R185Region) (allow : r186HistoryAllowed R L)
    (C : R181ResponseAlgebra p) (X : H) (k : TreeN)
    (away : ∀ n d, R d → P d (cnnaTraceRun p S (TreeN.succ n) (J L (ev C X))) = Z) :
    E (Q (a (TreeN.succ k)) (cnnaTraceRun p (fun Y => S (J L Y)) (TreeN.succ k) (ev C X))) =
      ω X (p3daGram p (r181AlgebraMul p (p3daExit p (a TreeN.zero) L) C)) := by
  rw [cnnaTrace_after_write p S L (ev C X) k R allow away, p3da_gram_read, r181AlgebraMul_rep, p3da_exit_eval]
  let Y := r181ResponseEval p (r186HistoryExpr L) (ev C X)
  let W := cnnaTraceRun p S (TreeN.succ k) Y
  have h := (omegaHaarCompletion_reminimize_pythagoras p (a (TreeN.succ k)) W).symm.trans
    ((cnnaTrace_iter_energy p S iso (TreeN.succ k) Y).trans (omegaHaarCompletion_reminimize_pythagoras p (a TreeN.zero) Y))
  rw [show P (a (TreeN.succ k)) W = cnnaTraceRun p S (TreeN.succ k) (P (a TreeN.zero) Y) from cnnaTrace_moving_cut p S a cov _ Y,
    cnnaTrace_iter_energy p S iso] at h
  exact CRing.add_left_cancel h

theorem cnnaTrace_commutator_support (a d : OmegaHaarAnchorIndex) :
    (∀ X : H, omegaHaarCompletion_commutator p a d X = Z) ∨
      (∃ D : R252RankData p a d, ∀ X : H, ∃ x y : TreeR QStar,
        omegaHaarCompletion_commutator p a d X = r252Plane D x y) ∨
      (∃ D : R252RankData p d a, ∀ X : H, ∃ x y : TreeR QStar,
        omegaHaarCompletion_commutator p d a X = r252Plane D x y) := by
  rcases r251_sector_cases a d with ha | hd | ho | ha | hd
  · exact Or.inl (omegaHaarCompletion_commutator_nested_zero p a d ha)
  · apply Or.inl
    intro X
    unfold omegaHaarCompletion_commutator
    rw [omegaHaarCompletion_reminimize_nested_up p d a hd, omegaHaarCompletion_reminimize_nested_down p d a hd]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  · apply Or.inl
    intro X
    unfold omegaHaarCompletion_commutator
    rw [omegaHaarCompletion_reminimize_disjoint_zero p a d X ho,
      omegaHaarCompletion_reminimize_disjoint_zero p d a X (fun e => (ho e).symm)]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  · obtain ⟨D⟩ := r252_cross_rank_at p a d ha
    exact Or.inr (Or.inl ⟨D, fun X => (r252_C_image D _).mp ⟨X,rfl⟩⟩)
  · obtain ⟨D⟩ := r252_cross_rank_at p d a hd
    exact Or.inr (Or.inr ⟨D, fun X => (r252_C_image D _).mp ⟨X,rfl⟩⟩)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaTraceRun
#print axioms LocalStar.Rootless.cnnaTrace_after_write
#print axioms LocalStar.Rootless.cnnaTrace_moving_cut
#print axioms LocalStar.Rootless.cnnaTrace_iter_energy
#print axioms LocalStar.Rootless.cnnaTrace_keep_effect
#print axioms LocalStar.Rootless.cnnaTrace_exit_effect
#print axioms LocalStar.Rootless.cnnaTrace_commutator_support
