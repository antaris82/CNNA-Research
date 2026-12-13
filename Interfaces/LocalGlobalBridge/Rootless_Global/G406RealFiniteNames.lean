import Rootless_Global.G402RealLocalTrace

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealFiniteNames {α : Type} [DecidableEq α] (L : List α)
    (U : α → TreeR QStar) :
    ∃ f : α → CSeq QStar, ∀ x, InL x L → TreeR.mkR (f x) = U x := by
  induction L with
  | nil => exact ⟨fun _ => constSeq 𝟘, fun _ h => h.elim⟩
  | cons x L ih =>
    obtain ⟨f,hf⟩ := ih
    have hx : ∃ a : CSeq QStar, TreeR.mkR a = U x := by
      induction U x using TreeR.ind_mkR with
      | h a => exact ⟨a,rfl⟩
    obtain ⟨a,ha⟩ := hx
    refine ⟨fun y => if y = x then a else f y,?_⟩
    intro y hy
    change TreeR.mkR (if y = x then a else f y) = U y
    by_cases he : y = x
    · rw [ite_eq_left he,he]
      exact ha
    · rw [ite_eq_right he]
      exact hf y (hy.resolve_left he)

theorem omegaRealListSum_converges {α : Type} (L : List α)
    (f : TreeN → α → TreeR QStar) (g : α → TreeR QStar)
    (h : ∀ x, InL x L → TreeR.ConvergesTo (fun n => f n x) (g x)) :
    TreeR.ConvergesTo (fun n => SComplex.sumRL L (f n)) (SComplex.sumRL L g) := by
  induction L with
  | nil => exact omegaRealConverges_constant 𝟘
  | cons x L ih =>
    exact TreeR.converges_add (h x (Or.inl rfl)) (ih (fun y hy => h y (Or.inr hy)))

def omegaRealCylinderMean (q n : TreeN) (f : Word (Child q) → TreeR QStar) : TreeR QStar :=
  TreeR.ofQ (omegaSectorCylinderWeight q n) * SComplex.sumRL (omegaSectorWords q n) f

theorem omegaRealCylinderMean_ofQ (q n : TreeN) (f : Word (Child q) → QStar) :
    omegaRealCylinderMean q n (fun w => TreeR.ofQ (f w)) = TreeR.ofQ (omegaSectorCylinderMean q n f) := by
  unfold omegaRealCylinderMean omegaSectorCylinderMean
  rw [SComplex.sumRL_ofQ,omegaSectorWords_sum,TreeR.ofQ_mul]

theorem omegaRealCylinderMean_converges (q n : TreeN)
    (f : TreeN → Word (Child q) → TreeR QStar) (g : Word (Child q) → TreeR QStar)
    (h : ∀ w, InL w (omegaSectorWords q n) → TreeR.ConvergesTo (fun i => f i w) (g w)) :
    TreeR.ConvergesTo (fun i => omegaRealCylinderMean q n (f i)) (omegaRealCylinderMean q n g) :=
  TreeR.converges_mul (omegaRealConverges_constant _)
    (omegaRealListSum_converges (omegaSectorWords q n) f g h)

theorem omegaRealEnergyOn_pointwise_converges
    (F : List (OmegaOrientedEdge TreeN.zero))
    (f : TreeN → OmegaNode TreeN.zero → TreeR QStar) (U : OmegaNode TreeN.zero → TreeR QStar)
    (h : ∀ e, InL e F → TreeR.ConvergesTo (fun n => f n e.1) (U e.1) ∧
      TreeR.ConvergesTo (fun n => f n (omegaStep TreeN.zero e.1 e.2)) (U (omegaStep TreeN.zero e.1 e.2))) :
    TreeR.ConvergesTo (fun n => omegaRealEnergyOn (f n) F) (omegaRealEnergyOn U F) := by
  apply omegaRealListSum_converges
  intro e he
  have hd := TreeR.converges_add (h e he).1 (TreeR.converges_neg (h e he).2)
  exact TreeR.converges_mul hd hd

end Rootless
end LocalStar
