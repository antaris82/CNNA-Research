import Rootless_Global.G692HaarResponseAlgebraLinear
import Rootless_Global.G697HaarResponseCovariantAlgebra

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def R185Region := OmegaHaarAnchorIndex → Prop

def r185ConeRegion (a : OmegaHaarAnchorIndex) : R185Region := fun d => OmegaHaarAnchorLE d a

def r185RegionExpr (R : R185Region) : R181ResponseExpr → Prop
  | .unit => True
  | .sector a => R a
  | .sum X Y => r185RegionExpr R X ∧ r185RegionExpr R Y
  | .scale _ X => r185RegionExpr R X
  | .product X Y => r185RegionExpr R X ∧ r185RegionExpr R Y

def r185RegionAlgebra (p : OmegaNode TreeN.zero) (R : R185Region) (A : R181ResponseAlgebra p) : Prop :=
  ∃ X, r185RegionExpr R X ∧ r181AlgebraClass p X = A

theorem r185RegionExpr_mono (R S : R185Region) (h : ∀ a, R a → S a) (X : R181ResponseExpr) :
    r185RegionExpr R X → r185RegionExpr S X := by
  induction X with
  | unit => exact fun _ => trivial
  | sector a => exact h a
  | sum X Y hx hy => exact fun e => ⟨hx e.1,hy e.2⟩
  | scale r X hx => exact hx
  | product X Y hx hy => exact fun e => ⟨hx e.1,hy e.2⟩

theorem r185RegionExpr_star (R : R185Region) (X : R181ResponseExpr) :
    r185RegionExpr R X → r185RegionExpr R (r181ResponseStar X) := by
  induction X with
  | unit => exact fun _ => trivial
  | sector a => exact id
  | sum X Y hx hy => exact fun e => ⟨hx e.1,hy e.2⟩
  | scale r X hx => exact hx
  | product X Y hx hy => exact fun e => ⟨hy e.2,hx e.1⟩

theorem r185RegionAlgebra_mono (p : OmegaNode TreeN.zero) (R S : R185Region) (h : ∀ a, R a → S a)
    (A : R181ResponseAlgebra p) (ha : r185RegionAlgebra p R A) : r185RegionAlgebra p S A := by
  obtain ⟨X,hX,he⟩ := ha
  exact ⟨X,r185RegionExpr_mono R S h X hX,he⟩

theorem r185Cone_isotony (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (A : R181ResponseAlgebra p) (ha : r185RegionAlgebra p (r185ConeRegion a) A) :
    r185RegionAlgebra p (r185ConeRegion d) A :=
  r185RegionAlgebra_mono p _ _ (fun s hs => omegaHaarAnchorLE_trans s a d hs h) A ha

theorem r185RegionAlgebra_one (p : OmegaNode TreeN.zero) (R : R185Region) :
    r185RegionAlgebra p R (r181AlgebraOne p) := ⟨.unit,trivial,rfl⟩

theorem r185RegionAlgebra_sector (p : OmegaNode TreeN.zero) (R : R185Region) (a : OmegaHaarAnchorIndex) (ha : R a) :
    r185RegionAlgebra p R (r181AlgebraClass p (.sector a)) := ⟨.sector a,ha,rfl⟩

theorem r185RegionAlgebra_add (p : OmegaNode TreeN.zero) (R : R185Region) (A B : R181ResponseAlgebra p)
    (ha : r185RegionAlgebra p R A) (hb : r185RegionAlgebra p R B) : r185RegionAlgebra p R (r181AlgebraAdd p A B) := by
  obtain ⟨X,hX,rfl⟩ := ha
  obtain ⟨Y,hY,rfl⟩ := hb
  exact ⟨.sum X Y,⟨hX,hY⟩,rfl⟩

theorem r185RegionAlgebra_mul (p : OmegaNode TreeN.zero) (R : R185Region) (A B : R181ResponseAlgebra p)
    (ha : r185RegionAlgebra p R A) (hb : r185RegionAlgebra p R B) : r185RegionAlgebra p R (r181AlgebraMul p A B) := by
  obtain ⟨X,hX,rfl⟩ := ha
  obtain ⟨Y,hY,rfl⟩ := hb
  exact ⟨.product X Y,⟨hX,hY⟩,rfl⟩

theorem r185RegionAlgebra_scale (p : OmegaNode TreeN.zero) (R : R185Region) (s : TreeR QStar) (A : R181ResponseAlgebra p)
    (ha : r185RegionAlgebra p R A) : r185RegionAlgebra p R (r181AlgebraScale p s A) := by
  obtain ⟨X,hX,rfl⟩ := ha
  exact ⟨.scale s X,hX,rfl⟩

theorem r185RegionAlgebra_star (p : OmegaNode TreeN.zero) (R : R185Region) (A : R181ResponseAlgebra p)
    (ha : r185RegionAlgebra p R A) : r185RegionAlgebra p R (r181AlgebraStar p A) := by
  obtain ⟨X,hX,rfl⟩ := ha
  exact ⟨r181ResponseStar X,r185RegionExpr_star R X hX,rfl⟩

theorem r185RegionAlgebra_rebase (p t : OmegaNode TreeN.zero) (R : R185Region) (A : R181ResponseAlgebra p)
    (ha : r185RegionAlgebra p R A) : r185RegionAlgebra t R (r182AlgebraRebase p t A) := by
  obtain ⟨X,hX,rfl⟩ := ha
  exact ⟨X,hX,rfl⟩

theorem r185RegionExpr_commute (p : OmegaNode TreeN.zero) (R : R185Region) (T : R165Endo p)
    (ha : ∀ U V, T (omegaHaarCompletion_add p U V) = omegaHaarCompletion_add p (T U) (T V))
    (hs : ∀ s U, T (omegaHaarCompletion_scale p s U) = omegaHaarCompletion_scale p s (T U))
    (hc : ∀ a, R a → ∀ U, T (omegaHaarCompletion_reminimize p a U) = omegaHaarCompletion_reminimize p a (T U))
    (X : R181ResponseExpr) : r185RegionExpr R X → ∀ U, T (r181ResponseEval p X U) = r181ResponseEval p X (T U) := by
  induction X with
  | unit => intro _ U; rfl
  | sector a => exact hc a
  | sum X Y hx hy =>
    intro h U
    change T (omegaHaarCompletion_add p (r181ResponseEval p X U) (r181ResponseEval p Y U)) = _
    rw [ha,hx h.1 U,hy h.2 U] <;> rfl
  | scale r X hx =>
    intro h U
    change T (omegaHaarCompletion_scale p r (r181ResponseEval p X U)) = _
    rw [hs,hx h U] <;> rfl
  | product X Y hx hy =>
    intro h U
    change T (r181ResponseEval p X (r181ResponseEval p Y U)) = _
    rw [hx h.1,hy h.2] <;> rfl

def r185AnchorDisjoint (a d : OmegaHaarAnchorIndex) : Prop :=
  ∀ e : OmegaOrientedEdge TreeN.zero,
    (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) ∨
    (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) n))

theorem r185AnchorDisjoint_symm (a d : OmegaHaarAnchorIndex) (h : r185AnchorDisjoint a d) : r185AnchorDisjoint d a := fun e => (h e).symm

theorem r185AnchorDisjoint_down (a d s t : OmegaHaarAnchorIndex) (ha : OmegaHaarAnchorLE s a) (hd : OmegaHaarAnchorLE t d)
    (h : r185AnchorDisjoint a d) : r185AnchorDisjoint s t := by
  intro e
  cases h e with
  | inl he =>
    left
    intro n hn
    obtain ⟨m,hm⟩ := omegaHaarAnchorLE_edgeCovered s a ha n e hn
    exact he m hm
  | inr he =>
    right
    intro n hn
    obtain ⟨m,hm⟩ := omegaHaarAnchorLE_edgeCovered t d hd n e hn
    exact he m hm

theorem r185Regional_locality (p : OmegaNode TreeN.zero) (R S : R185Region)
    (h : ∀ a d, R a → S d → r185AnchorDisjoint a d) (A B : R181ResponseAlgebra p)
    (ha : r185RegionAlgebra p R A) (hb : r185RegionAlgebra p S B) :
    r181AlgebraMul p A B = r181AlgebraMul p B A := by
  obtain ⟨X,hX,rfl⟩ := ha
  obtain ⟨Y,hY,rfl⟩ := hb
  apply r181AlgebraRep_injective p
  funext U
  change r181ResponseEval p X (r181ResponseEval p Y U) = r181ResponseEval p Y (r181ResponseEval p X U)
  apply r185RegionExpr_commute p S (r181ResponseEval p X) (r181ResponseEval_add p X) (r181ResponseEval_scale p X) _ Y hY U
  intro d hd V
  have hh : ∀ a, R a → ∀ W, omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a W) = omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d W) := by
    intro a ha W
    rw [omegaHaarCompletion_reminimize_disjoint_zero p d a W (r185AnchorDisjoint_symm a d (h a d ha hd)),
      omegaHaarCompletion_reminimize_disjoint_zero p a d W (h a d ha hd)]
  exact (r185RegionExpr_commute p R (omegaHaarCompletion_reminimize p d)
    (omegaHaarCompletion_reminimize_add p d) (fun s W => omegaHaarCompletion_reminimize_scale p d W s) hh X hX V).symm

theorem r185Cone_locality (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (h : r185AnchorDisjoint a d)
    (A B : R181ResponseAlgebra p) (ha : r185RegionAlgebra p (r185ConeRegion a) A)
    (hb : r185RegionAlgebra p (r185ConeRegion d) B) : r181AlgebraMul p A B = r181AlgebraMul p B A :=
  r185Regional_locality p _ _ (fun s t hs ht => r185AnchorDisjoint_down a d s t hs ht h) A B ha hb

theorem r185Cone_parent_central (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (A : R181ResponseAlgebra p)
    (ha : r185RegionAlgebra p (r185ConeRegion a) A) :
    r181AlgebraMul p (r181AlgebraClass p (.sector a)) A = r181AlgebraMul p A (r181AlgebraClass p (.sector a)) := by
  obtain ⟨X,hX,rfl⟩ := ha
  apply r181AlgebraRep_injective p
  funext U
  change omegaHaarCompletion_reminimize p a (r181ResponseEval p X U) = r181ResponseEval p X (omegaHaarCompletion_reminimize p a U)
  apply r185RegionExpr_commute p (r185ConeRegion a) _ (omegaHaarCompletion_reminimize_add p a)
    (fun s W => omegaHaarCompletion_reminimize_scale p a W s) _ X hX U
  intro d hd V
  rw [omegaHaarCompletion_reminimize_nested_up p d a hd,omegaHaarCompletion_reminimize_nested_down p d a hd]

end Rootless
end LocalStar
