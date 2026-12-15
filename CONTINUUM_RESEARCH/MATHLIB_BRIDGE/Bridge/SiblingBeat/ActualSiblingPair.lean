import Phase3_0202.FoilMultiChannelSpectrum
-- CL-95 (claim 1fcb5aa780774077b5c8e3ccafc98b91): accepted candidate ActualSiblingPair.lean, body verbatim; integrated as comparison module Bridge.SiblingBeat.ActualSiblingPair.
-- No import line was renamed; all other lines are unchanged.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "T" => omegaRealTwo

private theorem ewBeat_chart_fixed (p : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (f : Child (r248Arity k) → QStar) :
    P p (r249Base p k) (ffMCSiblingChart p k L f) = ffMCSiblingChart p k L f := by
    induction L with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons i L ih =>
      change P p (r249Base p k)
          (A p (S p (ofQ (f i)) (ffMCSibV p k i)) (ffMCSiblingChart p k L f)) =
          A p (S p (ofQ (f i)) (ffMCSibV p k i)) (ffMCSiblingChart p k L f)
      rw [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale,
          r249_eval_fixed p k [] i, ih]

private theorem ewBeat_two_sum (p : N) (k : TreeN) (i j : Child (r248Arity k)) (x : H p) :
    ffMCSiblingSum p k [i,j] x = ffSiblingSum p (ffMCSibCut p k i) (ffMCSibCut p k j) x := by
    change A p (S p 𝟙 (P p (ffMCSibCut p k i) x))
      (A p (S p 𝟙 (P p (ffMCSibCut p k j) x)) (omegaHaarCompletion_zero p)) =
        A p (P p (ffMCSibCut p k i) x) (P p (ffMCSibCut p k j) x)
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero]

theorem ff_ew_sibling_actual_pair (p : N) (k : TreeN) (i j : Child (r248Arity k))
    (hne : i ≠ j) (hn : NodupL [i,j])
    (f : Child (r248Arity k) → QStar)
    (mode : Bool)
    (hc : mode = true → sumL [i,j] f = 𝟘) :
    let a := ffMCSibCut p k i
    let b := ffMCSibCut p k j
    let q := r249Base p k
    let v := ffMCSiblingChart p k [i,j] (if mode then f else fun _ => 𝟙)
    let l : F := if mode then ofQ (inv (r249P k) * inv (r249P k)) else
      ofQ (((inv (r249P k)*inv (r249P k))*inv (r249P k)) *
        (r249P k + -natCast (K := QStar) (Word.depth [i,j])))
    let x := omegaHaarCompletion_residual p q (ffSiblingSum p a b v)
    let u := p3psWord p [a,b,q]
    B p v x = 𝟘 ∧ B p x x = (l + -(l*l))*B p v v ∧
        u v = A p (S p (𝟙 + -(T*l)) v) (S p T x) ∧
        u x = A p (S p (-(T*(l + -(l*l)))) v) (S p (𝟙 + -(T*l)) x) := by
    dsimp only
    have hd : R251EdgeDisjoint (ffMCSibCut p k i) (ffMCSibCut p k j) :=
      p3gp_sibling_disjoint p (TreeN.succ k) (TreeN.succ k) i.idx j.idx
        (fun h => hne (Child.ext h))
    apply ff_r249_sibling_defect_plane p _ _ _ hd
    · exact ewBeat_chart_fixed p k [i,j] _
    · rw [← ewBeat_two_sum p k i j]
      cases mode
      · simp only [Bool.false_eq_true,ite_false]
        exact ff_mc_sibling_collective_eigen p k [i,j] hn
      · simp only [ite_true]
        exact ff_mc_sibling_contrast_eigen p k [i,j] hn f (hc rfl)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_sibling_actual_pair
