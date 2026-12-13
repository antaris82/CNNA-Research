import Phase3_0100.GlobalCommutant
import Phase3_0110.ResidualGram
import Rootless_Global.G703HaarSectorResidualProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "B" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
local notation "ev" => r181ResponseEval o

theorem p3di_response_rank_transport (F X : R181ResponseExpr) (u : H) (k : TreeR QStar)
    (hx : ∀ Y : H, ev X Y = S (k * B u Y) u) (Y : H) :
    ev (.product F (.product X (r181ResponseStar F))) Y =
      S (k * B (ev F u) Y) (ev F u) := by
  change ev F (ev X (ev (r181ResponseStar F) Y)) = _
  rw [hx,r181ResponseEval_scale,← r181ResponseStar_pair o F u Y]

theorem p3di_eval_rank_actual (b : TreeN) (c : Child (r248Arity b)) (w : R248Word b) (Y : H) :
    ev (p3kAncestorRankExpr (omegaSelectedWordNode TreeN.zero o w) b c []) Y =
      S (r249CK b [c] * B (r249Eval o b w c) Y) (r249Eval o b w c) := by
  let q := omegaSelectedWordNode TreeN.zero o w
  have he : p3cxEtaAt o ⟨q,b⟩ [c] = r249Eval o b w c := by
    change omegaHaarCompletion_rebase q o (r249Eta q b [c]) = _
    rw [p3cw_eta_root]
    change r248Ancestor o q b (r249Amplitude b c) = r249Block o b w (r249Amplitude b c)
    rw [r249_ancestor_rebase o q b _ (r249_amp_balanced b c)]
    exact (r228_block_reanchor o (r249Base o b) w _ (r249_amp_balanced b c)).symm
  have hh := p3cx_eta_at_rank_actual o ⟨q,b⟩ c [] Y
  change ev (p3kAncestorRankExpr q b c []) Y =
    S (r249CK b [c] * B (p3cxEtaAt o ⟨q,b⟩ [c]) Y) (p3cxEtaAt o ⟨q,b⟩ [c]) at hh
  rw [he] at hh
  exact hh

theorem p3di_profile_from_eval (b d : TreeN) (h : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (w : R248Word b) :
    ev (.sector (r249Deep o b d (c::w))) (r249Eval o b w c) = r249Profile o b d h (c::w) := by
  have hh := r249_Q_ancestor o b d h [] c w (r249Amplitude b c) (r249_amp_balanced b c)
  rw [r249_coeff_nil,r249_amp_selected,TreeR.ofQ_one,omegaHaarCompletion_scale_one] at hh
  exact hh

theorem p3di_profile_rank_actual (b d : TreeN) (h : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (w : R248Word b) (Y : H) :
    ev (.product (.sector (r249Deep o b d (c::w)))
      (.product (p3kAncestorRankExpr (omegaSelectedWordNode TreeN.zero o w) b c [])
        (.sector (r249Deep o b d (c::w))))) Y =
      S (r249CK b [c] * B (r249Profile o b d h (c::w)) Y) (r249Profile o b d h (c::w)) := by
  have hh := p3di_response_rank_transport o (.sector (r249Deep o b d (c::w)))
    (p3kAncestorRankExpr (omegaSelectedWordNode TreeN.zero o w) b c []) (r249Eval o b w c)
    (r249CK b [c]) (p3di_eval_rank_actual o b c w) Y
  rw [p3di_profile_from_eval o b d h c w] at hh
  exact hh

theorem p3di_profile_residual_rank_actual (b d : TreeN) (h : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (w : R248Word b) (a : OmegaHaarAnchorIndex) (Y : H) :
    let F : R181ResponseExpr := .sum .unit (.scale (-𝟙) (.sector a))
    let X : R181ResponseExpr := .product (.sector (r249Deep o b d (c::w)))
      (.product (p3kAncestorRankExpr (omegaSelectedWordNode TreeN.zero o w) b c [])
        (.sector (r249Deep o b d (c::w))))
    let u := omegaHaarCompletion_difference o (r249Profile o b d h (c::w))
      (omegaHaarCompletion_reminimize o a (r249Profile o b d h (c::w)))
    ev (.product F (.product X (r181ResponseStar F))) Y = S (r249CK b [c] * B u Y) u := by
  dsimp only
  let F : R181ResponseExpr := .sum .unit (.scale (-𝟙) (.sector a))
  let X : R181ResponseExpr := .product (.sector (r249Deep o b d (c::w)))
      (.product (p3kAncestorRankExpr (omegaSelectedWordNode TreeN.zero o w) b c [])
        (.sector (r249Deep o b d (c::w))))
  let u := r249Profile o b d h (c::w)
  have he : ev F u = omegaHaarCompletion_difference o u (omegaHaarCompletion_reminimize o a u) := by
    change omegaHaarCompletion_add o u (S (-𝟙) (omegaHaarCompletion_reminimize o a u)) = _
    rw [r184Scale_minusOne] <;> rfl
  have hh := p3di_response_rank_transport o F X u (r249CK b [c])
    (p3di_profile_rank_actual o b d h c w) Y
  rw [he] at hh
  exact hh

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3di_response_rank_transport
#print axioms LocalStar.Rootless.p3di_eval_rank_actual
#print axioms LocalStar.Rootless.p3di_profile_from_eval
#print axioms LocalStar.Rootless.p3di_profile_rank_actual
#print axioms LocalStar.Rootless.p3di_profile_residual_rank_actual
