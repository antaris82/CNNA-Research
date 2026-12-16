import Algebra
import Phase3_0172.GenesisLateralNormObstruction

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => r181ResponseEval
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale

theorem cl104_binary_lateral_gap (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (r : Bool) (T : R181ResponseExpr) :
    ∃ (x y : H p) (a : TreeR QStar),
      B p x x = 𝟙 ∧ B p y y = 𝟙 ∧ ffLateralLimit p g r x = y ∧
        E p T x = S p a x ∧ B p y (D p (ffLateralLimit p g r x) (E p T x)) = 𝟙 := by
  obtain ⟨z,h,hn,w,b,c,d,hd⟩ := g
  change b = o at hg
  subst b
  let v : N := OmegaNode.side z h hn w
  let g : FFLateralSite := ⟨z,h,hn,w,o,c,d,hd⟩
  let k := ffRayBound T
  have hk : TreeN.PathLE (ffRayBound T) k := TreeN.le_refl k
  have gap (e : Child (r248Arity o))
      (hs : ffLateralLimit p g r (ffBufferMode p v o (ffBufferWord o e k)) =
        ffBufferMode p v o (ffBufferWord o e (s k))) :
      ∃ (x y : H p) (a : TreeR QStar),
        B p x x = 𝟙 ∧ B p y y = 𝟙 ∧ ffLateralLimit p g r x = y ∧
          E p T x = S p a x ∧ B p y (D p (ffLateralLimit p g r x) (E p T x)) = 𝟙 := by
    obtain ⟨a,ha⟩ := ff_ray_expr_eventual_scalar p z h hn w e T k hk
    let x := ffBufferMode p v o (ffBufferWord o e k)
    let y := ffBufferMode p v o (ffBufferWord o e (s k))
    have hg := ff_buffer_arm_gram p v o e
    have he : E p T x = S p a x := ha k hk
    refine ⟨x,y,a,hg.1 k,hg.1 (s k),hs,he,?_⟩
    rw [hs,he,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      hg.1 (s k),hg.2 (s k) k (Ne.symm (TreeN.ne_of_lt (TreeN.lt_succ_self k))),mul_zero,neg_zero,add_zero]
  cases r
  · exact gap c (ff_lateral_limit_arrows p g k).2.1
  · exact gap d (ff_lateral_limit_arrows p g k).2.2.2.2.2

theorem cl104_binary_lateral_not_cut_expr (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (r : Bool) (T : R181ResponseExpr) :
    ffLateralLimit p g r ≠ E p T := by
  intro h
  obtain ⟨x,y,_,_,_,_,_,he⟩ := cl104_binary_lateral_gap p g hg r T
  rw [h, (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
    omegaHaarCompletion_pair_zero_right] at he
  exact TreeR.zero_ne_one he

theorem cl104_binary_lateral_not_primitive_word (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (r : Bool) (w : List OmegaHaarAnchorIndex) :
    ffLateralLimit p g r ≠ p3psWord p w := by
  intro h
  apply cl104_binary_lateral_not_cut_expr p g hg r (p3dkPrimitiveWordExpr (p3dnReverseWord w))
  funext x
  exact (congrFun h x).trans (p3ps_word_existing p w x)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cl104_binary_lateral_gap
#print axioms LocalStar.Rootless.cl104_binary_lateral_not_cut_expr
#print axioms LocalStar.Rootless.cl104_binary_lateral_not_primitive_word
