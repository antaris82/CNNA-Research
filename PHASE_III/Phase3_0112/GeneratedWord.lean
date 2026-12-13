import Phase3_0112.ResidualProjectors

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "ev" => r181ResponseEval g

def p3djGeneratedReflectionExpr (X : R181ResponseExpr) : R181ResponseExpr :=
  .sum (.scale omegaRealTwo X) (.scale (-𝟙) .unit)

theorem p3dj_generated_reflection_eval (X : R181ResponseExpr) (u : H) :
    ev (p3djGeneratedReflectionExpr X) u = r165ProjectorReflection g (ev X) u := by
  change omegaHaarCompletion_add g (omegaHaarCompletion_scale g omegaRealTwo (ev X u))
    (omegaHaarCompletion_scale g (-𝟙) u) = _
  rw [r184Scale_minusOne] <;> rfl

theorem p3dj_generated_reflection_pair (X : R181ResponseExpr)
    (hs : R165SelfAdjoint g (ev X)) (hi : ∀ u : H, ev X (ev X u) = ev X u) (u v : H) :
    B (ev (p3djGeneratedReflectionExpr X) u) (ev (p3djGeneratedReflectionExpr X) v) = B u v := by
  rw [p3dj_generated_reflection_eval g X u,p3dj_generated_reflection_eval g X v]
  have h := r177Reflection_selfAdjoint g (ev X) hs
  rw [h u (r165ProjectorReflection g (ev X) v),r177Reflection_involution g (ev X) hs hi v]

theorem p3dj_product_pair (X Y : R181ResponseExpr)
    (hx : ∀ u v : H, B (ev X u) (ev X v) = B u v)
    (hy : ∀ u v : H, B (ev Y u) (ev Y v) = B u v) (u v : H) :
    B (ev (.product X Y) u) (ev (.product X Y) v) = B u v := by
  change B (ev X (ev Y u)) (ev X (ev Y v)) = _
  rw [hx,hy]

def p3djGeneratedEchoExpr (X Y : R181ResponseExpr) : R181ResponseExpr :=
  let Z := R181ResponseExpr.product (p3djGeneratedReflectionExpr X) (p3djGeneratedReflectionExpr Y)
  .product Z Z

theorem p3dj_generated_echo_pair (X Y : R181ResponseExpr)
    (hx : R165SelfAdjoint g (ev X)) (ix : ∀ u : H, ev X (ev X u) = ev X u)
    (hy : R165SelfAdjoint g (ev Y)) (iy : ∀ u : H, ev Y (ev Y u) = ev Y u) (u v : H) :
    B (ev (p3djGeneratedEchoExpr X Y) u) (ev (p3djGeneratedEchoExpr X Y) v) = B u v := by
  let Z := R181ResponseExpr.product (p3djGeneratedReflectionExpr X) (p3djGeneratedReflectionExpr Y)
  have hz : ∀ a b : H, B (ev Z a) (ev Z b) = B a b :=
    p3dj_product_pair g _ _ (p3dj_generated_reflection_pair g X hx ix)
      (p3dj_generated_reflection_pair g Y hy iy)
  exact p3dj_product_pair g Z Z hz hz u v

def p3djGeneratedCommutatorExpr (A D M : R181ResponseExpr) : R181ResponseExpr :=
  .product (p3djGeneratedEchoExpr M A)
    (.product (p3djGeneratedEchoExpr M D)
      (.product (p3djGeneratedEchoExpr A M) (p3djGeneratedEchoExpr D M)))

theorem p3dj_generated_commutator_pair (A D M : R181ResponseExpr)
    (ha : R165SelfAdjoint g (ev A)) (ia : ∀ u : H, ev A (ev A u) = ev A u)
    (hd : R165SelfAdjoint g (ev D)) (id₀ : ∀ u : H, ev D (ev D u) = ev D u)
    (hm : R165SelfAdjoint g (ev M)) (im : ∀ u : H, ev M (ev M u) = ev M u) (u v : H) :
    B (ev (p3djGeneratedCommutatorExpr A D M) u)
      (ev (p3djGeneratedCommutatorExpr A D M) v) = B u v :=
  p3dj_product_pair g _ _ (p3dj_generated_echo_pair g M A hm im ha ia)
    (p3dj_product_pair g _ _ (p3dj_generated_echo_pair g M D hm im hd id₀)
      (p3dj_product_pair g _ _ (p3dj_generated_echo_pair g A M ha ia hm im)
        (p3dj_generated_echo_pair g D M hd id₀ hm im))) u v

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3djGeneratedReflectionExpr
#print axioms LocalStar.Rootless.p3dj_generated_reflection_eval
#print axioms LocalStar.Rootless.p3dj_generated_reflection_pair
#print axioms LocalStar.Rootless.p3dj_product_pair
#print axioms LocalStar.Rootless.p3djGeneratedEchoExpr
#print axioms LocalStar.Rootless.p3dj_generated_echo_pair
#print axioms LocalStar.Rootless.p3djGeneratedCommutatorExpr
#print axioms LocalStar.Rootless.p3dj_generated_commutator_pair
