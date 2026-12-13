import Phase3_0112.GeneratedWord

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "S" => omegaHaarCompletion_scale g
local notation "ev" => r181ResponseEval g

theorem p3dk_rank_reflection_read (X : R181ResponseExpr) (x : H) (k : TreeR QStar)
    (hx : ∀ y, ev X y = S (k * B x y) x) (u v : H) :
    B v (ev (p3djGeneratedReflectionExpr X) u) =
      (omegaRealTwo * (k * B x u)) * B v x + -(B v u) := by
  rw [p3dj_generated_reflection_eval]
  unfold r165ProjectorReflection
  rw [hx,omegaHaarCompletion_scale_mul,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right]

def p3dkTripleRead (a b m u : H) : TreeR QStar × TreeR QStar × TreeR QStar :=
  (B a u,B b u,B m u)

def p3dkTripleReflectionRead (a b m x : H) (k z : TreeR QStar)
    (v : TreeR QStar × TreeR QStar × TreeR QStar) : TreeR QStar × TreeR QStar × TreeR QStar :=
  ((omegaRealTwo * (k*z))*B a x + -v.1,
   (omegaRealTwo * (k*z))*B b x + -v.2.1,
   (omegaRealTwo * (k*z))*B m x + -v.2.2)

theorem p3dk_triple_reflection_read (X : R181ResponseExpr) (a b m x : H) (k : TreeR QStar)
    (hx : ∀ y, ev X y = S (k * B x y) x) (u : H) :
    p3dkTripleRead g a b m (ev (p3djGeneratedReflectionExpr X) u) =
      p3dkTripleReflectionRead g a b m x k (B x u) (p3dkTripleRead g a b m u) := by
  unfold p3dkTripleRead p3dkTripleReflectionRead
  rw [p3dk_rank_reflection_read g X x k hx u a,p3dk_rank_reflection_read g X x k hx u b,
    p3dk_rank_reflection_read g X x k hx u m]

theorem p3dk_triple_read_A (X : R181ResponseExpr) (a b m : H) (k : TreeR QStar)
    (hx : ∀ y, ev X y = S (k * B a y) a) (u : H) :
    p3dkTripleRead g a b m (ev (p3djGeneratedReflectionExpr X) u) =
      p3dkTripleReflectionRead g a b m a k (p3dkTripleRead g a b m u).1 (p3dkTripleRead g a b m u) :=
  p3dk_triple_reflection_read g X a b m a k hx u

theorem p3dk_triple_read_B (X : R181ResponseExpr) (a b m : H) (k : TreeR QStar)
    (hx : ∀ y, ev X y = S (k * B b y) b) (u : H) :
    p3dkTripleRead g a b m (ev (p3djGeneratedReflectionExpr X) u) =
      p3dkTripleReflectionRead g a b m b k (p3dkTripleRead g a b m u).2.1 (p3dkTripleRead g a b m u) :=
  p3dk_triple_reflection_read g X a b m b k hx u

theorem p3dk_triple_read_M (X : R181ResponseExpr) (a b m : H) (k : TreeR QStar)
    (hx : ∀ y, ev X y = S (k * B m y) m) (u : H) :
    p3dkTripleRead g a b m (ev (p3djGeneratedReflectionExpr X) u) =
      p3dkTripleReflectionRead g a b m m k (p3dkTripleRead g a b m u).2.2 (p3dkTripleRead g a b m u) :=
  p3dk_triple_reflection_read g X a b m m k hx u


def p3dkReadEcho {T : Type} (f r : T → T) (v : T) : T := f (r (f (r v)))

theorem p3dk_read_echo {T : Type} (read : H → T) (f r : T → T) (X Y : R181ResponseExpr)
    (hx : ∀ u, read (ev (p3djGeneratedReflectionExpr X) u) = f (read u))
    (hy : ∀ u, read (ev (p3djGeneratedReflectionExpr Y) u) = r (read u)) (u : H) :
    read (ev (p3djGeneratedEchoExpr X Y) u) = p3dkReadEcho f r (read u) := by
  change read (ev (p3djGeneratedReflectionExpr X) (ev (p3djGeneratedReflectionExpr Y)
    (ev (p3djGeneratedReflectionExpr X) (ev (p3djGeneratedReflectionExpr Y) u)))) = _
  unfold p3dkReadEcho
  rw [hx,hy,hx,hy]

theorem p3dk_read_commutator {T : Type} (read : H → T) (f r t : T → T) (A D M : R181ResponseExpr)
    (ha : ∀ u, read (ev (p3djGeneratedReflectionExpr A) u) = f (read u))
    (hd : ∀ u, read (ev (p3djGeneratedReflectionExpr D) u) = r (read u))
    (hm : ∀ u, read (ev (p3djGeneratedReflectionExpr M) u) = t (read u)) (u : H) :
    read (ev (p3djGeneratedCommutatorExpr A D M) u) =
      p3dkReadEcho t f (p3dkReadEcho t r (p3dkReadEcho f t (p3dkReadEcho r t (read u)))) := by
  change read (ev (p3djGeneratedEchoExpr M A) (ev (p3djGeneratedEchoExpr M D)
    (ev (p3djGeneratedEchoExpr A M) (ev (p3djGeneratedEchoExpr D M) u)))) = _
  rw [p3dk_read_echo g read t f M A hm ha,p3dk_read_echo g read t r M D hm hd,
    p3dk_read_echo g read f t A M ha hm,p3dk_read_echo g read r t D M hd hm]

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dk_rank_reflection_read
#print axioms LocalStar.Rootless.p3dkTripleRead
#print axioms LocalStar.Rootless.p3dkTripleReflectionRead
#print axioms LocalStar.Rootless.p3dk_triple_reflection_read
#print axioms LocalStar.Rootless.p3dk_triple_read_A
#print axioms LocalStar.Rootless.p3dk_triple_read_B
#print axioms LocalStar.Rootless.p3dk_triple_read_M
#print axioms LocalStar.Rootless.p3dkReadEcho
#print axioms LocalStar.Rootless.p3dk_read_echo
#print axioms LocalStar.Rootless.p3dk_read_commutator
