import Phase3_0212.CL107Window
-- CL-107 (claim 107026bc2db34afa9a0fa4fce3b7dd2f): accepted candidate file candidates/CL-107/107026bc2db34afa9a0fa4fce3b7dd2f/CL107Actual.lean, body verbatim; integrated as native module Phase3_0212.CL107Actual; import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "F" => TreeR QStar
local notation "Z" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "T" => omegaRealTwo

def c107Chart (p : N) (v x : H p) (b : F) (z : Z) : H p :=
    A p (S p (b*z.1) v) (S p z.2 x)

def c107WordCoord (sign l b : F) : Z :=
    (sign*(𝟙 + -(T*l)), sign*(T*b))

def c107Iter {α : Type} (f : α → α) : TreeN → α → α
    | [], x => x
    | UnitChild.only :: n, x => f (c107Iter f n x)

theorem c107_parity_unit {α : Type} (L : List α) :
    (ewWordParity L)*(ewWordParity L) = 𝟙 := by
    induction L with
    | nil => exact mul_one _
    | cons h L ih =>
      change (-ewWordParity L)*(-ewWordParity L) = 𝟙
      rw [neg_mul_neg,ih]

theorem c107_coord_unit (e l b : F) (he : e*e = 𝟙) (hb : b*b = l + -(l*l)) :
    r173RotationUnit (c107WordCoord e l b) := by
    change (e*(𝟙 + -(T*l)))*(e*(𝟙 + -(T*l))) + (e*(T*b))*(e*(T*b)) = 𝟙
    rw [mul_mul_mul_comm e (𝟙 + -(T*l)) e (𝟙 + -(T*l)),
      mul_mul_mul_comm e (T*b) e (T*b),he,one_mul,one_mul,mul_mul_mul_comm T b T b,hb]
    let x := PE.var TreeN.zero
    let t := PE.one+PE.one
    have hc : polyCheck ((PE.one + -(t*x))*(PE.one + -(t*x)) + (t*t)*(x + -(x*x))) PE.one = true := by
      decide +kernel
    exact polyCheck_sound (ρ := lookup [l]) hc

theorem c107_word_action (p : N) (cuts : List OmegaHaarAnchorIndex) (v x : H p)
    (e l b : F) (z : Z) (hb : b*b = l + -(l*l))
    (hv : p3psWord p cuts v = S p e (A p (S p (𝟙 + -(T*l)) v) (S p T x)))
    (hx : p3psWord p cuts x = S p e (A p (S p (-(T*(l + -(l*l)))) v) (S p (𝟙 + -(T*l)) x))) :
    p3psWord p cuts (c107Chart p v x b z) = c107Chart p v x b (M (c107WordCoord e l b) z) := by
    unfold c107Chart
    rw [p3ps_word_existing,r181ResponseEval_add,r181ResponseEval_scale,r181ResponseEval_scale,
      ← p3ps_word_existing p cuts v,← p3ps_word_existing p cuts x,hv,hx,← hb]
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
    let s := PE.var TreeN.zero
    let q := PE.var TreeN.one
    let d := PE.var TreeN.two
    let a := PE.var (TreeN.succ TreeN.two)
    let c := PE.var (TreeN.succ (TreeN.succ TreeN.two))
    let i := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
    let j := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))
    let t := PE.one+PE.one
    have hc : polyCheck
      ((d*a)*(s*(q*i+t*j))+c*(s*((-(t*(d*d)))*i+q*j)))
      ((d*((s*q)*a + -((s*(t*d))*c)))*i + ((s*(t*d))*a+(s*q)*c)*j) = true := by
        decide +kernel
    exact polyCheck_sound (ρ := lookup [e,𝟙 + -(T*l),b,z.1,z.2,E p y v,E p y x]) hc

theorem c107_iter_action (p : N) (cuts : List OmegaHaarAnchorIndex) (v x : H p)
    (e l b : F) (z : Z) (n : TreeN) (hb : b*b = l + -(l*l))
    (hv : p3psWord p cuts v = S p e (A p (S p (𝟙 + -(T*l)) v) (S p T x)))
    (hx : p3psWord p cuts x = S p e (A p (S p (-(T*(l + -(l*l)))) v) (S p (𝟙 + -(T*l)) x))) :
    c107Iter (p3psWord p cuts) n (c107Chart p v x b z) =
      c107Chart p v x b (M (r240Powers (c107WordCoord e l b) n) z) := by
    induction n with
    | nil =>
      change c107Chart p v x b z = c107Chart p v x b (M r173RotationOne z)
      rw [r173Rotation_mul_comm r173RotationOne,r173Rotation_mul_one]
    | cons u n ih =>
      cases u
      change p3psWord p cuts (c107Iter (p3psWord p cuts) n (c107Chart p v x b z)) =
        c107Chart p v x b (M (M (c107WordCoord e l b) (r240Powers (c107WordCoord e l b) n)) z)
      rw [ih,c107_word_action p cuts v x e l b _ hb hv hx,r173Rotation_mul_assoc]

def c107SiblingLambda (k : TreeN) (L : List (Child (r248Arity k))) (mode : Bool) : F :=
    if mode then ofQ (inv (r249P k)*inv (r249P k)) else
      ofQ (((inv (r249P k)*inv (r249P k))*inv (r249P k)) *
        (r249P k + -natCast (K := QStar) (Word.depth L)))

theorem c107_actual_word (p : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hn : NodupL L) (f : Child (r248Arity k) → QStar) (mode : Bool)
    (hc : mode = true → sumL L f = 𝟘) (b : F) (z : Z) (n : TreeN)
    (hb : b*b = c107SiblingLambda k L mode + -(c107SiblingLambda k L mode*c107SiblingLambda k L mode)) :
    let l := c107SiblingLambda k L mode
    let q := r249Base p k
    let v := ffMCSiblingChart p k L (if mode then f else fun _ => 𝟙)
    let x := omegaHaarCompletion_residual p q (ffMCSiblingSum p k L v)
    let cs := L.map (ffMCSibCut p k)
    let e := ewWordParity cs
    let u := c107WordCoord e l b
    r173RotationUnit u ∧
      c107Iter (p3psWord p (cs ++ [q])) n (c107Chart p v x b z) =
        c107Chart p v x b (M (r240Powers u n) z) := by
    dsimp only
    refine ⟨c107_coord_unit _ _ _ (c107_parity_unit _) hb,?_⟩
    have h := ff_ew_sibling_actual_list p k L hn f mode hc
    exact c107_iter_action p _ _ _ _ _ b z n hb h.2.2.1 h.2.2.2

theorem c107_parity_cancels (e lc lk bc bk : F) (he : e*e = 𝟙) :
    c106Cross (c107WordCoord e lc bc) (c107WordCoord e lk bk) =
      c106Cross (c107WordCoord 𝟙 lc bc) (c107WordCoord 𝟙 lk bk) := by
    have hu : r173RotationUnit ((e,𝟘) : Z) := (c106_scalar_norm e).trans he
    have hs (l b : F) : M ((e,𝟘) : Z) (c107WordCoord 𝟙 l b) = c107WordCoord e l b := by
      unfold c107WordCoord
      apply Prod.ext
      · change e*(𝟙*(𝟙+ -(T*l))) + -(𝟘*(𝟙*(T*b))) = _
        rw [one_mul,zero_mul,neg_zero,add_zero]
      · change 𝟘*(𝟙*(𝟙+ -(T*l))) + e*(𝟙*(T*b)) = _
        rw [zero_mul,zero_add,one_mul]
    rw [← hs lc bc,← hs lk bk,c106_cross_common_unit _ _ _ hu]

theorem c107_chart_energy (p : N) (v x : H p) (b : F) (z : Z)
    (hvx : E p v x = 𝟘) (hx : E p x x = (b*b)*E p v v) :
    E p (c107Chart p v x b z) (c107Chart p v x b z) = ((b*b)*E p v v)*D z := by
    have hxv : E p x v = 𝟘 := by
      rw [omegaHaarCompletion_pair_comm p x v,hvx]
    unfold c107Chart
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hvx,hxv,hx,mul_zero,
      add_zero,zero_add]
    let a := PE.var TreeN.zero
    let x := PE.var TreeN.one
    let y := PE.var TreeN.two
    let c := PE.var (TreeN.succ TreeN.two)
    have hc : polyCheck
      ((a*x)*((a*x)*c)+y*(y*((a*a)*c))) (((a*a)*c)*(x*x+y*y)) = true := by
      decide +kernel
    exact polyCheck_sound (ρ := lookup [b,z.1,z.2,E p v v]) hc

end LocalStar.Rootless

#print axioms LocalStar.Rootless.c107_parity_unit
#print axioms LocalStar.Rootless.c107_coord_unit
#print axioms LocalStar.Rootless.c107_word_action
#print axioms LocalStar.Rootless.c107_iter_action
#print axioms LocalStar.Rootless.c107_actual_word
#print axioms LocalStar.Rootless.c107_parity_cancels
#print axioms LocalStar.Rootless.c107_chart_energy
