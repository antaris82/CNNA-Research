import Phase3_0100.GlobalCommutant
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252C_ReflectionInjectivity

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "sc" => omegaHaarCompletion_scale
local notation "EV" => r181ResponseEval

structure P3jrIndex (b : TreeN) where
  head : Child (r248Arity b)
  tail : R248Word b

def p3jrEta (p : N) (a : OmegaHaarAnchorIndex) (j : P3jrIndex a.b) : H p :=
  p3cxEtaAt p a (j.head::j.tail)

def p3jrRank (a : OmegaHaarAnchorIndex) (j : P3jrIndex a.b) : R181ResponseExpr :=
  p3kAncestorRankExpr a.root a.b j.head j.tail

def p3jrKappa (a : OmegaHaarAnchorIndex) (j : P3jrIndex a.b) : TreeR QStar :=
  r249CK a.b (j.head::j.tail)

def p3jrDyad (p : N) (x y v : H p) : H p := sc p (ip p y v) x

theorem p3jr_rank_eval (p : N) (a : OmegaHaarAnchorIndex) (j : P3jrIndex a.b) (v : H p) :
    EV p (p3jrRank a j) v = sc p (p3jrKappa a j * ip p (p3jrEta p a j) v) (p3jrEta p a j) :=
  p3cx_eta_at_rank_actual p a j.head j.tail v

theorem p3jr_rank_normalized (p : N) (a : OmegaHaarAnchorIndex) (j : P3jrIndex a.b) :
    p3jrKappa a j * ip p (p3jrEta p a j) (p3jrEta p a j) = 𝟙 :=
  p3cx_eta_at_rank_normalized p a j.head j.tail

def p3jrLink (p : N) (a d : OmegaHaarAnchorIndex) (i : P3jrIndex a.b) (j : P3jrIndex d.b)
    (q : QStar) : R181ResponseExpr :=
  let x := p3jrEta p a i
  let y := p3jrEta p d j
  .scale ((ip p x x * ip p y y) * TreeR.ofQ (inv q)) (.product (p3jrRank a i) (p3jrRank d j))

theorem p3jr_link_eval (p : N) (a d : OmegaHaarAnchorIndex) (i : P3jrIndex a.b) (j : P3jrIndex d.b)
    (q : QStar) (hq : q ≠ 𝟘) (he : ip p (p3jrEta p a i) (p3jrEta p d j) = TreeR.ofQ q) (v : H p) :
    EV p (p3jrLink p a d i j q) v = p3jrDyad p (p3jrEta p a i) (p3jrEta p d j) v := by
  let x := p3jrEta p a i
  let y := p3jrEta p d j
  let r := ip p x x
  let s := ip p y y
  let A := p3jrKappa a i
  let B := p3jrKappa d j
  let t := ip p y v
  let f := TreeR.ofQ (inv q)
  let g := TreeR.ofQ q
  change sc p (r*s*f) (EV p (p3jrRank a i) (EV p (p3jrRank d j) v)) = sc p t x
  rw [p3jr_rank_eval p d j v,p3jr_rank_eval p a i,omegaHaarCompletion_pair_scale_right,
    he,omegaHaarCompletion_scale_mul]
  change sc p ((r*s*f)*(A*((B*t)*g))) x = _
  apply congrArg (fun z => sc p z x)
  have hA : A*r = 𝟙 := p3jr_rank_normalized p a i
  have hB : B*s = 𝟙 := p3jr_rank_normalized p d j
  have hfg : f*g = 𝟙 := by
    change TreeR.ofQ (inv q) * TreeR.ofQ q = 𝟙
    rw [← TreeR.ofQ_mul,inv_mul_cancel' hq,TreeR.ofQ_one]
  have hAB : (r*s)*(A*B) = 𝟙 := by
    rw [mul_mul_mul_comm,mul_comm r A,mul_comm s B,hA,hB,one_mul]
  calc
    _ = ((r*s*f)*((A*B)*g))*t := by
      rw [← mul_assoc A (B*t) g,← mul_assoc A B t,mul_right_comm (A*B) t g,
        ← mul_assoc (r*s*f) ((A*B)*g) t]
    _ = _ := by rw [mul_mul_mul_comm (r*s) f (A*B) g,hAB,hfg,one_mul,one_mul]

theorem p3jr_compose_dyad (p : N) (X Y : R181ResponseExpr) (x y z : H p)
    (hX : ∀ v, EV p X v = p3jrDyad p x y v)
    (hY : ∀ v, EV p Y v = p3jrDyad p y z v)
    (k : TreeR QStar) (hk : k * ip p y y = 𝟙) (v : H p) :
    EV p (.scale k (.product X Y)) v = p3jrDyad p x z v := by
  change sc p k (EV p X (EV p Y v)) = _
  rw [hY,hX]
  unfold p3jrDyad
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_scale_mul,
    ← mul_assoc k (ip p z v) (ip p y y),mul_right_comm k (ip p z v) (ip p y y),hk,one_mul]

theorem p3jr_star_dyad (p : N) (X : R181ResponseExpr) (x y : H p)
    (hX : ∀ v, EV p X v = p3jrDyad p x y v) (v : H p) :
    EV p (r181ResponseStar X) v = p3jrDyad p y x v := by
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [← r181ResponseStar_pair,hX]
  unfold p3jrDyad
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,mul_comm,omegaHaarCompletion_pair_comm p y w]

def p3jrRoot (b : TreeN) : P3jrIndex b := ⟨r252CFirst b,[]⟩

def p3jrFromRoot (p : N) (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) :
    R248Word a.b → R181ResponseExpr
  | [] => p3jrLink p a a ⟨c,[]⟩ (p3jrRoot a.b) (r249Amplitude a.b c (r252CFirst a.b).idx)
  | d::w => .scale (p3jrKappa a ⟨d,w⟩) (.product
      (p3jrLink p a a ⟨c,d::w⟩ ⟨d,w⟩ (inv (r249P a.b)*r249NormSq a.b (Word.depth (d::w))))
      (p3jrFromRoot p a d w))
termination_by w => w

theorem p3jr_from_root_eval (p : N) (a : OmegaHaarAnchorIndex)
    (c : Child (r248Arity a.b)) (w : R248Word a.b) (v : H p) :
    EV p (p3jrFromRoot p a c w) v = p3jrDyad p (p3jrEta p a ⟨c,w⟩) (p3jrEta p a (p3jrRoot a.b)) v := by
  induction w generalizing c v with
  | nil =>
    rw [p3jrFromRoot]
    apply p3jr_link_eval
    · intro he
      apply p3cw_eta_root_overlap a.root a.b c (r252CFirst a.b)
      rw [p3cw_eta_root_pair,he,TreeR.ofQ_zero]
    · unfold p3jrEta p3jrRoot
      rw [p3cx_eta_at_pair,p3cw_eta_root_pair]
  | cons d w ih =>
    rw [p3jrFromRoot]
    apply p3jr_compose_dyad p _ _ (p3jrEta p a ⟨c,d::w⟩) (p3jrEta p a ⟨d,w⟩) (p3jrEta p a (p3jrRoot a.b))
    · intro y
      apply p3jr_link_eval
      · intro he
        apply p3cw_eta_parent_overlap a.root a.b c d w
        rw [p3cw_eta_parent_pair,he,TreeR.ofQ_zero]
      · unfold p3jrEta
        rw [p3cx_eta_at_pair,p3cw_eta_parent_pair]
    · exact ih d
    · exact p3jr_rank_normalized p a ⟨d,w⟩

def p3jrFiniteDyad (p : N) (a : OmegaHaarAnchorIndex) (i j : P3jrIndex a.b) : R181ResponseExpr :=
  .product (p3jrFromRoot p a i.head i.tail) (r181ResponseStar (p3jrFromRoot p a j.head j.tail))

theorem p3jr_all_chart_dyads (p : N) (a : OmegaHaarAnchorIndex) (i j : P3jrIndex a.b) (v : H p) :
    EV p (p3jrFiniteDyad p a i j) v = p3jrDyad p (p3jrEta p a i) (p3jrEta p a j) v := by
  change EV p (p3jrFromRoot p a i.head i.tail) (EV p (r181ResponseStar (p3jrFromRoot p a j.head j.tail)) v) = _
  rw [p3jr_star_dyad p _ _ _ (p3jr_from_root_eval _ _ _ _) v,p3jr_from_root_eval]
  unfold p3jrDyad
  rw [omegaHaarCompletion_pair_scale_right]
  have he : ip p (p3jrEta p a (p3jrRoot a.b)) (p3jrEta p a (p3jrRoot a.b)) = 𝟙 :=
    p3cx_eta_at_root_unit p a (r252CFirst a.b)
  rw [he,mul_one]

theorem p3jr_root_rank_unit (p : N) (a : OmegaHaarAnchorIndex) (v : H p) :
    EV p (p3jrRank a (p3jrRoot a.b)) v =
      p3jrDyad p (p3jrEta p a (p3jrRoot a.b)) (p3jrEta p a (p3jrRoot a.b)) v := by
  let j := p3jrRoot a.b
  have hn := p3jr_rank_normalized p a j
  have hu : ip p (p3jrEta p a j) (p3jrEta p a j) = 𝟙 := p3cx_eta_at_root_unit p a (r252CFirst a.b)
  rw [hu,mul_one] at hn
  change EV p (p3jrRank a j) v = p3jrDyad p (p3jrEta p a j) (p3jrEta p a j) v
  rw [p3jr_rank_eval,hn,one_mul]
  rfl

theorem p3jr_orbit_dyad (p : N) (a : OmegaHaarAnchorIndex) (X Y : R181ResponseExpr) (v : H p) :
    let j := p3jrRoot a.b
    let x := p3jrEta p a j
    EV p (.product X (.product (p3jrRank a j) (r181ResponseStar Y))) v =
      p3jrDyad p (EV p X x) (EV p Y x) v := by
  let j := p3jrRoot a.b
  let x := p3jrEta p a j
  change EV p X (EV p (p3jrRank a j) (EV p (r181ResponseStar Y) v)) = _
  rw [p3jr_root_rank_unit]
  unfold p3jrDyad
  rw [r181ResponseEval_scale,← r181ResponseStar_pair]

theorem p3jr_global_orbit_total (p : N) (a : OmegaHaarAnchorIndex) (v : H p)
    (hv : ∀ X : R181ResponseExpr, ip p v (EV p X (p3jrEta p a (p3jrRoot a.b))) = 𝟘) : v = omegaHaarCompletion_zero p := by
  let seed := p3jrEta p a (p3jrRoot a.b)
  have he : ip p seed seed = 𝟙 := p3cx_eta_at_root_unit p a (r252CFirst a.b)
  have hs : omegaHaarCompletion_reminimize p a seed = seed :=
    p3cx_eta_at_fixed p a _
  apply r186AllProjectors_zero p v
  intro d
  obtain ⟨s,has,hds⟩ := omegaHaarAnchorLE_common a d
  have hseed : omegaHaarCompletion_reminimize p s seed = seed := by
    calc
      _ = omegaHaarCompletion_reminimize p s (omegaHaarCompletion_reminimize p a seed) :=
        congrArg _ hs.symm
      _ = _ := (omegaHaarCompletion_reminimize_nested_up p a s has seed).trans hs
  have hz (i : P3jrIndex s.b) : ip p v (p3jrEta p s i) = 𝟘 := by
    let k := ip p v (p3jrEta p s i)
    let w := sc p k seed
    have hw : omegaHaarCompletion_reminimize p s w = w := by
      unfold w
      rw [omegaHaarCompletion_reminimize_scale,hseed]
    have hzero : w = omegaHaarCompletion_zero p := by
      apply p3cx_eta_at_total p s w hw
      intro c u
      have hh := hv (p3jrFiniteDyad p s i ⟨c,u⟩)
      change ip p v (EV p (p3jrFiniteDyad p s i ⟨c,u⟩) seed) = 𝟘 at hh
      rw [p3jr_all_chart_dyads] at hh
      unfold p3jrDyad at hh
      rw [omegaHaarCompletion_pair_scale_right] at hh
      change ip p (p3jrEta p s ⟨c,u⟩) seed * k = 𝟘 at hh
      change ip p (sc p k seed) (p3jrEta p s ⟨c,u⟩) = 𝟘
      rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_comm _ seed,
        mul_comm k,hh]
    have hk := congrArg (ip p seed) hzero
    change ip p seed (sc p k seed) = ip p seed (omegaHaarCompletion_zero p) at hk
    rw [omegaHaarCompletion_pair_scale_right,he,mul_one,omegaHaarCompletion_pair_zero_right] at hk
    exact hk
  let w := omegaHaarCompletion_reminimize p s v
  have hzero : w = omegaHaarCompletion_zero p := by
    apply p3cx_eta_at_total p s w (omegaHaarCompletion_reminimize_idem _ _ _)
    intro c u
    unfold w
    rw [omegaHaarCompletion_reminimize_selfAdjoint,p3cx_eta_at_fixed]
    exact hz ⟨c,u⟩
  rw [← omegaHaarCompletion_reminimize_nested_down p d s hds v]
  change omegaHaarCompletion_reminimize p d w = _
  rw [hzero,omegaHaarCompletion_reminimize_zero]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3jr_rank_eval
#print axioms LocalStar.Rootless.p3jr_rank_normalized
#print axioms LocalStar.Rootless.p3jr_link_eval
#print axioms LocalStar.Rootless.p3jr_compose_dyad
#print axioms LocalStar.Rootless.p3jr_star_dyad
#print axioms LocalStar.Rootless.p3jr_from_root_eval
#print axioms LocalStar.Rootless.p3jr_all_chart_dyads
#print axioms LocalStar.Rootless.p3jr_root_rank_unit
#print axioms LocalStar.Rootless.p3jr_orbit_dyad
#print axioms LocalStar.Rootless.p3jr_global_orbit_total
