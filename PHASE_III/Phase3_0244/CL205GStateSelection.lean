import Phase3_0244.CL205EscapeCharacter
import Phase3_0112.ResidualCells
import Phase3_0122.SideLayerModulus

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "I" => OmegaHaarAnchorIndex
local notation "K" => TreeR QStar
local notation "A" => R181ResponseAlgebra
local notation "C" => r181AlgebraClass
local notation "M" => r181AlgebraMul
local notation "S" => r181AlgebraStar
local notation "L" => r181AlgebraScale
local notation "D" => r181AlgebraAdd
local notation "U" => r181AlgebraOne
local notation "O" => r181AlgebraZero
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => R181ResponseExpr
local notation "E" => r181ResponseEval
local notation "T" => omegaHaarCompletion_scale
local notation "J" => (fun t => OmegaHaarAnchorIndex.mk (OmegaNode.spine t) TreeN.zero)
local notation "Q" => (fun p a => r181AlgebraClass p (R181ResponseExpr.sector a))

theorem g_child_le (u : N) (b c : TreeN) (hc : TreeN.PathLT c (r248Arity b)) :
    OmegaHaarAnchorLE ⟨omegaStep TreeN.zero u c,b⟩ ⟨u,b⟩ :=
    ⟨TreeN.le_refl _, OmegaSelectedWordReach.next u OmegaSelectedWordReach.origin ⟨c,hc⟩⟩

private theorem g_spine_reach (s t : TreeZ) (b : TreeN) (hst : TreeZ.LE s t) :
    OmegaHaarAnchorLE (J t) ⟨.spine s,b⟩ := by
    have hh : ∀ k : TreeN, OmegaHaarAnchorLE (J (s + TreeZ.ofN k)) ⟨.spine s,b⟩ := by
        intro k
        induction k with
        | nil =>
            rw [show ([] : TreeN) = TreeN.zero from rfl, TreeZ.ofN_zero, add_zero]
            exact ⟨TreeN.zero_le _, OmegaSelectedWordReach.origin⟩
        | cons d k ih =>
            cases d
            change OmegaHaarAnchorLE (J (s + TreeZ.ofN (TreeN.succ k))) _
            rw [← TreeN.add_one, TreeZ.ofN_add, TreeZ.ofN_one, ← add_assoc]
            exact omegaHaarAnchorLE_trans _ _ _
                (g_child_le (.spine (s + TreeZ.ofN k)) TreeN.zero TreeN.zero (TreeN.zero_lt_succ _)) ih
    have he : s + TreeZ.ofN (t + -s).pos = t := by
        rw [← TreeZ.nonNeg_eq hst, ← add_assoc, add_comm s t, add_assoc, add_neg_cancel, add_zero]
    exact he ▸ hh (t + -s).pos

private theorem g_past (s t : TreeZ) (h : TreeZ.LE (s + TreeZ.oneZ) t) : ¬ TreeZ.LE t s := by
    intro ht
    have hs := TreeZ.add_le_add_left s (TreeZ.ofN_le_ofN (TreeN.zero_le TreeN.one))
    rw [TreeZ.ofN_zero, TreeZ.ofN_one, add_zero] at hs
    have he : s + (𝟙 : TreeZ) = s + 𝟘 := by
        rw [add_zero]
        exact TreeZ.le_antisymm (TreeZ.le_trans h ht) hs
    exact TreeZ.zero_ne_one (CRing.add_left_cancel he).symm

private theorem g_past_side (s t : TreeZ) (b c : TreeN) (hc : c ≠ TreeN.zero)
    (w : Word TreeN) (h : TreeZ.LE (s + TreeZ.oneZ) t) :
    R251EdgeDisjoint ⟨.side s c hc w,b⟩ (J t) := by
    intro e
    by_cases hb : omegaBase e.1 = s
    · right
      intro n hn
      obtain ⟨v,hv⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp
          (r251_edge_source_reach (J t) e n hn)
      change omegaDescend TreeN.zero (.spine t) (ArityEmbedding.wordOmega v) = e.1 at hv
      have hm := omegaBase_descend_mono (.spine t) (ArityEmbedding.wordOmega v)
      rw [hv,hb] at hm
      exact g_past s t h hm
    · exact Or.inl (fun n => p3dt_side_edge_omitted _ s c hc w rfl e hb n)

def gSpineValue : N → K
    | .spine _ => 𝟙
    | .side _ _ _ _ => 𝟘

def gSpineScalar : X → K
    | .unit => 𝟙
    | .sector a => gSpineValue a.root
    | .sum x y => gSpineScalar x + gSpineScalar y
    | .scale r x => r * gSpineScalar x
    | .product x y => gSpineScalar x * gSpineScalar y

local notation "σ" => gSpineScalar

private theorem g_common_height (s t : TreeZ) :
    ∃ r, TreeZ.LE s r ∧ TreeZ.LE t r := by
    cases TreeZ.le_total s t with
    | inl h => exact ⟨t,h,TreeZ.le_refl _⟩
    | inr h => exact ⟨s,TreeZ.le_refl _,h⟩

theorem g_spine_eventual (p : N) (x : X) :
    ∃ s : TreeZ, ∀ t, TreeZ.LE s t → ∀ u : H p, P p (J t) u = u → E p x u = T p (σ x) u := by
    induction x with
    | unit => exact ⟨TreeZ.zeroZ,fun _ _ u _ => (omegaHaarCompletion_scale_one p u).symm⟩
    | sector a =>
        obtain ⟨r,b⟩ := a
        cases r with
        | spine s =>
            refine ⟨s,fun t ht u hu => ?_⟩
            have he := omegaHaarCompletion_reminimize_nested_up p _ _ (g_spine_reach s t b ht) u
            rw [hu] at he
            exact he.trans (omegaHaarCompletion_scale_one p u).symm
        | side s c hc w =>
            refine ⟨s + TreeZ.oneZ,fun t ht u hu => ?_⟩
            have he := omegaHaarCompletion_reminimize_disjoint_zero p _ _ u (g_past_side s t b c hc w ht)
            rw [hu] at he
            exact he.trans (omegaHaarCompletion_scale_zero p u).symm
    | scale r x ih =>
        obtain ⟨s,hi⟩ := ih
        refine ⟨s,fun t ht u hu => ?_⟩
        change T p r (E p x u) = T p (r * σ x) u
        rw [hi t ht u hu,omegaHaarCompletion_scale_mul]
    | sum x y ix iy | product x y ix iy =>
        obtain ⟨a,ha⟩ := ix
        obtain ⟨b,hb⟩ := iy
        obtain ⟨s,hsa,hsb⟩ := g_common_height a b
        refine ⟨s,fun t ht u hu => ?_⟩
        have hx := ha t (TreeZ.le_trans hsa ht) u hu
        have hy := hb t (TreeZ.le_trans hsb ht) u hu
        first
        | change omegaHaarCompletion_add p (E p x u) (E p y u) = T p (σ x + σ y) u
          rw [hx,hy,omegaHaarCompletion_scale_add_scalar]
        | change E p x (E p y u) = T p (σ x * σ y) u
          rw [hy,r181ResponseEval_scale,hx,omegaHaarCompletion_scale_mul,mul_comm (σ y)]

theorem g_spine_respects_eval (p : N) (x y : X) (h : r181ResponseRel p x y) :
    σ x = σ y := by
    obtain ⟨a,ha⟩ := g_spine_eventual p x
    obtain ⟨b,hb⟩ := g_spine_eventual p y
    obtain ⟨s,hsa,hsb⟩ := g_common_height a b
    let c : Child (r248Arity (J s).b) := Child.first (TreeN.zero_lt_succ _)
    let u := p3cxEtaAt p (J s) [c]
    have hu : P p (J s) u = u := p3cx_eta_at_fixed p (J s) [c]
    have hv : B p u u = 𝟙 := p3cx_eta_at_root_unit p (J s) c
    have he : E p x u = E p y u := congrFun h u
    rw [ha s hsa u hu,hb s hsb u hu] at he
    have hh := congrArg (B p u) he
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        hv,mul_one,mul_one] at hh
    exact hh

def gSpine (p : N) : A p → K := Quot.lift gSpineScalar (g_spine_respects_eval p)
local notation "W" => gSpine

theorem g_spine_one (p : N) : W p (U p) = 𝟙 := rfl

theorem g_spine_zero (p : N) : W p (O p) = 𝟘 := zero_mul (𝟙 : K)

theorem g_spine_sector (p : N) (a : I) : W p (C p (.sector a)) = gSpineValue a.root := rfl

theorem g_spine_add (p : N) (x y : A p) : W p (D p x y) = W p x + W p y := by
    induction x using Quot.inductionOn with
    | _ x =>
        induction y using Quot.inductionOn with
        | _ y => rfl

theorem g_spine_scale (p : N) (s : K) (x : A p) : W p (L p s x) = s * W p x := by
    induction x using Quot.inductionOn with
    | _ x => rfl

theorem g_spine_mul (p : N) (x y : A p) : W p (M p x y) = W p x * W p y := by
    induction x using Quot.inductionOn with
    | _ x =>
        induction y using Quot.inductionOn with
        | _ y => rfl

theorem g_spine_star (p : N) (x : A p) : W p (S p x) = W p x := by
    induction x using Quot.inductionOn with
    | _ x =>
        change σ (r181ResponseStar x) = σ x
        induction x with
        | unit | sector _ => rfl
        | sum x y hx hy =>
            change σ (r181ResponseStar x) + σ (r181ResponseStar y) = σ x + σ y
            rw [hx,hy]
        | scale s x hx => exact congrArg (fun t : K => s * t) hx
        | product x y hx hy =>
            change σ (r181ResponseStar y) * σ (r181ResponseStar x) = σ x * σ y
            rw [hy,hx,mul_comm]

theorem g_spine_rebase (p t : N) (x : A p) : W t (r182AlgebraRebase p t x) = W p x := by
    induction x using Quot.inductionOn with
    | _ x => rfl

theorem g_spine_pair (p : N) (x y : A p) :
    W p (M p (S p x) y) = W p x * W p y := by
    rw [g_spine_mul, g_spine_star]

theorem g_spine_positive (p : N) (x : A p) : 𝟘 ≤ W p (M p (S p x) x) := by
    rw [g_spine_pair]
    exact omegaReal_square_nonneg _

theorem g_spine_null (p : N) (x : A p) : W p (M p (S p x) x) = 𝟘 ↔ W p x = 𝟘 := by
    rw [g_spine_pair, omegaReal_square_eq_zero_iff]

theorem g_spine_isometry_invariant (p : N) (t x : A p) (ht : M p (S p t) t = U p) :
    W p (M p (M p (S p t) x) t) = W p x := by
    have h := congrArg (gSpine p) ht
    rw [g_spine_pair, g_spine_one] at h
    rw [g_spine_mul, g_spine_pair, mul_comm (W p t) (W p x), mul_assoc, h, mul_one]

theorem g_spine_history_invariant (p : N) (w : List (I × I)) (x : A p) :
    let t := C p (r186HistoryExpr w)
    W p (M p (M p (S p t) x) t) = W p x := by
    apply g_spine_isometry_invariant
    apply r181AlgebraRep_injective p
    funext u
    exact r186History_star_left p w u

theorem g_spine_ne_escape (p : N) : W p ≠ gEscape p := by
    intro he
    have hh : (𝟙 : K) = 𝟘 := congrFun he (Q p (J TreeZ.zeroZ))
    exact r171Positive_ne_zero (𝟙 : K)
        (TreeR.ofQ_lt_ofQ (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one)) hh

structure GRealState (p : N) (f : A p → K) : Prop where
    unit : f (U p) = 𝟙
    add : ∀ x y, f (D p x y) = f x + f y
    scale : ∀ s x, f (L p s x) = s * f x
    symmetric : ∀ x, f (S p x) = f x
    positive : ∀ x, 𝟘 ≤ f (M p (S p x) x)

def GInnerInvariant (p : N) (f : A p → K) : Prop :=
    ∀ t x, M p (S p t) t = U p → f (M p (M p (S p t) x) t) = f x

theorem g_state_nonunique (p : N) :
    ∃ f g : A p → K, f ≠ g ∧ GRealState p f ∧ GRealState p g ∧
        GInnerInvariant p f ∧ GInnerInvariant p g ∧
        (∀ x y, f (M p x y) = f x * f y) ∧ (∀ x y, g (M p x y) = g x * g y) :=
    ⟨W p,gEscape p,g_spine_ne_escape p,
        ⟨g_spine_one p,g_spine_add p,g_spine_scale p,g_spine_star p,g_spine_positive p⟩,
        ⟨g_escape_one p,g_escape_add p,g_escape_scale p,g_escape_star p,g_escape_positive p⟩,
        g_spine_isometry_invariant p,g_escape_isometry_invariant p,g_spine_mul p,g_escape_mul p⟩

private theorem g_left_scale (p : N) (s : K) (x y : A p) :
    M p (L p s x) y = L p s (M p x y) := by
    apply r181AlgebraRep_injective p
    funext u
    rw [r181AlgebraMul_rep,r181AlgebraScale_rep,r181AlgebraScale_rep,r181AlgebraMul_rep]

def gStateForm (p : N) (f : A p → K) (x y : A p) : K := f (M p (S p x) y)

local notation "F" => gStateForm

section
variable {p : N} {f : A p → K} (hf : GRealState p f)
include hf

private theorem g_form_symm (x y : A p) : F p f x y = F p f y x := by
    change f (M p (S p x) y) = f (M p (S p y) x)
    rw [← hf.symmetric (M p (S p x) y),r181AlgebraStar_mul,r181AlgebraStar_involutive]

private theorem g_form_add (x y z : A p) : F p f (D p x y) z = F p f x z + F p f y z := by
    change f (M p (S p (D p x y)) z) = _
    rw [r181AlgebraStar_add,r181AlgebraAdd_mul,hf.add]
    rfl

private theorem g_form_scale (s : K) (x y : A p) : F p f (L p s x) y = s * F p f x y := by
    change f (M p (S p (L p s x)) y) = _
    rw [r181AlgebraStar_scale,g_left_scale,hf.scale]
    rfl

theorem g_state_null_left (x y : A p) (hx : F p f x x = 𝟘) : F p f x y = 𝟘 := by
    let r := F p f x y
    let b := F p f y y
    let z := D p (L p (-(b + 𝟙)) x) (L p r y)
    have hzx : F p f z x = r * r := by
        unfold z
        rw [g_form_add hf,g_form_scale hf,g_form_scale hf,hx,mul_zero,zero_add,g_form_symm hf y x]
    have hzy : F p f z y = -r := by
        unfold z
        rw [g_form_add hf,g_form_scale hf,g_form_scale hf]
        change -(b + 𝟙) * r + r * b = -r
        rw [neg_mul,right_distrib,one_mul,mul_comm r b,neg_add,add_comm (-(b * r)),
            add_assoc,neg_add_cancel,add_zero]
    have hz : 𝟘 ≤ F p f z z := hf.positive z
    rw [show z = D p (L p (-(b + 𝟙)) x) (L p r y) from rfl, g_form_add hf,g_form_scale hf,
        g_form_scale hf,g_form_symm hf x,g_form_symm hf y,hzx,hzy,neg_mul,mul_neg] at hz
    have hb : 𝟘 ≤ b + 𝟙 := by
        have h1 : (𝟘 : K) ≤ 𝟙 := TreeR.le_of_lt
            (TreeR.ofQ_lt_ofQ (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one))
        have h := TreeR.add_le_add (hf.positive y) h1
        rw [zero_add] at h
        exact h
    have hr := omegaReal_square_nonneg r
    have ht := TreeR.mul_le_mul_of_nonneg_left hb hr
    rw [mul_zero] at ht
    have hh := TreeR.add_le_add ht hz
    rw [zero_add,← add_assoc,add_neg_cancel,zero_add] at hh
    exact (omegaReal_square_eq_zero_iff r).mp (TreeR.rnonneg_antisymm
        ((TreeR.nonneg_iff _).1 hr) ((TreeR.nonneg_iff _).1 hh))

omit hf in
private theorem g_form_nested (a d : I) (h : OmegaHaarAnchorLE a d) :
    F p f (Q p d) (Q p a) = f (Q p a) := by
    apply congrArg f
    apply r181AlgebraRep_injective p
    funext u
    exact omegaHaarCompletion_reminimize_nested_up p a d h u

private theorem g_form_disjoint (a d : I) (h : r185AnchorDisjoint a d) :
    F p f (Q p a) (Q p d) = 𝟘 := by
    have he : M p (S p (Q p a)) (Q p d) = O p := by
        apply r181AlgebraRep_injective p
        funext u
        rw [r181AlgebraZero_rep]
        exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ u h
    change f (M p (S p (Q p a)) (Q p d)) = 𝟘
    rw [he,show O p = L p 𝟘 (U p) from rfl,hf.scale,zero_mul]

theorem g_state_split_bound (a c d : I) (hc : OmegaHaarAnchorLE c a)
    (hd : OmegaHaarAnchorLE d a) (hcd : r185AnchorDisjoint c d) :
    f (Q p c) + f (Q p d) ≤ f (Q p a) := by
    let x := Q p a
    let y := Q p c
    let z := Q p d
    let v := D p x (L p (-𝟙) (D p y z))
    have hxx : F p f x x = f x := g_form_nested a a (omegaHaarAnchorLE_refl _)
    have hyy : F p f y y = f y := g_form_nested c c (omegaHaarAnchorLE_refl _)
    have hzz : F p f z z = f z := g_form_nested d d (omegaHaarAnchorLE_refl _)
    have hxy : F p f x y = f y := g_form_nested c a hc
    have hxz : F p f x z = f z := g_form_nested d a hd
    have hyz : F p f y z = 𝟘 := g_form_disjoint hf c d hcd
    have hv (w : A p) : F p f v w = F p f x w + -(F p f y w + F p f z w) := by
        unfold v
        rw [g_form_add hf,g_form_scale hf,g_form_add hf,neg_mul,one_mul]
    have hvx : F p f x v = f x + -(f y + f z) := by
        rw [g_form_symm hf,hv,hxx,g_form_symm hf y x,g_form_symm hf z x,hxy,hxz]
    have hvy : F p f y v = 𝟘 := by
        rw [g_form_symm hf,hv,hxy,hyy,g_form_symm hf z y,hyz,add_zero,add_neg_cancel]
    have hvz : F p f z v = 𝟘 := by
        rw [g_form_symm hf,hv,hxz,hyz,hzz,zero_add,add_neg_cancel]
    have hh : 𝟘 ≤ F p f v v := hf.positive v
    rw [hv v,hvx,hvy,hvz,zero_add,neg_zero,add_zero] at hh
    exact (TreeR.nonneg_iff _).1 hh

theorem g_state_on_sector (a : I) (ha : f (Q p a) = 𝟘) (x : A p) :
    f (M p (Q p a) x) = 𝟘 :=
    g_state_null_left hf (Q p a) x ((g_form_nested a a (omegaHaarAnchorLE_refl _)).trans ha)

theorem g_state_unique_from_sectors (h : ∀ a, f (Q p a) = 𝟘) : f = gEscape p := by
    have hh (t : X) (x : A p) : f (M p (C p t) x) = p3cwOutsideScalar t * f x := by
        induction t generalizing x with
        | unit =>
            change f (M p (U p) x) = 𝟙 * f x
            rw [r181AlgebraOne_mul,one_mul]
        | sector a =>
            change f (M p (Q p a) x) = 𝟘 * f x
            rw [g_state_on_sector hf a (h a),zero_mul]
        | scale r y ih =>
            change f (M p (L p r (C p y)) x) = (r * p3cwOutsideScalar y) * f x
            rw [g_left_scale,hf.scale,ih,mul_assoc]
        | sum y z iy iz =>
            change f (M p (D p (C p y) (C p z)) x) = (p3cwOutsideScalar y + p3cwOutsideScalar z) * f x
            rw [r181AlgebraAdd_mul,hf.add,iy,iz,right_distrib]
        | product y z iy iz =>
            change f (M p (M p (C p y) (C p z)) x) = (p3cwOutsideScalar y * p3cwOutsideScalar z) * f x
            rw [r181AlgebraMul_assoc,iy,iz,mul_assoc]
    funext x
    induction x using Quot.inductionOn with
    | _ y =>
        have he := hh y (U p)
        rw [r181AlgebraMul_one,hf.unit,mul_one] at he
        exact he
end

def GChildBalanceAt (p : N) (f : A p → K) (a : I) : Prop :=
    f (Q p a) + f (Q p a) ≤ f (Q p ⟨omegaStep TreeN.zero a.root TreeN.zero,a.b⟩) +
        f (Q p ⟨omegaStep TreeN.zero a.root TreeN.one,a.b⟩)

theorem g_state_balance_zero (p : N) (f : A p → K) (hf : GRealState p f) (a : I)
    (h : GChildBalanceAt p f a) : f (Q p a) = 𝟘 := by
    obtain ⟨u,b⟩ := a
    have h0 := g_child_le u b TreeN.zero (TreeN.zero_lt_succ _)
    have h1 := g_child_le u b TreeN.one (TreeN.lt_succ_of_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ _)))
    have hd := cnna111_sibling_anchors_disjoint u b TreeN.zero TreeN.one (fun h => nomatch h)
    have hh := TreeR.le_trans h (g_state_split_bound hf _ _ _ h0 h1 hd)
    let x := Q p ⟨u,b⟩
    have hx := TreeR.add_le_add_right (-f x) hh
    change f x + f x + -f x ≤ f x + -f x at hx
    rw [add_assoc,add_neg_cancel,add_zero] at hx
    have hp : 𝟘 ≤ F p f x x := hf.positive x
    rw [show F p f x x = f x from g_form_nested _ _ (omegaHaarAnchorLE_refl _)] at hp
    exact TreeR.le_antisymm hx hp

theorem g_state_cofinal_selection (p : N) (f : A p → K) (hf : GRealState p f) :
    (∀ a, ∃ d, OmegaHaarAnchorLE a d ∧ GChildBalanceAt p f d) ↔ f = gEscape p := by
    constructor
    · intro h
      apply g_state_unique_from_sectors hf
      intro a
      obtain ⟨d,hd,hb⟩ := h a
      have hz := g_state_balance_zero p f hf d hb
      exact (g_form_nested a d hd).symm.trans (g_state_null_left hf (Q p d) (Q p a)
          ((g_form_nested d d (omegaHaarAnchorLE_refl _)).trans hz))
    · rintro rfl
      intro a
      exact ⟨a,omegaHaarAnchorLE_refl _,TreeR.le_refl (𝟘 + 𝟘 : K)⟩

theorem g_state_selection (p : N) (f : A p → K) (hf : GRealState p f) :
    (∀ a, GChildBalanceAt p f a) ↔ f = gEscape p := by
    constructor
    · intro h
      exact g_state_unique_from_sectors hf (fun a => g_state_balance_zero p f hf a (h a))
    · rintro rfl
      intro a
      exact TreeR.le_refl (𝟘 + 𝟘 : K)

theorem g_state_root_homogeneous (p : N) (f : A p → K) (hf : GRealState p f) :
    (∀ (u v : N) (b : TreeN), f (Q p ⟨u,b⟩) = f (Q p ⟨v,b⟩)) ↔ f = gEscape p := by
    constructor
    · intro h
      apply (g_state_selection p f hf).mp
      rintro ⟨u,b⟩
      unfold GChildBalanceAt
      rw [h (omegaStep _ _ TreeN.zero) u,h (omegaStep _ _ TreeN.one) u]
      exact TreeR.le_refl _
    · rintro rfl
      exact fun _ _ _ => rfl

def gStateMix (p : N) (r : K) (x : A p) : K :=
    r * W p x + (𝟙 + -r) * gEscape p x

theorem g_state_mix_injective (p : N) (r s : K) (h : gStateMix p r = gStateMix p s) : r = s := by
    have hh := congrFun h (Q p (J TreeZ.zeroZ))
    change r * 𝟙 + (𝟙 + -r) * 𝟘 = s * 𝟙 + (𝟙 + -s) * 𝟘 at hh
    rw [mul_one,mul_zero,add_zero,mul_one,mul_zero,add_zero] at hh
    exact hh

theorem g_state_mix (p : N) (r : K) (hr : 𝟘 ≤ r) (hr' : r ≤ 𝟙) :
    GRealState p (gStateMix p r) ∧ GInnerInvariant p (gStateMix p r) ∧
        ∀ x y, gStateMix p r (M p x y) = gStateMix p r (M p y x) := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
    · unfold gStateMix
      rw [g_spine_one,g_escape_one,mul_one,mul_one,add_comm 𝟙,← add_assoc,add_neg_cancel,zero_add]
    · intro x y
      unfold gStateMix
      rw [g_spine_add,g_escape_add,left_distrib,left_distrib,add_assoc,
          ← add_assoc (r * W p y),add_comm (r * W p y) ((𝟙 + -r) * gEscape p x),
          add_assoc,add_assoc]
    · intro s x
      unfold gStateMix
      rw [g_spine_scale,g_escape_scale,left_distrib,← mul_assoc,← mul_assoc (𝟙 + -r),
          mul_comm r s,mul_comm (𝟙 + -r) s,mul_assoc,mul_assoc]
    · intro x
      unfold gStateMix
      rw [g_spine_star,g_escape_star]
    · intro x
      have hz : 𝟘 ≤ 𝟙 + -r := (TreeR.nonneg_iff _).2 hr'
      have h := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left hr (g_spine_positive p x))
          (TreeR.mul_le_mul_of_nonneg_left hz (g_escape_positive p x))
      rw [mul_zero,mul_zero,zero_add] at h
      exact h
    · intro t x ht
      unfold gStateMix
      rw [g_spine_isometry_invariant p t x ht,g_escape_isometry_invariant p t x ht]
    · intro x y
      unfold gStateMix
      rw [g_spine_mul,g_escape_mul,g_spine_mul,g_escape_mul,mul_comm (W p x) (W p y),
          mul_comm (gEscape p x) (gEscape p y)]

theorem g_spine_constant_read_zero (p : N) (u : H p) (r : K)
    (h : ∀ s, B p u (P p (J s) u) = r) : r = 𝟘 := by
    have he (s t : TreeZ) (hst : TreeZ.LE s t) : P p (J s) u = P p (J t) u := by
        have hst' := g_spine_reach s t TreeN.zero hst
        apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
        apply (omegaHaarCompletion_pair_definite p _).mp
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_reminimize_selfAdjoint,
            omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint,
            omegaHaarCompletion_reminimize_selfAdjoint,
            omegaHaarCompletion_reminimize_nested_up p _ _ (omegaHaarAnchorLE_refl (J s)),
            omegaHaarCompletion_reminimize_nested_up p _ _ (omegaHaarAnchorLE_refl (J t)),
            omegaHaarCompletion_reminimize_nested_up p _ _ hst',
            omegaHaarCompletion_reminimize_nested_down p _ _ hst',h,h,add_neg_cancel]
    have hz : P p (J TreeZ.zeroZ) u = Z p := by
        apply r164EdgeCoord_ext p
        intro e
        let s := omegaBase e.1
        obtain ⟨t,h0,ht⟩ := g_common_height TreeZ.zeroZ (s + TreeZ.oneZ)
        have ho : r185OmitRegion e (J t) := by
            intro n hn
            obtain ⟨v,hv⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp
                (r251_edge_source_reach (J t) e n hn)
            change omegaDescend TreeN.zero (.spine t) (ArityEmbedding.wordOmega v) = e.1 at hv
            have hm := omegaBase_descend_mono (.spine t) (ArityEmbedding.wordOmega v)
            rw [hv] at hm
            exact g_past s t ht hm
        unfold r164EdgeCoord
        rw [he _ _ h0,omegaHaarCompletion_reminimize_selfAdjoint,r185Omitted_unit_zero p _ _ ho,
            omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_left]
    rw [← h TreeZ.zeroZ,hz,omegaHaarCompletion_pair_zero_right]

theorem g_state_mix_no_vector (p : N) (r : K) (u : H p) :
    ¬ ∀ x, r185VectorState p u x = gStateMix p r x := by
    intro h
    have hr : r = 𝟘 := by
        apply g_spine_constant_read_zero p u
        intro s
        have hh := h (Q p (J s))
        change B p u (P p (J s) u) = r * 𝟙 + (𝟙 + -r) * 𝟘 at hh
        rw [mul_one,mul_zero,add_zero] at hh
        exact hh
    apply g_escape_no_vector p u
    intro x
    rw [h,gStateMix,hr,neg_zero,add_zero,zero_mul,zero_add,one_mul]

theorem g_spine_no_vector (p : N) (u : H p) :
    ¬ ∀ x, r185VectorState p u x = W p x := by
    intro h
    have hh : (𝟙 : K) = 𝟘 := g_spine_constant_read_zero p u 𝟙 (fun s => h (Q p (J s)))
    exact r171Positive_ne_zero (𝟙 : K)
        (TreeR.ofQ_lt_ofQ (show (𝟘 : QStar) < 𝟙 from TOField.zero_lt_one)) hh

end LocalStar.Rootless
