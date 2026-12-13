module

public import LocalStar.ChildPerm
public import LocalStar.LongTrans

@[expose] public section

open CSR CRing TField FinSum ChildModule

namespace LocalStar.TransverseAlternating

abbrev Transverse (b : TreeN) := {x : F QStar b // InS x}

variable {b : TreeN}

def tzero : Transverse b := ⟨zeroV, inS_zero⟩

def tadd (x y : Transverse b) : Transverse b := ⟨addV x.val y.val, inS_addV x.property y.property⟩

def tscale (a : QStar) (x : Transverse b) : Transverse b := ⟨smul a x.val, inS_smul a x.property⟩

def diff (i h : Child b) : Transverse b :=
  ⟨addV (e i) (negV (e h)), by
    unfold InS
    rw [coordSum_addV, coordSum_negV, coordSum_e, coordSum_e, add_neg_cancel]⟩

def pull (σ : CPerm b) (x : Transverse b) : Transverse b :=
  ⟨fun i => x.val (σ.fwd i), inS_perm σ.fwd σ.bwd σ.fb σ.bf x.property⟩

def tcomb {n : TreeN} (coef : Child n → QStar) (v : Child n → Transverse b) : Transverse b :=
  ⟨lincomb coef (fun j => (v j).val), lincomb_inS coef (fun j => (v j).property)⟩

structure AlternatingBilinear (b : TreeN) where
  app : Transverse b → Transverse b → F QStar b
  add_left : ∀ x y z h, app (tadd x y) z h = app x z h + app y z h
  add_right : ∀ x y z h, app x (tadd y z) h = app x y h + app x z h
  scale_left : ∀ a x y h, app (tscale a x) y h = a * app x y h
  scale_right : ∀ a x y h, app x (tscale a y) h = a * app x y h
  alt : ∀ x h, app x x h = 𝟘

private theorem diff_self (h : Child b) : diff h h = tzero := by
  apply Subtype.ext
  funext i
  exact add_neg_cancel _

private theorem tscale_zero (x : Transverse b) : tscale 𝟘 x = tzero := by
  apply Subtype.ext
  funext i
  exact zero_mul _

private theorem map_zero (f : Transverse b → QStar)
    (hscale : ∀ a x, f (tscale a x) = a * f x) : f tzero = 𝟘 := by
  have h := hscale 𝟘 (tzero : Transverse b)
  rw [tscale_zero, zero_mul] at h
  exact h

private theorem tcomb_cons (c : UnitChild) (n : TreeN)
    (coef : Child (c :: n) → QStar) (v : Child (c :: n) → Transverse b) :
    tcomb coef v = tadd (tcomb (fun i => coef (Child.incl c i)) (fun i => v (Child.incl c i)))
      (tscale (coef (Child.last c n)) (v (Child.last c n))) := by
  apply Subtype.ext
  funext i
  rfl

private theorem map_vanish_comb (f : Transverse b → QStar)
    (ha : ∀ x y, f (tadd x y) = f x + f y)
    (hs : ∀ a x, f (tscale a x) = a * f x) :
    (n : TreeN) → (coef : Child n → QStar) → (v : Child n → Transverse b) →
    (∀ j, f (v j) = 𝟘) → f (tcomb coef v) = 𝟘
  | [], coef, v, _ => by
    have h : tcomb coef v = tzero := Subtype.ext (funext fun _ => rfl)
    rw [h]
    exact map_zero f hs
  | c :: n, coef, v, hv => by
    rw [tcomb_cons, ha, hs]
    rw [map_vanish_comb f ha hs n (fun i => coef (Child.incl c i))
      (fun i => v (Child.incl c i)) (fun i => hv (Child.incl c i)), hv, mul_zero, add_zero]

theorem r205Pivot_span (x : Transverse b) (h : Child b) :
    x = tcomb x.val (fun j => diff j h) := by
  apply Subtype.ext
  funext i
  change x.val i = sumC b (fun j => x.val j * (delta j 𝟙 i + -delta h 𝟙 i))
  have h1 : sumC b (fun j => x.val j * delta j 𝟙 i) = x.val i := by
    have he : ∀ j : Child b, x.val j * delta j 𝟙 i = delta i (x.val i) j := by
      intro j
      rw [delta_symm (fun _ : Child b => (𝟙 : QStar)) j i, mul_delta x.val i j]
    rw [sumC_congr he, sumC_delta]
  have h2 : sumC b (fun j => x.val j * -delta h 𝟙 i) = 𝟘 := by
    rw [sumC_congr (fun j => mul_comm (x.val j) (-delta h 𝟙 i)), sumC_mul_left]
    have hx : coordSum x.val = 𝟘 := x.property
    change -delta h 𝟙 i * coordSum x.val = 𝟘
    rw [hx, mul_zero]
  rw [sumC_congr (fun j => left_distrib (x.val j) (delta j 𝟙 i) (-delta h 𝟙 i)), sumC_add, h1, h2, add_zero]

theorem r205Pull_diff (σ : CPerm b) (i h : Child b) :
    pull σ (diff i h) = diff (σ.bwd i) (σ.bwd h) := by
  apply Subtype.ext
  funext k
  change delta i 𝟙 (σ.fwd k) + -delta h 𝟙 (σ.fwd k) =
    delta (σ.bwd i) 𝟙 k + -delta (σ.bwd h) 𝟙 k
  have hi := delta_perm σ k (σ.bwd i) (𝟙 : QStar)
  have hh := delta_perm σ k (σ.bwd h) (𝟙 : QStar)
  rw [σ.fb i] at hi
  rw [σ.fb h] at hh
  rw [hi, hh]

theorem r205Alternating_skew (B : AlternatingBilinear b) (x y : Transverse b) (h : Child b) :
    B.app x y h = -B.app y x h := by
  have e := B.alt (tadd x y) h
  rw [B.add_left x y (tadd x y) h, B.add_right x x y h, B.add_right y x y h,
    B.alt x h, B.alt y h, zero_add, add_zero] at e
  exact add_eq_zero_iff_eq_neg e

def SwapEquivariant (B : AlternatingBilinear b) : Prop :=
  ∀ i j : Child b, ∀ x y h,
    B.app (pull (CPerm.swap i j) x) (pull (CPerm.swap i j) y) h =
      B.app x y ((CPerm.swap i j).fwd h)

theorem r205Pivot_pair_zero (B : AlternatingBilinear b) (he : SwapEquivariant B)
    (i j h : Child b) : B.app (diff i h) (diff j h) h = 𝟘 := by
  cases Child.decEq i h with
  | isTrue e =>
    subst i
    rw [diff_self]
    exact map_zero (fun x => B.app x (diff j h) h) (fun a x => B.scale_left a x _ h)
  | isFalse hi =>
    cases Child.decEq j h with
    | isTrue e =>
      subst j
      rw [diff_self]
      exact map_zero (fun y => B.app (diff i h) y h) (fun a y => B.scale_right a _ y h)
    | isFalse hj =>
      cases Child.decEq i j with
      | isTrue e =>
        subst j
        exact B.alt _ h
      | isFalse hij =>
        let σ := CPerm.swap i j
        have hi' : σ.bwd i = j := swapC_left i j
        have hj' : σ.bwd j = i := swapC_eq_right (fun e => hij e.symm) rfl
        have hh' : σ.bwd h = h := swapC_eq_self (fun e => hi e.symm) (fun e => hj e.symm)
        have hhf : σ.fwd h = h := hh'
        have e := he i j (diff i h) (diff j h) h
        change B.app (pull σ (diff i h)) (pull σ (diff j h)) h = B.app (diff i h) (diff j h) (σ.fwd h) at e
        have hx : pull σ (diff i h) = diff j h := by
          rw [r205Pull_diff, hi', hh']
        have hy : pull σ (diff j h) = diff i h := by
          rw [r205Pull_diff, hj', hh']
        rw [hx, hy, hhf] at e
        have hs := r205Alternating_skew B (diff i h) (diff j h) h
        rw [e] at hs
        exact eq_zero_of_eq_neg hs

theorem r205Alternating_swap_equivariant_zero (B : AlternatingBilinear b) (he : SwapEquivariant B)
    (x y : Transverse b) : B.app x y = zeroV := by
  funext h
  change B.app x y h = 𝟘
  have hx : ∀ j : Child b, B.app (diff j h) y h = 𝟘 := by
    intro j
    have hy : y = tcomb y.val (fun k => diff k h) := r205Pivot_span y h
    refine (congrArg (fun v => B.app (diff j h) v h) hy).trans ?_
    exact map_vanish_comb (fun v => B.app (diff j h) v h)
      (fun u v => B.add_right _ u v h) (fun a v => B.scale_right a _ v h)
      b y.val (fun k => diff k h) (fun k => r205Pivot_pair_zero B he j k h)
  have ex : x = tcomb x.val (fun j => diff j h) := r205Pivot_span x h
  refine (congrArg (fun v => B.app v y h) ex).trans ?_
  exact map_vanish_comb (fun v => B.app v y h)
    (fun u v => B.add_left u v _ h) (fun a v => B.scale_left a v _ h)
    b x.val (fun j => diff j h) hx

theorem r205Alternating_equivariant_zero (B : AlternatingBilinear b)
    (he : ∀ (σ : CPerm b) x y h,
      B.app (pull σ x) (pull σ y) h = B.app x y (σ.fwd h))
    (x y : Transverse b) : B.app x y = zeroV :=
  r205Alternating_swap_equivariant_zero B (fun i j => he (CPerm.swap i j)) x y

end LocalStar.TransverseAlternating
