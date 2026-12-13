module

public import LocalStar.ResponseCoordGeometry
public import LocalStar.FinEnergy
public import LocalStar.MetricTopology

@[expose] public section

/-!
# Task 30 — the `L¹` edge-coordinate distance of finitely supported potentials

For finitely supported `QStar`-valued functions on the word addresses (the existing carrier
`Energy.FinPot b`, function plus explicit support witness) define

`l1dist f g = Σ_{e ∈ supp f ∪ supp g} |f(e) − g(e)|`

(the sum is over the duplicate-free reduction of the concatenated support witnesses).

* `l1dist_witness` — **G1**: the value is the same finite sum over *any* duplicate-free list outside
  of which both functions vanish; in particular `l1dist_eqv` — it depends only on the coefficient
  functions, never on the support witnesses;
* `l1dist_symm`, `l1dist_nonneg`, `l1dist_triangle`, `l1dist_self` — **G2–G4**;
* `l1dist_eq_zero_iff` — **G5/G6**: distance `𝟘` iff extensional equality `FinPot.Eqv`;
* `abs_le_l1dist` — every single coordinate is `1`-Lipschitz;
* `l1Dist b : MetricTop.PseudoDist (FinPot b) QStar` — the packaged pseudo-distance;
* `l1dist_of_ecoord` — **S5 at the level of edge coordinates**: for any two finitely supported
  functions whose values are the root-path edge indicators `ecoord u`, `ecoord v`, the distance is
  `globalR u v` (arbitrary words, arbitrary depths).  Proof: on the common edge carrier the two
  indicators take values in `{0, 1}`, so `|x_u(e) − x_v(e)| = (x_u(e) − x_v(e))²`, and the existing
  `globalR_coord_sum` identifies the sum of squares with `globalR`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace EdgeL1

open FTree Energy

variable {b : TreeN}

/-- The canonical duplicate-free common support witness. -/
def carrier (f g : FinPot b) : List (Word (Child b)) := Green.nubL (appL f.supp g.supp)

/-- **The `L¹` edge-coordinate distance.** -/
def l1dist (f g : FinPot b) : QStar := sumL (carrier f g) (fun e => abs (f.fn e + -g.fn e))

theorem le_sumL_of_mem {α : Type} {h : α → QStar} (hnn : ∀ x, 𝟘 ≤ h x) {a : α} :
    {l : List α} → InL a l → h a ≤ sumL l h
  | x :: l, hm => by
    show h a ≤ h x + sumL l h
    cases hm with
    | inl e =>
      rw [← e]
      have := add_le_add_left (h a) (sumL_nonneg (l := l) (fun y _ => hnn y))
      rw [add_zero] at this
      exact this
    | inr hm =>
      have h1 := le_sumL_of_mem hnn hm
      have := add_le_add_right (sumL l h) (hnn x)
      rw [zero_add] at this
      exact le_trans h1 this

theorem term_zero {f g : FinPot b} {l : List (Word (Child b))} (hf : ∀ x, ¬ InL x l → f.fn x = 𝟘)
    (hg : ∀ x, ¬ InL x l → g.fn x = 𝟘) (x : Word (Child b)) (hx : ¬ InL x l) :
    abs (f.fn x + -g.fn x) = 𝟘 := by
  rw [hf x hx, hg x hx, add_neg_cancel, abs_zero]

theorem carrier_vanish_left (f g : FinPot b) (x : Word (Child b)) (hx : ¬ InL x (carrier f g)) :
    f.fn x = 𝟘 :=
  f.vanish x (fun h => hx ((Green.mem_nubL x _).mpr (inL_appL_left _ h)))

theorem carrier_vanish_right (f g : FinPot b) (x : Word (Child b)) (hx : ¬ InL x (carrier f g)) :
    g.fn x = 𝟘 :=
  g.vanish x (fun h => hx ((Green.mem_nubL x _).mpr (inL_appL_right _ h)))

/-- **G1. Support-witness independence**: the distance is the finite sum over any duplicate-free
list outside of which both functions vanish. -/
theorem l1dist_witness (f g : FinPot b) {l : List (Word (Child b))} (hl : NodupL l)
    (hf : ∀ x, ¬ InL x l → f.fn x = 𝟘) (hg : ∀ x, ¬ InL x l → g.fn x = 𝟘) :
    l1dist f g = sumL l (fun e => abs (f.fn e + -g.fn e)) := by
  have hM : NodupL (Green.nubL (appL (carrier f g) l)) := Green.nodup_nubL _
  unfold l1dist
  rw [sumL_sub_carrier (l := carrier f g) (Green.nodup_nubL _) hM
      (fun x hx => (Green.mem_nubL x _).mpr (inL_appL_left l hx))
      (fun x _ hx => term_zero (carrier_vanish_left f g) (carrier_vanish_right f g) x hx),
    ← sumL_sub_carrier hl hM (fun x hx => (Green.mem_nubL x _).mpr (inL_appL_right _ hx))
      (fun x _ hx => term_zero hf hg x hx)]

/-- **G1** for extensionally equal arguments (different support witnesses). -/
theorem l1dist_eqv {f f' g g' : FinPot b} (hf : FinPot.Eqv f f') (hg : FinPot.Eqv g g') :
    l1dist f g = l1dist f' g' := by
  rw [l1dist_witness f g (Green.nodup_nubL (appL f'.supp g'.supp))
    (fun x hx => by rw [hf x]; exact carrier_vanish_left f' g' x hx)
    (fun x hx => by rw [hg x]; exact carrier_vanish_right f' g' x hx)]
  exact sumL_congr fun x _ => by rw [hf x, hg x]

/-- **G2. Symmetry.** -/
theorem l1dist_symm (f g : FinPot b) : l1dist f g = l1dist g f := by
  rw [l1dist_witness f g (Green.nodup_nubL (appL g.supp f.supp)) (carrier_vanish_right g f)
    (carrier_vanish_left g f)]
  exact sumL_congr fun x _ => abs_sub_comm _ _

/-- **G3. Nonnegativity.** -/
theorem l1dist_nonneg (f g : FinPot b) : 𝟘 ≤ l1dist f g :=
  sumL_nonneg fun _ _ => abs_nonneg _

theorem l1dist_self (f : FinPot b) : l1dist f f = 𝟘 :=
  sumL_eq_zero fun x _ => by rw [add_neg_cancel, abs_zero]

/-- **G4. Triangle inequality.** -/
theorem l1dist_triangle (f g h : FinPot b) : l1dist f h ≤ l1dist f g + l1dist g h := by
  let l := Green.nubL (appL f.supp (appL g.supp h.supp))
  have hl : NodupL l := Green.nodup_nubL _
  have vf : ∀ x, ¬ InL x l → f.fn x = 𝟘 := fun x hx =>
    f.vanish x (fun h' => hx ((Green.mem_nubL x _).mpr (inL_appL_left _ h')))
  have vg : ∀ x, ¬ InL x l → g.fn x = 𝟘 := fun x hx =>
    g.vanish x (fun h' => hx ((Green.mem_nubL x _).mpr (inL_appL_right _ (inL_appL_left _ h'))))
  have vh : ∀ x, ¬ InL x l → h.fn x = 𝟘 := fun x hx =>
    h.vanish x (fun h' => hx ((Green.mem_nubL x _).mpr (inL_appL_right _ (inL_appL_right _ h'))))
  rw [l1dist_witness f h hl vf vh, l1dist_witness f g hl vf vg, l1dist_witness g h hl vg vh,
    ← sumL_add]
  exact sumL_le fun x _ => abs_sub_le _ _ _

/-- **G5/G6. Zero distance is exactly extensional equality.** -/
theorem l1dist_eq_zero_iff (f g : FinPot b) : l1dist f g = 𝟘 ↔ FinPot.Eqv f g := by
  constructor
  · intro h x
    cases hm : memB x (carrier f g) with
    | true =>
      exact eq_of_abs_sub_eq_zero
        (sumL_eq_zero_nonneg (fun _ _ => abs_nonneg _) h x ((memB_iff _ _).mp hm))
    | false =>
      have hx := (memB_false_iff _ _).mp hm
      rw [carrier_vanish_left f g x hx, carrier_vanish_right f g x hx]
  · intro h
    rw [l1dist_eqv (FinPot.Eqv.refl f) (FinPot.Eqv.symm h)]
    exact l1dist_self f

/-- Every coordinate is `1`-Lipschitz for the `L¹` distance. -/
theorem abs_le_l1dist (f g : FinPot b) (e : Word (Child b)) :
    abs (f.fn e + -g.fn e) ≤ l1dist f g := by
  cases hm : memB e (carrier f g) with
  | true => exact le_sumL_of_mem (fun _ => abs_nonneg _) ((memB_iff _ _).mp hm)
  | false =>
    have hx := (memB_false_iff _ _).mp hm
    rw [term_zero (carrier_vanish_left f g) (carrier_vanish_right f g) e hx]
    exact l1dist_nonneg f g

/-- The packaged pseudo-distance on `FinPot b`. -/
def l1Dist (b : TreeN) : MetricTop.PseudoDist (FinPot b) QStar where
  d := l1dist
  self := l1dist_self
  symm := l1dist_symm
  nonneg := l1dist_nonneg
  tri := l1dist_triangle

/-! ## Edge-coordinate vectors of vertices: the `L¹` distance is `globalR` -/

/-- For values in `{0,1}`: `|s − t| = (s − t)²`. -/
theorem abs_ind_sub (s t : Bool) :
    abs (ind (K := QStar) s + -ind t) = (ind s + -ind t) * (ind s + -ind t) := by
  cases s <;> cases t
  · rw [ind_false, add_neg_cancel, abs_zero, zero_mul]
  · rw [ind_false, ind_true, zero_add, abs_neg, abs_of_pos zero_lt_one, neg_mul_neg, one_mul]
  · rw [ind_false, ind_true, neg_zero, add_zero, abs_of_pos zero_lt_one, one_mul]
  · rw [ind_true, add_neg_cancel, abs_zero, zero_mul]

theorem ecoord_vanish_carrier {L : List (Word (Child b))} {u : Word (Child b)} (hu : InL u L)
    (e : Word (Child b)) (he : ¬ InL e (edgeCarrier L)) : ecoord u e = 𝟘 :=
  ecoord_not_mem (fun h => he (mem_edgeCarrier hu h))

/-- **S5 (edge-coordinate form).** Two finitely supported functions realizing the root-path edge
indicators of `u` and `v` (arbitrary support witnesses) are at `L¹` distance `globalR u v`. -/
theorem l1dist_of_ecoord {f g : FinPot b} {u v : Word (Child b)} (hf : ∀ e, f.fn e = ecoord u e)
    (hg : ∀ e, g.fn e = ecoord v e) : l1dist f g = globalR u v := by
  have hu : InL u [u, v] := Or.inl rfl
  have hv : InL v [u, v] := Or.inr (Or.inl rfl)
  rw [l1dist_witness f g (Green.nodup_nubL _)
      (fun e he => by rw [hf e]; exact ecoord_vanish_carrier hu e he)
      (fun e he => by rw [hg e]; exact ecoord_vanish_carrier hv e he),
    globalR_coord_sum hu hv]
  refine sumL_congr fun e _ => ?_
  rw [hf e, hg e]
  exact abs_ind_sub _ _

end EdgeL1

end LocalStar

end
