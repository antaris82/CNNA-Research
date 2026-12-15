import Phase3_0212.C109Feeder
import Phase3_0200.FoilNativeFlow
import Phase3_0137.TwoNonSquare
-- CL-109 (claim fb38b75102774816984d44a31b4065e0): accepted candidate C109Trace.lean, body verbatim, intra-candidate imports renamed to Phase3_0212; integrated as native module Phase3_0212.C109Trace.

/-!
# CL-109 (Paper E, EW-PH4), part B: no finite exact mirror hit from the chart axis

For the actual adjacent foil rotation `q = ffFoilAdjacentCoord b` (scalar arity `P = b + 2`,
`λ = ffGapAdjacent b = (P−1)/P³`, first coordinate `q.1 = 2λ − 1`):

* `c109_power_first_rec`: the first coordinates of the actual powers satisfy
  `x_{n+2} = 2 q.1 x_{n+1} − x_n` (unit `q`);
* `c109_power_first_rational`: every power has a rational first coordinate `c109Trace … n`;
* `c109_mirror_defect_rational`: `x_n² − y_n² = 2 r_n² − 1` with `r_n` rational, and this rational
  number is nonzero, because `(2 r_n)² = 2` is impossible (`p3ep_two_not_square`, the native
  irrationality of `√2`); hence `x_n² ≠ y_n²` and `x_n² − y_n²` is apart from zero, for every
  finite `n` and every arity, including `n = 0`;
* `c109_axis_fed_records_both_lit`: evolving the actual chart axis `C(1,0)` by `n` actual foil
  ticks and then applying the protected feeder gives two register energies whose product is
  strictly positive, so both registers are apart from zero: no finite exact exclusive record.

This replaces the registered route (coprime integer trace recurrence and the eighth-power return)
by the existing native non-squareness of 2; no Bézout witness or parity split is needed.
Initial mirror inputs and the zero input are handled in part A (`c109_feeder_mirror_left/right`,
`c109_feeder_zero_state`).
-/

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy

/-- The rational first coordinate `2λ − 1` of the actual adjacent foil rotation. -/
def c109FirstCoord (b : TreeN) : QStar := (𝟙+𝟙)*ffGapAdjacent b + -𝟙

/-- Rational trace pair `(r_n, r_{n+1})` for the recurrence `r_{n+2} = 2c r_{n+1} − r_n`. -/
def c109TraceStep (c : QStar) (p : QStar × QStar) : QStar × QStar := (p.2, (c+c)*p.2 + -p.1)

def c109Trace (c : QStar) (n : TreeN) : QStar × QStar :=
  UnaryPath.iterate (c109TraceStep c) n (𝟙, c)

theorem c109_coord_first (b : TreeN) :
    (ffFoilAdjacentCoord b).1 = ofQ (c109FirstCoord b) := by
  change omegaRealTwo*ofQ (ffGapAdjacent b) + -𝟙 = _
  unfold c109FirstCoord omegaRealTwo
  rw [ofQ_add,ofQ_mul,ofQ_neg,ofQ_add,ofQ_one]

theorem c109_coord_unit (b : TreeN) (c : Child (r248Arity b)) :
    r173RotationUnit (ffFoilAdjacentCoord b) :=
  r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes b c)

private theorem c109_rec_poly (a b x y : F) :
    a*(a*x + -(b*y)) + -(b*(b*x + a*y)) = (a+a)*(a*x + -(b*y)) + -((a*a+b*b)*x) := by
  let pa := PE.var TreeN.zero
  let pb := PE.var (TreeN.succ TreeN.zero)
  let px := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
  let py := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
  have hc : polyCheck (pa*(pa*px + -(pb*py)) + -(pb*(pb*px + pa*py)))
      ((pa+pa)*(pa*px + -(pb*py)) + -((pa*pa+pb*pb)*px)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a,b,x,y]) hc

theorem c109_power_first_rec (q : r173RotationCoord) (hu : r173RotationUnit q) (n : TreeN) :
    (r240Powers q (s (s n))).1 = (q.1+q.1)*(r240Powers q (s n)).1 + -(r240Powers q n).1 := by
  change q.1*(q.1*(r240Powers q n).1 + -(q.2*(r240Powers q n).2)) +
      -(q.2*(q.2*(r240Powers q n).1 + q.1*(r240Powers q n).2)) = _
  rw [c109_rec_poly]
  change q.1*q.1+q.2*q.2 = 𝟙 at hu
  rw [hu,one_mul]
  rfl

theorem c109_power_first_rational_pair (q : r173RotationCoord) (hu : r173RotationUnit q)
    (c : QStar) (hc : q.1 = ofQ c) (n : TreeN) :
    (r240Powers q n).1 = ofQ (c109Trace c n).1 ∧
      (r240Powers q (s n)).1 = ofQ (c109Trace c n).2 := by
  induction n with
  | nil =>
    refine ⟨rfl,?_⟩
    show (r240Powers q TreeN.one).1 = ofQ c
    rw [r240_power_one]
    exact hc
  | cons d n ih =>
    cases d
    refine ⟨ih.2,?_⟩
    change (r240Powers q (s (s n))).1 = ofQ ((c+c)*(c109Trace c n).2 + -(c109Trace c n).1)
    rw [c109_power_first_rec q hu n,ih.1,ih.2,hc,ofQ_add,ofQ_mul,ofQ_neg,ofQ_add]

/-- Every actual foil power has a rational first coordinate. -/
theorem c109_power_first_rational (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) :
    (r240Powers (ffFoilAdjacentCoord b) n).1 = ofQ (c109Trace (c109FirstCoord b) n).1 :=
  (c109_power_first_rational_pair _ (c109_coord_unit b c) _ (c109_coord_first b) n).1

private theorem c109_double_square_poly (x y : F) :
    (x+x)*(x+x) = (x*x+y*y)+(x*x+y*y)+((x*x+ -(y*y))+(x*x+ -(y*y))) := by
  let px := PE.var TreeN.zero
  let py := PE.var (TreeN.succ TreeN.zero)
  have hc : polyCheck ((px+px)*(px+px))
      ((px*px+py*py)+(px*px+py*py)+((px*px+ -(py*py))+(px*px+ -(py*py)))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [x,y]) hc

private theorem c109_defect_poly (x y : F) :
    x*x + -(y*y) = (x+x)*x + -(x*x+y*y) := by
  let px := PE.var TreeN.zero
  let py := PE.var (TreeN.succ TreeN.zero)
  have hc : polyCheck (px*px + -(py*py)) ((px+px)*px + -(px*px+py*py)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [x,y]) hc

private theorem c109_defect_square_poly (r : QStar) :
    (r+r)*(r+r) = ((r+r)*r + -𝟙) + ((r+r)*r + -𝟙) + (𝟙+𝟙) := by
  let pr := PE.var TreeN.zero
  have hc : polyCheck ((pr+pr)*(pr+pr)) (((pr+pr)*pr + -PE.one) + ((pr+pr)*pr + -PE.one) + (PE.one+PE.one)) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [r]) hc

/-- **Mirror defect is a nonzero rational**: for every finite `n`, `x_n² − y_n² = 2 r_n² − 1`
with `r_n` rational and `2 r_n² − 1 ≠ 0`. -/
theorem c109_mirror_defect_rational (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) :
    let z := r240Powers (ffFoilAdjacentCoord b) n
    let r := (c109Trace (c109FirstCoord b) n).1
    z.1*z.1 + -(z.2*z.2) = ofQ ((r+r)*r + -𝟙) ∧ (r+r)*r + -𝟙 ≠ 𝟘 := by
  dsimp only
  have hz : r173RotationUnit (r240Powers (ffFoilAdjacentCoord b) n) := by
    induction n with
    | nil => exact r173Rotation_one_unit
    | cons d n ih =>
      cases d
      exact r173Rotation_mul_unit _ _ (c109_coord_unit b c) ih
  change (r240Powers (ffFoilAdjacentCoord b) n).1*(r240Powers (ffFoilAdjacentCoord b) n).1 +
    (r240Powers (ffFoilAdjacentCoord b) n).2*(r240Powers (ffFoilAdjacentCoord b) n).2 = 𝟙 at hz
  constructor
  · rw [c109_defect_poly,hz,c109_power_first_rational b c n,← ofQ_add,← ofQ_mul,← ofQ_one,
      ← ofQ_neg,← ofQ_add]
  · intro he
    apply LocalStar.FiveSq.p3ep_two_not_square ((c109Trace (c109FirstCoord b) n).1 +
      (c109Trace (c109FirstCoord b) n).1)
    rw [c109_defect_square_poly,he,add_zero,zero_add]

/-- Consequently no finite exact mirror alignment `x_n² = y_n²`. -/
theorem c109_no_finite_mirror (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) :
    let z := r240Powers (ffFoilAdjacentCoord b) n
    z.1*z.1 ≠ z.2*z.2 := by
  dsimp only
  intro he
  obtain ⟨h1,h2⟩ := c109_mirror_defect_rational b c n
  rw [he,add_neg_cancel,← ofQ_zero] at h1
  exact h2 (ofQ_injective h1).symm

private theorem c109_rat_ne_zero_cases (e : QStar) (he : e ≠ 𝟘) : e < 𝟘 ∨ 𝟘 < e := by
  cases TOField.lt_or_le e 𝟘 with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (TOField.lt_of_le_of_ne h (fun h' => he h'.symm))

/-- The mirror defect is apart from zero (constructive strengthening). -/
theorem c109_mirror_defect_apart (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) :
    let z := r240Powers (ffFoilAdjacentCoord b) n
    RApart (z.1*z.1 + -(z.2*z.2)) 𝟘 := by
  dsimp only
  obtain ⟨h1,h2⟩ := c109_mirror_defect_rational b c n
  rw [h1,← ofQ_zero]
  cases c109_rat_ne_zero_cases _ h2 with
  | inl h => exact Or.inl (ofQ_lt_ofQ h)
  | inr h => exact Or.inr (ofQ_lt_ofQ h)

private theorem c109_product_poly (x y h : F) :
    (((x+y)*(x+y))*h)*(((x+ -y)*(x+ -y))*h) = ((x*x + -(y*y))*(x*x + -(y*y)))*(h*h) := by
  let px := PE.var TreeN.zero
  let py := PE.var (TreeN.succ TreeN.zero)
  let ph := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
  have hc : polyCheck ((((px+py)*(px+py))*ph)*(((px+ -py)*(px+ -py))*ph))
      (((px*px + -(py*py))*(px*px + -(py*py)))*(ph*ph)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [x,y,h]) hc

theorem c109_half_pos : (𝟘 : F) < c109Half := by
  unfold c109Half
  rw [← ofQ_zero]
  exact ofQ_lt_ofQ (TOField.inv_pos (lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one)))

/-- **No finite exclusive record from the axis**: the actual axis chart `C(1,0)`, evolved by
`n` actual adjacent foil ticks and then fed and protected (horizon `s m`), stores two register
energies with strictly positive product; both registers are apart from zero. -/
theorem c109_axis_fed_records_both_lit (g : FFLateralSite) (h : g.arity = o)
    (b f m n : TreeN) (c : Child (r248Arity b)) :
    let p := ffFoilFeederAnchor g
    let z := r240Powers (ffFoilAdjacentCoord b) n
    let EL := E p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g false) (c109State g b f m c z.1 z.2))
    let ER := E p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g true) (c109State g b f m c z.1 z.2))
    omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (s b) [c]) n
        (ffFoilAdjacentChart p b c 𝟙 𝟘) = ffFoilAdjacentChart p b c z.1 z.2 ∧
      𝟘 < EL*ER ∧ RApart EL 𝟘 ∧ RApart ER 𝟘 := by
  dsimp only
  have hit := ff_foil_adjacent_actual_iterate (ffFoilFeederAnchor g) b c n 𝟙 𝟘
  dsimp only at hit
  rw [show ((𝟙 : F),(𝟘 : F)) = r173RotationOne from rfl,r173Rotation_mul_one] at hit
  obtain ⟨hl,hr⟩ := c109_feeder_register_energies g h b f m c
    (r240Powers (ffFoilAdjacentCoord b) n).1 (r240Powers (ffFoilAdjacentCoord b) n).2
  have hprod : 𝟘 < (((r240Powers (ffFoilAdjacentCoord b) n).1+(r240Powers (ffFoilAdjacentCoord b) n).2)*
      ((r240Powers (ffFoilAdjacentCoord b) n).1+(r240Powers (ffFoilAdjacentCoord b) n).2))*c109Half *
      ((((r240Powers (ffFoilAdjacentCoord b) n).1+ -(r240Powers (ffFoilAdjacentCoord b) n).2)*
      ((r240Powers (ffFoilAdjacentCoord b) n).1+ -(r240Powers (ffFoilAdjacentCoord b) n).2))*c109Half) := by
    rw [c109_product_poly]
    apply TreeR.mul_pos _ (TreeR.mul_pos c109_half_pos c109_half_pos)
    have ha := c109_mirror_defect_apart b c n
    dsimp only at ha
    cases ha with
    | inl hneg =>
      have hn : 𝟘 < -((r240Powers (ffFoilAdjacentCoord b) n).1*(r240Powers (ffFoilAdjacentCoord b) n).1 +
          -((r240Powers (ffFoilAdjacentCoord b) n).2*(r240Powers (ffFoilAdjacentCoord b) n).2)) := by
        have := TreeR.add_lt_add_right (-((r240Powers (ffFoilAdjacentCoord b) n).1*(r240Powers (ffFoilAdjacentCoord b) n).1 +
          -((r240Powers (ffFoilAdjacentCoord b) n).2*(r240Powers (ffFoilAdjacentCoord b) n).2))) hneg
        rwa [add_neg_cancel,zero_add] at this
      have hm := TreeR.mul_pos hn hn
      rwa [neg_mul,mul_neg,neg_neg] at hm
    | inr hpos => exact TreeR.mul_pos hpos hpos
  refine ⟨hit,?_,?_,?_⟩
  · rw [hl,hr]; exact hprod
  · rw [hl]
    exact TreeR.apart_of_apart_mul_left (Or.inr hprod)
  · rw [hr]
    exact TreeR.apart_of_apart_mul_right (Or.inr hprod)

end LocalStar.Rootless
