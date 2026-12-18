import Phase3_0212.C109Trace
import Rootless_Global.G587ConstructiveSqrtSeven
import Phase3_0212.ThreeSevenNonsquare
import Phase3_0212.ComplementaryCounter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.PaperFNativeBinary

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "S" => r162SqrtSevenReal
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)
abbrev Quad := Q × Q

def halfQ : Q := ffDRPResidueHalf
def quarterQ : Q := eps (s TreeN.one)
def threeQuarterQ : Q := quarterQ + halfQ

theorem sevenQ_agree : r162SevenQ = LocalStar.CNNA27.sevenQ := by
  rw [r162SevenQ_eq_natCast]
  unfold LocalStar.CNNA27.sevenQ LocalStar.CNNA27.threeQ LocalStar.FiveSq.fourS
  change 𝟙 + (𝟙 + (𝟙 + (𝟙 + (𝟙 + (𝟙 + (𝟙 + 𝟘)))))) = _
  simp only [← add_assoc, add_zero]

theorem sqrtSeven_irrational (q : Q) : S ≠ ofQ q := by
  intro h
  have hs := r162SqrtSevenReal_square
  rw [h, ← ofQ_mul, sevenQ_agree] at hs
  exact LocalStar.CNNA27.seven_not_square q (ofQ_injective hs)

def eval (z : Quad) : F := ofQ z.1 + ofQ z.2 * S

def qadd (a b : Quad) : Quad := (a.1+b.1, a.2+b.2)
def qneg (a : Quad) : Quad := (-a.1, -a.2)
def qconst (a : Q) : Quad := (a,𝟘)

theorem eval_const (a : Q) : eval (qconst a) = ofQ a := by
  unfold eval qconst
  simp only [ofQ_zero, zero_mul, add_zero]

theorem eval_add (a b : Quad) : eval (qadd a b) = eval a + eval b := by
  unfold eval qadd
  simp only [ofQ_add, right_distrib, add_add_add_comm]

theorem eval_neg (a : Quad) : eval (qneg a) = -eval a := by
  unfold eval qneg
  simp only [ofQ_neg, neg_mul, neg_add]

private theorem sq_interchange {K : Type} [CRing K] (a b : K) :
    (a*b)*(a*b) = (a*a)*(b*b) := by
  let A := PE.var o
  let B := PE.var (s o)
  exact polyCheck_sound (lookup [a,b]) (show polyCheck ((A*B)*(A*B)) ((A*A)*(B*B)) = true from by decide +kernel)

private theorem square_mul_sqrt (b : Q) :
    (ofQ b*S)*(ofQ b*S) = ofQ (b*b*r162SevenQ) := by
  rw [sq_interchange, r162SqrtSevenReal_square, ← ofQ_mul, ← ofQ_mul]

private theorem neg_nonneg (x : F) (h : x ≤ 𝟘) : 𝟘 ≤ -x := by
  rw [TreeR.le_def, zero_add] at h
  rw [TreeR.le_def, neg_zero, add_zero]
  exact h

private theorem sum_nonneg (x y : F) : (𝟘 ≤ x+y) ↔ (-x ≤ y) := by
  rw [TreeR.le_def, neg_zero, add_zero, TreeR.le_def, neg_neg, add_comm y x]

private theorem sq_mono (x y : F) (hx : 𝟘 ≤ x) (h : x ≤ y) : x*x ≤ y*y := by
  have hy := TreeR.le_trans hx h
  have h1 := TreeR.mul_le_mul_of_nonneg_left hx h
  have h2 := TreeR.mul_le_mul_of_nonneg_left hy h
  rw [mul_comm x y] at h1
  exact TreeR.le_trans h1 h2

private theorem mixed_left (a b : Q) (ha : a ≤ 𝟘) (hb : 𝟘 ≤ b) :
    (𝟘 ≤ eval (a,b)) ↔ (a*a ≤ b*b*r162SevenQ) := by
  have hA : (𝟘 : F) ≤ -ofQ a := neg_nonneg _ (by rw [← ofQ_zero]; exact ofQ_le_ofQ ha)
  have hB : (𝟘 : F) ≤ ofQ b*S := r84C_mul_nonneg
    (by rw [← ofQ_zero]; exact ofQ_le_ofQ hb) (TreeR.le_of_lt r162SqrtSevenReal_pos)
  change (𝟘 ≤ ofQ a + ofQ b*S) ↔ _
  rw [sum_nonneg]
  constructor
  · intro h
    have hh := sq_mono _ _ hA h
    rw [r67C_id7, ← ofQ_mul, square_mul_sqrt] at hh
    exact le_of_ofQ_le hh
  · intro h
    apply r67C_le_of_sq_le _ _ hB
    rw [r67C_id7, ← ofQ_mul, square_mul_sqrt]
    exact ofQ_le_ofQ h

private theorem mixed_right (a b : Q) (ha : 𝟘 ≤ a) (hb : b ≤ 𝟘) :
    (𝟘 ≤ eval (a,b)) ↔ (b*b*r162SevenQ ≤ a*a) := by
  have hA : (𝟘 : F) ≤ ofQ a := by rw [← ofQ_zero]; exact ofQ_le_ofQ ha
  have hn : (𝟘 : F) ≤ -ofQ b := neg_nonneg _ (by rw [← ofQ_zero]; exact ofQ_le_ofQ hb)
  have hB : (𝟘 : F) ≤ -(ofQ b*S) := by
    rw [← neg_mul]; exact r84C_mul_nonneg hn (TreeR.le_of_lt r162SqrtSevenReal_pos)
  change (𝟘 ≤ ofQ a + ofQ b*S) ↔ _
  rw [add_comm, sum_nonneg]
  constructor
  · intro h
    have hh := sq_mono _ _ hB h
    rw [r67C_id7, square_mul_sqrt, ← ofQ_mul] at hh
    exact le_of_ofQ_le hh
  · intro h
    apply r67C_le_of_sq_le _ _ hA
    rw [r67C_id7, square_mul_sqrt, ← ofQ_mul]
    exact ofQ_le_ofQ h

def decideNonneg (z : Quad) : Decidable (𝟘 ≤ eval z) := by
  let a := z.1
  let b := z.2
  change Decidable (𝟘 ≤ eval (a,b))
  by_cases ha : 𝟘 ≤ a
  · by_cases hb : 𝟘 ≤ b
    · apply isTrue
      change 𝟘 ≤ ofQ a + ofQ b*S
      have hA : (𝟘 : F) ≤ ofQ a := by rw [← ofQ_zero]; exact ofQ_le_ofQ ha
      have hB : (𝟘 : F) ≤ ofQ b*S := r84C_mul_nonneg
        (by rw [← ofQ_zero]; exact ofQ_le_ofQ hb) (TreeR.le_of_lt r162SqrtSevenReal_pos)
      have h := TreeR.add_le_add hA hB
      rwa [zero_add] at h
    · exact decidable_of_iff (b*b*r162SevenQ ≤ a*a) (mixed_right a b ha (TOField.le_of_lt hb)).symm
  · by_cases hb : 𝟘 ≤ b
    · exact decidable_of_iff (a*a ≤ b*b*r162SevenQ) (mixed_left a b (TOField.le_of_lt ha) hb).symm
    · apply isFalse
      intro h
      have hA : ofQ a < (𝟘 : F) := by rw [← ofQ_zero]; exact ofQ_lt_ofQ ha
      have hB : ofQ b*S < (𝟘 : F) := by
        have hbr : ofQ b < (𝟘 : F) := by rw [← ofQ_zero]; exact ofQ_lt_ofQ hb
        have hmul := TreeR.mul_lt_mul_of_pos_left r162SqrtSevenReal_pos hbr
        rw [mul_zero, mul_comm S] at hmul
        exact hmul
      have ht := TreeR.add_lt_add_right (ofQ b*S) hA
      rw [zero_add] at ht
      exact TreeR.not_lt_of_le h (TreeR.lt_trans ht hB)

theorem eval_injective_zero (a b : Q) (h : eval (a,b) = 𝟘) : a = 𝟘 ∧ b = 𝟘 := by
  by_cases hb : b ≤ 𝟘
  · by_cases hb' : 𝟘 ≤ b
    · have h0 := TOField.le_antisymm hb hb'
      refine ⟨?_,h0⟩
      change ofQ a + ofQ b*S = 𝟘 at h
      rw [h0,ofQ_zero,zero_mul,add_zero,← ofQ_zero] at h
      exact ofQ_injective h
    · have hn : b ≠ 𝟘 := TOField.ne_of_lt hb'
      exfalso
      apply sqrtSeven_irrational (inv b * -a)
      change ofQ a + ofQ b*S = 𝟘 at h
      have hh := congrArg (fun x : F => -ofQ a+x) h
      rw [← add_assoc,neg_add_cancel,zero_add,add_zero] at hh
      have hi := congrArg (fun x : F => ofQ (inv b)*x) hh
      rw [← mul_assoc,← ofQ_mul,inv_mul_cancel' hn,ofQ_one,one_mul,← ofQ_neg,← ofQ_mul] at hi
      exact hi
  · have hn : b ≠ 𝟘 := Ne.symm (TOField.ne_of_lt hb)
    exfalso
    apply sqrtSeven_irrational (inv b * -a)
    change ofQ a + ofQ b*S = 𝟘 at h
    have hh := congrArg (fun x : F => -ofQ a+x) h
    rw [← add_assoc,neg_add_cancel,zero_add,add_zero] at hh
    have hi := congrArg (fun x : F => ofQ (inv b)*x) hh
    rw [← mul_assoc,← ofQ_mul,inv_mul_cancel' hn,ofQ_one,one_mul,← ofQ_neg,← ofQ_mul] at hi
    exact hi

theorem quarter_double : quarterQ+quarterQ = halfQ := eps_succ_add TreeN.one

theorem half_double : halfQ+halfQ = 𝟙 := ff_ew_half_facts.1

theorem quarter_pos : (𝟘 : Q) < quarterQ := eps_pos _

theorem quarter_lt_one : quarterQ < (𝟙 : Q) :=
  TOField.lt_trans (eps_succ_lt TreeN.one) ff_ew_half_facts.2.2

theorem threeQuarter_pos : (𝟘 : Q) < threeQuarterQ :=
  TOField.lt_trans quarter_pos (TOField.lt_add_of_pos_right ff_ew_half_facts.2.1)

theorem threeQuarter_lt_one : threeQuarterQ < (𝟙 : Q) := by
  unfold threeQuarterQ
  rw [← half_double]
  exact TOField.add_lt_add_right halfQ (eps_succ_lt TreeN.one)

theorem quarter_complement : quarterQ+threeQuarterQ = 𝟙 := by
  unfold threeQuarterQ
  rw [← add_assoc,quarter_double,half_double]

theorem halfR_agree : ofQ halfQ = c109Half := by
  unfold halfQ ffDRPResidueHalf eps c109Half
  congr 1

theorem binary_lambda : ffGapAdjacent o = eps (s (s TreeN.one)) := by
  unfold ffGapAdjacent
  rw [p3cy_adjacent_lambda_exact]
  change inv (r249P o)*inv (r249P o)*(natCast (K := Q) TreeN.one*inv (r249P o)) = _
  rw [natCast_one,one_mul]
  have h : inv (r249P o) = halfQ := by
    rfl
  rw [h]
  change eps (K := Q) TreeN.one * eps TreeN.one * eps TreeN.one = _
  rw [← eps_add TreeN.one TreeN.one]
  exact (eps_add (s TreeN.one) TreeN.one).symm

def phaseC : Q := -threeQuarterQ

theorem binary_first : (ffFoilAdjacentCoord o).1 = ofQ phaseC := by
  rw [c109_coord_first]
  apply congrArg ofQ
  unfold c109FirstCoord phaseC
  rw [binary_lambda, right_distrib,one_mul,eps_succ_add]
  rw [show (eps (K := Q) (s TreeN.one)) = quarterQ from rfl, ← quarter_complement]
  rw [neg_add,← add_assoc,add_neg_cancel,zero_add]

private theorem phase_norm_poly (q : Q) :
    (-(q+(q+q)))*(-(q+(q+q))) + q*q*r162SevenQ =
      ((q+q)+(q+q))*((q+q)+(q+q)) := by
  let X := PE.var o
  let U := PE.one
  unfold r162SevenQ r162ThreeQ
  exact polyCheck_sound (lookup [q]) (show polyCheck
    ((-(X+(X+X)))*(-(X+(X+X))) + X*X*((U+U+U)*(U+U+U)+ -(U+U)))
    (((X+X)+(X+X))*((X+X)+(X+X))) = true from by decide +kernel)

theorem phase_coeff_norm : phaseC*phaseC + quarterQ*quarterQ*r162SevenQ = 𝟙 := by
  unfold phaseC threeQuarterQ
  rw [← quarter_double,phase_norm_poly,quarter_double,half_double,mul_one]

theorem binary_second (c : Child (r248Arity o)) :
    (ffFoilAdjacentCoord o).2 = ofQ quarterQ*S := by
  have hn := c109_coord_unit o c
  change (ffFoilAdjacentCoord o).1*(ffFoilAdjacentCoord o).1 +
    (ffFoilAdjacentCoord o).2*(ffFoilAdjacentCoord o).2 = 𝟙 at hn
  rw [binary_first,← ofQ_mul] at hn
  have hh := congrArg (fun q : Q => ofQ q) phase_coeff_norm
  rw [ofQ_add,ofQ_one,← square_mul_sqrt] at hh
  have he := add_left_cancel (hn.trans hh.symm)
  apply r83C_nonneg_square_root_unique _ _ _ _ he
  · change 𝟘 ≤ omegaRealTwo*(ffFoilAdjacentNormalizer o*((𝟙 + -ofQ (ffGapAdjacent o))*ofQ (ffGapAdjacent o)))
    have hd := ff_foil_adjacent_defect_pos o c
    have hD : (𝟘 : F) ≤ (𝟙 + -ofQ (ffGapAdjacent o))*ofQ (ffGapAdjacent o) := by
      rw [← ofQ_one,← ofQ_neg,← ofQ_add,← ofQ_mul,← ofQ_zero]
      exact ofQ_le_ofQ (TOField.le_of_lt hd)
    apply r84C_mul_nonneg
    · unfold omegaRealTwo
      have h := TreeR.add_le_add (TreeR.le_of_lt (TreeR.zero_lt_one (K := Q))) (TreeR.le_of_lt (TreeR.zero_lt_one (K := Q)))
      rwa [zero_add] at h
    · exact r84C_mul_nonneg (r84C_sqrtR_nonneg _) hD
  · exact r84C_mul_nonneg (by rw [← ofQ_zero]; exact ofQ_le_ofQ (TOField.le_of_lt quarter_pos))
      (TreeR.le_of_lt r162SqrtSevenReal_pos)

def phaseStep (z : Q × Q) : Q × Q :=
  (phaseC*z.1 + -(quarterQ*r162SevenQ*z.2), quarterQ*z.1+phaseC*z.2)

def phaseOrbit : TreeN → Q × Q
  | [] => (𝟙,𝟘)
  | _::n => phaseStep (phaseOrbit n)

def phasePoint (z : Q × Q) : r173RotationCoord := (ofQ z.1,ofQ z.2*S)

private theorem pair_prod (a b t : F) : (a*t)*(b*t) = (a*b)*(t*t) := by
  let A := PE.var o
  let B := PE.var (s o)
  let T := PE.var (s (s o))
  exact polyCheck_sound (lookup [a,b,t]) (show polyCheck ((A*T)*(B*T)) ((A*B)*(T*T)) = true from by decide +kernel)

theorem phaseStep_native (c : Child (r248Arity o)) (z : Q × Q) :
    phasePoint (phaseStep z) = r173RotationMul (ffFoilAdjacentCoord o) (phasePoint z) := by
  apply Prod.ext
  · change ofQ (phaseC*z.1 + -(quarterQ*r162SevenQ*z.2)) =
      (ffFoilAdjacentCoord o).1*ofQ z.1 + -((ffFoilAdjacentCoord o).2*(ofQ z.2*S))
    rw [binary_first,binary_second c,ofQ_add,ofQ_neg,ofQ_mul,ofQ_mul,ofQ_mul,pair_prod,r162SqrtSevenReal_square]
    rw [mul_right_comm (ofQ quarterQ) (ofQ r162SevenQ) (ofQ z.2)]
  · change ofQ (quarterQ*z.1+phaseC*z.2)*S =
      (ffFoilAdjacentCoord o).2*ofQ z.1 + (ffFoilAdjacentCoord o).1*(ofQ z.2*S)
    rw [binary_first,binary_second c,ofQ_add,ofQ_mul,ofQ_mul,right_distrib,
      mul_right_comm (ofQ quarterQ) (ofQ z.1) S, mul_assoc (ofQ phaseC)]

theorem phase_power (c : Child (r248Arity o)) (n : TreeN) :
    phasePoint (phaseOrbit n) = r240Powers (ffFoilAdjacentCoord o) n := by
  induction n with
  | nil =>
    change (ofQ (𝟙 : Q),ofQ (𝟘 : Q)*S) = r173RotationOne
    rw [ofQ_one,ofQ_zero,zero_mul]
    rfl
  | cons d n ih =>
    cases d
    change phasePoint (phaseStep (phaseOrbit n)) = r240Powers (ffFoilAdjacentCoord o) (s n)
    rw [phaseStep_native c,ih,r240_power_succ]

theorem phase_unit (c : Child (r248Arity o)) (n : TreeN) : r173RotationUnit (phasePoint (phaseOrbit n)) := by
  rw [phase_power c]
  induction n with
  | nil => exact r173Rotation_one_unit
  | cons d n ih =>
    cases d
    exact r173Rotation_mul_unit _ _ (c109_coord_unit o c) ih

theorem phase_actual_read (p : OmegaNode o) (c : Child (r248Arity o)) (n : TreeN) :
    ffFoilAdjacentRead p o c (omegaHaarCompletion_responseIterate p (r249Base p o)
      (r249Deep p o (s o) [c]) n (ffFoilAdjacentChart p o c 𝟙 𝟘)) =
      phasePoint (phaseOrbit n) := by
  rw [ff_foil_adjacent_actual_read]
  change r173RotationMul (r240Powers (ffFoilAdjacentCoord o) n) r173RotationOne = _
  rw [r173Rotation_mul_one,phase_power c]

def weight (n : TreeN) : Quad := (halfQ,(phaseOrbit n).1*(phaseOrbit n).2)
def counterWeight (n : TreeN) : Quad := (halfQ,-((phaseOrbit n).1*(phaseOrbit n).2))

theorem weights_complement (n : TreeN) : qadd (weight n) (counterWeight n) = qconst 𝟙 := by
  unfold qadd weight counterWeight qconst
  simp only [half_double,add_neg_cancel]

theorem weight_eval (n : TreeN) :
    eval (weight n) = c109Half + (phasePoint (phaseOrbit n)).1*(phasePoint (phaseOrbit n)).2 := by
  unfold eval weight phasePoint
  simp only [halfR_agree,ofQ_mul,mul_assoc]

private theorem left_square_polarization (x y k : F) :
    ((x+y)*(x+y))*k = (x*x+y*y)*k+(x*y)*(k+k) := by
  let X := PE.var o
  let Y := PE.var (s o)
  let K := PE.var (s (s o))
  exact polyCheck_sound (lookup [x,y,k]) (show polyCheck
    (((X+Y)*(X+Y))*K) (((X*X+Y*Y)*K)+(X*Y)*(K+K)) = true from by decide +kernel)

theorem weight_square (c : Child (r248Arity o)) (n : TreeN) :
    let z := phasePoint (phaseOrbit n)
    eval (weight n) = ((z.1+z.2)*(z.1+z.2))*c109Half := by
  dsimp only
  rw [weight_eval,left_square_polarization]
  have h := phase_unit c n
  change (phasePoint (phaseOrbit n)).1*(phasePoint (phaseOrbit n)).1+
    (phasePoint (phaseOrbit n)).2*(phasePoint (phaseOrbit n)).2 = 𝟙 at h
  rw [h,c109_half_double,one_mul,mul_one]

theorem binary_register_weight (g : FFLateralSite) (hg : g.arity = o)
    (f m : TreeN) (c : Child (r248Arity o)) (n : TreeN) :
    let p := ffFoilFeederAnchor g
    let z := r240Powers (ffFoilAdjacentCoord o) n
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p
      (ffDRPRegisterCut g false) (c109State g o f m c z.1 z.2)) = eval (weight n) := by
  dsimp only
  rw [← phase_power c, (c109_feeder_register_energies g hg o f m c _ _).1, weight_square c]

theorem weights_nonneg (c : Child (r248Arity o)) (n : TreeN) :
    𝟘 ≤ eval (weight n) ∧ 𝟘 ≤ eval (counterWeight n) := by
  have hp : (𝟘 : F) ≤ c109Half := by rw [← halfR_agree,← ofQ_zero]; exact ofQ_le_ofQ (TOField.le_of_lt ff_ew_half_facts.2.1)
  have hl := weight_square c n
  refine ⟨by rw [hl]; exact r84C_mul_nonneg (omegaReal_square_nonneg _) hp,?_⟩
  let z := phasePoint (phaseOrbit n)
  have h := phase_unit c n
  change z.1*z.1+z.2*z.2 = 𝟙 at h
  have hr : eval (counterWeight n) = ((z.1+ -z.2)*(z.1+ -z.2))*c109Half := by
    rw [left_square_polarization, r67C_id7,h,c109_half_double,one_mul,mul_one,mul_neg]
    unfold eval counterWeight z phasePoint
    simp only [halfR_agree,ofQ_neg,ofQ_mul,neg_mul,mul_assoc]
  rw [hr]
  exact r84C_mul_nonneg (omegaReal_square_nonneg _) hp

def weightPrefix (w : TreeN → Quad) : TreeN → Quad
  | [] => qconst 𝟘
  | _::n => qadd (weightPrefix w n) (w n)

theorem prefix_first (n : TreeN) : (weightPrefix weight n).1 = cn n * halfQ := by
  induction n with
  | nil => change (𝟘 : Q) = 𝟘*halfQ; rw [zero_mul]
  | cons d n ih =>
    cases d
    change (weightPrefix weight n).1 + halfQ = (𝟙+cn n)*halfQ
    rw [ih,right_distrib,one_mul,add_comm]

private theorem half_nat_double (k : TreeN) : cn (k+k)*halfQ = cn k := by
  rw [natCast_add,right_distrib,← left_distrib,half_double,mul_one]

private theorem half_nat_odd (k : TreeN) : cn (s (k+k))*halfQ = cn k+halfQ := by
  change (𝟙+cn (k+k))*halfQ = _
  rw [right_distrib,one_mul,half_nat_double,add_comm]

theorem quarter_noncollision_rat (seed : Q) (hs : seed = quarterQ ∨ seed = threeQuarterQ)
    (n k : TreeN) : seed+cn n*halfQ ≠ cn k := by
  obtain ⟨j,hj⟩ := LocalStar.FiveSq.tn_parity n
  rcases hj with hj | hj
  · rw [hj,half_nat_double,add_comm]
    rcases hs with rfl | rfl
    · exact ff_ew_no_count_between j k _ quarter_pos quarter_lt_one
    · exact ff_ew_no_count_between j k _ threeQuarter_pos threeQuarter_lt_one
  · rw [hj,half_nat_odd,add_left_comm seed (cn j)]
    rcases hs with rfl | rfl
    · exact ff_ew_no_count_between j k _ threeQuarter_pos threeQuarter_lt_one
    · unfold threeQuarterQ
      rw [add_assoc quarterQ halfQ halfQ,half_double,add_comm quarterQ (𝟙 : Q),← add_assoc,← natCast_one,← natCast_add]
      exact ff_ew_no_count_between (j+TreeN.one) k _ quarter_pos quarter_lt_one

theorem quarter_noncollision (seed : Q) (hs : seed = quarterQ ∨ seed = threeQuarterQ)
    (n k : TreeN) : ofQ seed + eval (weightPrefix weight n) ≠ ofQ (cn k) := by
  intro h
  have hh := congrArg (fun x : F => x + -ofQ (cn k)) h
  rw [add_neg_cancel] at hh
  change ofQ seed + (ofQ (weightPrefix weight n).1 + ofQ (weightPrefix weight n).2*S) + -ofQ (cn k) = 𝟘 at hh
  rw [← add_assoc,← ofQ_add,add_right_comm,← ofQ_neg,← ofQ_add] at hh
  have hk := (eval_injective_zero _ _ hh).1
  have hq := congrArg (fun x : Q => x+cn k) hk
  rw [add_assoc,neg_add_cancel,add_zero,zero_add,prefix_first] at hq
  exact quarter_noncollision_rat seed hs n k hq

private theorem natCast_zero_local : cn o = 𝟘 := rfl

def decideGEOne (z : Quad) : Decidable (𝟙 ≤ eval z) := by
  let t := qadd z (qconst (-𝟙))
  letI := decideNonneg t
  exact decidable_of_iff (𝟘 ≤ eval t) (by
    rw [eval_add,eval_const,ofQ_neg,ofQ_one,TreeR.le_def,neg_zero,add_zero,TreeR.le_def])

def countStep (r a : Quad) : TreeN × Quad :=
  let t := qadd r a
  letI := decideGEOne t
  if 𝟙 ≤ eval t then (TreeN.one,qadd t (qconst (-𝟙))) else (o,t)

theorem countStep_ledger (r a : Quad) :
    ofQ (cn (countStep r a).1) + eval (countStep r a).2 = eval r + eval a := by
  unfold countStep
  letI := decideGEOne (qadd r a)
  by_cases h : 𝟙 ≤ eval (qadd r a)
  · rw [ite_eq_left h]
    change ofQ (cn TreeN.one) + eval (qadd (qadd r a) (qconst (-𝟙))) = _
    rw [natCast_one,ofQ_one,eval_add,eval_const,ofQ_neg,ofQ_one,
      ← add_assoc,add_comm (𝟙 : F),add_assoc,add_neg_cancel,add_zero,eval_add]
  · rw [ite_eq_right h]
    change ofQ (cn o) + eval (qadd r a) = _
    rw [natCast_zero_local,ofQ_zero,zero_add,eval_add]

def run (seed : Q) (w : TreeN → Quad) : TreeN → TreeN × Quad
  | [] => (o,qconst seed)
  | _::n =>
    let t := run seed w n
    let u := countStep t.2 (w n)
    (t.1+u.1,u.2)

theorem run_ledger (seed : Q) (w : TreeN → Quad) (n : TreeN) :
    ofQ (cn (run seed w n).1) + eval (run seed w n).2 =
      ofQ seed + eval (weightPrefix w n) := by
  induction n with
  | nil =>
    change ofQ (cn o) + eval (qconst seed) = ofQ seed + eval (qconst 𝟘)
    rw [natCast_zero_local,eval_const,eval_const,ofQ_zero,zero_add,add_zero]
  | cons d n ih =>
    cases d
    let t := run seed w n
    let u := countStep t.2 (w n)
    change ofQ (cn (t.1+u.1)) + eval u.2 = ofQ seed + eval (qadd (weightPrefix w n) (w n))
    rw [natCast_add,ofQ_add,add_assoc,countStep_ledger,← add_assoc,ih,eval_add,add_assoc]

theorem next_threshold_noncollision (seed : Q) (hs : seed = quarterQ ∨ seed = threeQuarterQ)
    (n : TreeN) : eval (qadd (run seed weight n).2 (weight n)) ≠ 𝟙 := by
  intro h
  have hl := run_ledger seed weight n
  have hh := congrArg (fun x : F => x + eval (weight n)) hl
  change ofQ (cn (run seed weight n).1) + eval (run seed weight n).2 + eval (weight n) =
    ofQ seed + eval (weightPrefix weight n) + eval (weight n) at hh
  rw [add_assoc,add_assoc,← eval_add,← eval_add,h,← ofQ_one,← ofQ_add,← natCast_one,← natCast_add] at hh
  exact quarter_noncollision seed hs (s n) ((run seed weight n).1+TreeN.one) hh.symm

private theorem le_shift (x y t : F) (h : x+t ≤ y+t) : x ≤ y := by
  rw [TreeR.le_def,add_sub_add_right] at h
  exact h

private theorem le_two_left {x y : F} (h : x+y = 𝟙+𝟙) (hy : 𝟙 ≤ y) : x ≤ 𝟙 := by
  apply le_shift x 𝟙 y
  rw [h]
  exact TreeR.add_le_add_left 𝟙 hy

private theorem ge_two_right {x y : F} (h : x+y = 𝟙+𝟙) (hx : x ≤ 𝟙) : 𝟙 ≤ y := by
  apply le_shift 𝟙 y x
  rw [add_comm y x,h,add_comm (𝟙 : F) x]
  exact TreeR.add_le_add_right 𝟙 hx

private theorem below_one_of_not_ge {x : F} (h : ¬ (𝟙 ≤ x)) : x ≤ 𝟙 :=
  TreeR.le_of_not_lt (fun hx => h (TreeR.le_of_lt hx))

theorem parallel_exactly_one (r t a b : Quad)
    (hr : eval r+eval t = 𝟙) (ha : eval a+eval b = 𝟙)
    (hne : eval (qadd r a) ≠ 𝟙) :
    ((countStep r a).1 = TreeN.one ∧ (countStep t b).1 = o) ∨
    ((countStep r a).1 = o ∧ (countStep t b).1 = TreeN.one) := by
  have hsum : eval (qadd r a)+eval (qadd t b) = 𝟙+𝟙 := by
    rw [eval_add,eval_add,add_add_add_comm,hr,ha]
  letI := decideGEOne (qadd r a)
  letI := decideGEOne (qadd t b)
  by_cases h : 𝟙 ≤ eval (qadd r a)
  · have hh : ¬ (𝟙 ≤ eval (qadd t b)) := fun hh =>
      hne (TreeR.le_antisymm (le_two_left hsum hh) h)
    unfold countStep
    rw [ite_eq_left h,ite_eq_right hh]
    exact Or.inl ⟨rfl,rfl⟩
  · have hh := ge_two_right hsum (below_one_of_not_ge h)
    unfold countStep
    rw [ite_eq_right h,ite_eq_left hh]
    exact Or.inr ⟨rfl,rfl⟩

theorem parallel_residue (r t a b : Quad)
    (hr : eval r+eval t = 𝟙) (ha : eval a+eval b = 𝟙)
    (hne : eval (qadd r a) ≠ 𝟙) :
    eval (countStep r a).2+eval (countStep t b).2 = 𝟙 := by
  have hl := countStep_ledger r a
  have hh := countStep_ledger t b
  have hsum : (ofQ (cn (countStep r a).1) + eval (countStep r a).2) +
      (ofQ (cn (countStep t b).1) + eval (countStep t b).2) =
      (eval r+eval a)+(eval t+eval b) := by rw [hl,hh]
  rw [add_add_add_comm,add_add_add_comm (eval r),hr,ha] at hsum
  rcases parallel_exactly_one r t a b hr ha hne with h | h <;>
    rw [h.1,h.2,natCast_one,natCast_zero_local,ofQ_zero,ofQ_one] at hsum
  · rw [add_zero] at hsum
    exact add_left_cancel hsum
  · rw [zero_add] at hsum
    exact add_left_cancel hsum

theorem run_complement (seed : Q) (hs : seed = quarterQ ∨ seed = threeQuarterQ)
    (n : TreeN) : eval (run seed weight n).2 + eval (run (𝟙+ -seed) counterWeight n).2 = 𝟙 := by
  induction n with
  | nil =>
    change eval (qconst seed) + eval (qconst (𝟙+ -seed)) = 𝟙
    rw [eval_const,eval_const,← ofQ_add,add_left_comm,add_neg_cancel,add_zero,ofQ_one]
  | cons d n ih =>
    cases d
    change eval (countStep (run seed weight n).2 (weight n)).2 +
      eval (countStep (run (𝟙+ -seed) counterWeight n).2 (counterWeight n)).2 = 𝟙
    apply parallel_residue _ _ _ _ ih
    · rw [← eval_add,weights_complement,eval_const,ofQ_one]
    · exact next_threshold_noncollision seed hs n

theorem each_tick (seed : Q) (hs : seed = quarterQ ∨ seed = threeQuarterQ) (n : TreeN) :
    let l := countStep (run seed weight n).2 (weight n)
    let r := countStep (run (𝟙+ -seed) counterWeight n).2 (counterWeight n)
    (l.1 = TreeN.one ∧ r.1 = o) ∨ (l.1 = o ∧ r.1 = TreeN.one) := by
  dsimp only
  apply parallel_exactly_one _ _ _ _ (run_complement seed hs n)
  · rw [← eval_add,weights_complement,eval_const,ofQ_one]
  · exact next_threshold_noncollision seed hs n

theorem total_counts (seed : Q) (hs : seed = quarterQ ∨ seed = threeQuarterQ) (n : TreeN) :
    (run seed weight n).1 + (run (𝟙+ -seed) counterWeight n).1 = n := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    cases d
    change ((run seed weight n).1+(countStep (run seed weight n).2 (weight n)).1) +
      ((run (𝟙+ -seed) counterWeight n).1+(countStep (run (𝟙+ -seed) counterWeight n).2 (counterWeight n)).1) = s n
    rcases each_tick seed hs n with h | h
    · rw [h.1,h.2,TreeN.add_zero,TreeN.add_one,TreeN.succ_add,ih]
    · rw [h.1,h.2,TreeN.add_zero,TreeN.add_one,TreeN.add_succ,ih]

theorem binary_register_counterWeight (g : FFLateralSite) (hg : g.arity = o)
    (f m : TreeN) (c : Child (r248Arity o)) (n : TreeN) :
    let p := ffFoilFeederAnchor g
    let z := r240Powers (ffFoilAdjacentCoord o) n
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p
      (ffDRPRegisterCut g true) (c109State g o f m c z.1 z.2)) = eval (counterWeight n) := by
  dsimp only
  let z := r240Powers (ffFoilAdjacentCoord o) n
  have hc := c109_feeder_register_complete g hg o f m c z.1 z.2
  have hu := phase_unit c n
  rw [phase_power c] at hu
  change z.1*z.1+z.2*z.2 = 𝟙 at hu
  rw [hu,binary_register_weight g hg f m c n] at hc
  apply add_left_cancel (a := eval (weight n))
  rw [hc,← eval_add,weights_complement,eval_const,ofQ_one]

theorem weights_bounds (c : Child (r248Arity o)) (n : TreeN) :
    (𝟘 ≤ eval (weight n) ∧ eval (weight n) ≤ 𝟙) ∧
      (𝟘 ≤ eval (counterWeight n) ∧ eval (counterWeight n) ≤ 𝟙) := by
  have h := weights_nonneg c n
  have hs : eval (weight n)+eval (counterWeight n) = 𝟙 := by
    rw [← eval_add,weights_complement,eval_const,ofQ_one]
  refine ⟨⟨h.1,?_⟩,⟨h.2,?_⟩⟩
  · have hl := TreeR.add_le_add_left (eval (weight n)) h.2
    rwa [add_zero,hs] at hl
  · have hr := TreeR.add_le_add_right (eval (counterWeight n)) h.1
    rwa [zero_add,hs] at hr

theorem countStep_bounds (r a : Quad) (hr : 𝟘 ≤ eval r ∧ eval r ≤ 𝟙)
    (ha : 𝟘 ≤ eval a ∧ eval a ≤ 𝟙) :
    𝟘 ≤ eval (countStep r a).2 ∧ eval (countStep r a).2 ≤ 𝟙 := by
  let t := qadd r a
  have h0 : 𝟘 ≤ eval t := by
    rw [eval_add]
    have h := TreeR.add_le_add hr.1 ha.1
    rwa [zero_add] at h
  have h2 : eval t ≤ 𝟙+𝟙 := by rw [eval_add]; exact TreeR.add_le_add hr.2 ha.2
  unfold countStep
  letI := decideGEOne t
  by_cases h : 𝟙 ≤ eval t
  · change 𝟘 ≤ eval (if 𝟙 ≤ eval t then (TreeN.one,qadd t (qconst (-𝟙))) else (o,t)).2 ∧
      eval (if 𝟙 ≤ eval t then (TreeN.one,qadd t (qconst (-𝟙))) else (o,t)).2 ≤ 𝟙
    rw [ite_eq_left h]
    change 𝟘 ≤ eval (qadd t (qconst (-𝟙))) ∧ eval (qadd t (qconst (-𝟙))) ≤ 𝟙
    rw [eval_add,eval_const,ofQ_neg,ofQ_one]
    constructor
    · have hh := TreeR.add_le_add_right (-(𝟙 : F)) h
      rwa [add_neg_cancel] at hh
    · have hh := TreeR.add_le_add_right (-(𝟙 : F)) h2
      rwa [add_assoc,add_neg_cancel,add_zero] at hh
  · change 𝟘 ≤ eval (if 𝟙 ≤ eval t then (TreeN.one,qadd t (qconst (-𝟙))) else (o,t)).2 ∧
      eval (if 𝟙 ≤ eval t then (TreeN.one,qadd t (qconst (-𝟙))) else (o,t)).2 ≤ 𝟙
    rw [ite_eq_right h]
    exact ⟨h0,below_one_of_not_ge h⟩

theorem run_bounds (seed : Q) (w : TreeN → Quad)
    (hs : 𝟘 ≤ seed ∧ seed ≤ 𝟙) (hw : ∀ n, 𝟘 ≤ eval (w n) ∧ eval (w n) ≤ 𝟙)
    (n : TreeN) : 𝟘 ≤ eval (run seed w n).2 ∧ eval (run seed w n).2 ≤ 𝟙 := by
  induction n with
  | nil =>
    change 𝟘 ≤ eval (qconst seed) ∧ eval (qconst seed) ≤ 𝟙
    rw [eval_const,← ofQ_zero,← ofQ_one]
    exact ⟨ofQ_le_ofQ hs.1,ofQ_le_ofQ hs.2⟩
  | cons d n ih =>
    cases d
    exact countStep_bounds (run seed w n).2 (w n) ih (hw n)

theorem left_residue (c : Child (r248Arity o)) (seed : Q)
    (hs : seed = quarterQ ∨ seed = threeQuarterQ) (n : TreeN) :
    let r := eval (run seed weight n).2
    𝟘 ≤ r ∧ r ≤ 𝟙 ∧ r ≠ 𝟘 ∧ r ≠ 𝟙 := by
  dsimp only
  have hb : 𝟘 ≤ seed ∧ seed ≤ 𝟙 := by
    rcases hs with rfl | rfl
    · exact ⟨TOField.le_of_lt quarter_pos,TOField.le_of_lt quarter_lt_one⟩
    · exact ⟨TOField.le_of_lt threeQuarter_pos,TOField.le_of_lt threeQuarter_lt_one⟩
  have hr := run_bounds seed weight hb (fun n => (weights_bounds c n).1) n
  refine ⟨hr.1,hr.2,?_,?_⟩
  · intro h
    have hl := run_ledger seed weight n
    rw [h,add_zero] at hl
    exact quarter_noncollision seed hs n (run seed weight n).1 hl.symm
  · intro h
    have hl := run_ledger seed weight n
    rw [h,← ofQ_one,← natCast_one,← ofQ_add,← natCast_add] at hl
    exact quarter_noncollision seed hs n ((run seed weight n).1+TreeN.one) hl.symm

theorem parallel_collision (r t a b : Quad)
    (hr : eval r+eval t = 𝟙) (ha : eval a+eval b = 𝟙)
    (he : eval (qadd r a) = 𝟙) :
    (countStep r a).1 = TreeN.one ∧ (countStep t b).1 = TreeN.one := by
  have hsum : eval (qadd r a)+eval (qadd t b) = 𝟙+𝟙 := by
    rw [eval_add,eval_add,add_add_add_comm,hr,ha]
  rw [he] at hsum
  have ht := add_left_cancel hsum
  have hl : 𝟙 ≤ eval (qadd r a) := by rw [he]; exact TreeR.le_refl _
  have hh : 𝟙 ≤ eval (qadd t b) := by rw [ht]; exact TreeR.le_refl _
  unfold countStep
  rw [ite_eq_left hl,ite_eq_left hh]
  exact ⟨rfl,rfl⟩

theorem eval_conjugate (a b : Q) :
    eval (a,b)*eval (a,-b) = ofQ (a*a + -(b*b*r162SevenQ)) := by
  change (ofQ a+ofQ b*S)*(ofQ a+ofQ (-b)*S) = _
  rw [ofQ_neg,neg_mul]
  let A := PE.var o
  let B := PE.var (s o)
  have he : (ofQ a+ofQ b*S)*(ofQ a+ -(ofQ b*S)) =
      ofQ a*ofQ a + -((ofQ b*S)*(ofQ b*S)) :=
    polyCheck_sound (lookup [ofQ a,ofQ b*S]) (show polyCheck
      ((A+B)*(A+ -B)) (A*A + -(B*B)) = true from by decide +kernel)
  rw [he,square_mul_sqrt,← ofQ_mul,← ofQ_neg,← ofQ_add]

theorem eval_apart_zero (z : Quad) (hne : eval z ≠ 𝟘) : TreeR.RApart (eval z) 𝟘 := by
  have hn : z.1*z.1 + -(z.2*z.2*r162SevenQ) ≠ 𝟘 := by
    intro he
    have hs : z.1*z.1 = z.2*z.2*r162SevenQ := by
      have hh := congrArg (fun x : Q => x+z.2*z.2*r162SevenQ) he
      rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at hh
    by_cases h0 : 𝟘 ≤ z.2
    · by_cases h1 : z.2 ≤ 𝟘
      · have hb := TOField.le_antisymm h1 h0
        rw [hb,zero_mul,zero_mul] at hs
        have ha : z.1 = 𝟘 := by
          by_cases hpos : 𝟘 ≤ z.1
          · by_cases hneg : z.1 ≤ 𝟘
            · exact TOField.le_antisymm hneg hpos
            · exact False.elim (TOField.ne_of_lt (TOField.mul_pos hneg hneg) hs.symm)
          · have hp := TOField.add_lt_add_right (-z.1) hpos
            rw [add_neg_cancel,zero_add] at hp
            have hh := TOField.mul_pos hp hp
            rw [neg_mul_neg,hs] at hh
            exact False.elim (TOField.lt_irrefl _ hh)
        apply hne
        change ofQ z.1 + ofQ z.2*S = 𝟘
        rw [ha,hb,ofQ_zero,zero_mul,zero_add]
      · have hb : z.2 ≠ 𝟘 := Ne.symm (TOField.ne_of_lt h1)
        apply LocalStar.CNNA27.seven_not_square (inv z.2*z.1)
        rw [sq_interchange,hs,← mul_assoc,← sq_interchange,inv_mul_cancel' hb,mul_one,one_mul,sevenQ_agree]
    · have hb : z.2 ≠ 𝟘 := TOField.ne_of_lt h0
      apply LocalStar.CNNA27.seven_not_square (inv z.2*z.1)
      rw [sq_interchange,hs,← mul_assoc,← sq_interchange,inv_mul_cancel' hb,mul_one,one_mul,sevenQ_agree]
  apply TreeR.apart_of_apart_mul_left (y := eval (z.1,-z.2))
  change TreeR.RApart (eval (z.1,z.2)*eval (z.1,-z.2)) 𝟘
  rw [eval_conjugate,← ofQ_zero]
  rcases TOField.lt_or_le (z.1*z.1 + -(z.2*z.2*r162SevenQ)) 𝟘 with h | h
  · exact Or.inl (ofQ_lt_ofQ h)
  · exact Or.inr (ofQ_lt_ofQ (TOField.lt_of_le_of_ne h (Ne.symm hn)))

theorem eval_strict_pos (z : Quad) (h0 : 𝟘 ≤ eval z) (hne : eval z ≠ 𝟘) : 𝟘 < eval z := by
  rcases eval_apart_zero z hne with hh | hh
  · exact False.elim (TreeR.not_lt_of_le h0 hh)
  · exact hh

theorem left_residue_strict (c : Child (r248Arity o)) (seed : Q)
    (hs : seed = quarterQ ∨ seed = threeQuarterQ) (n : TreeN) :
    𝟘 < eval (run seed weight n).2 ∧ eval (run seed weight n).2 < 𝟙 := by
  obtain ⟨h0,h1,hn0,hn1⟩ := left_residue c seed hs n
  let r := (run seed weight n).2
  refine ⟨eval_strict_pos r h0 hn0,?_⟩
  let d := qadd (qconst 𝟙) (qneg r)
  have hd : eval d = 𝟙+ -eval r := by
    unfold d
    rw [eval_add,eval_const,ofQ_one,eval_neg]
  have hD : 𝟘 ≤ eval d := by
    rw [hd,TreeR.le_def,neg_zero,add_zero]
    exact h1
  have hN : eval d ≠ 𝟘 := by
    intro he
    rw [hd] at he
    apply hn1
    have hh := congrArg (fun x : F => x+eval r) he
    rw [add_assoc,neg_add_cancel,add_zero,zero_add] at hh
    exact hh.symm
  have hh := eval_strict_pos d hD hN
  rw [hd,TreeR.lt_def,neg_zero,add_zero] at hh
  exact hh

#print axioms decideNonneg
#print axioms decideGEOne
#print axioms eval_injective_zero
#print axioms binary_first
#print axioms binary_second
#print axioms phase_actual_read
#print axioms binary_register_weight
#print axioms binary_register_counterWeight
#print axioms weights_nonneg
#print axioms quarter_noncollision
#print axioms countStep_ledger
#print axioms each_tick
#print axioms total_counts
#print axioms left_residue
#print axioms parallel_collision
#print axioms eval_apart_zero
#print axioms left_residue_strict
end CNNA.PaperFNativeBinary
