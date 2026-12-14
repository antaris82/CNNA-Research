import Phase3_0212.SiblingOrder
-- CL-93 (claim 5f645412c86b41028a9129cc0377ecfb): accepted candidate SiblingInteraction.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffMCSibV
local notation "W" => ffEWSiblingDark
local notation "K" => ffEWSiblingGen
local notation "L" => ffGapAdjacent

theorem ff_ew_sibling_gen_product (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) (h : i ≠ j) (x : H p) :
    let g := ofQ (-inv (r249M k))
    let δ := B p (W p k i) (W p k j)
    K p k i (K p k j x) =
      D p (S p (B p (V p k j) x * (-δ)) (V p k i))
          (S p (B p (W p k j) x * g) (W p k i)) := by
  dsimp only
  have hs : OmegaHaarSkewOperator p (K p k i) :=
    omegaHaarSkewOperator_commutator p _ _
  have hcross : K p k i (V p k j) = S p (ofQ (-inv (r249M k))) (W p k i) :=
    ff_ew_sibling_generator_cross p k i j h
  rw [ff_ew_sibling_gen_rank_two p k j x, omegaHaarSkewOperator_difference p _ hs,
    omegaHaarSkewOperator_scale p _ hs, omegaHaarSkewOperator_scale p _ hs,
    ff_ew_sibling_gen_on_dark, hcross,
    omegaHaarCompletion_scale_mul, omegaHaarCompletion_scale_mul]

theorem ff_ew_sibling_gen_bracket_actual (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) (h : i ≠ j) (x : H p) :
    let g := ofQ (-inv (r249M k))
    let δ := -((ofQ (L k) * ofQ (L k)) * g)
    ffEWSiblingGenBracket p k i j x =
      D p
        (D p (S p (B p (V p k j) x * (-δ)) (V p k i))
             (S p (B p (W p k j) x * g) (W p k i)))
        (D p (S p (B p (V p k i) x * (-δ)) (V p k j))
             (S p (B p (W p k i) x * g) (W p k j))) := by
  dsimp only [ffEWSiblingGenBracket, omegaHaarOperatorBracket]
  rw [ff_ew_sibling_gen_product p k i j h, ff_ew_sibling_gen_product p k j i (Ne.symm h),
    ff_ew_sibling_dark_gram p k i j h, ff_ew_sibling_dark_gram p k j i (Ne.symm h)]

theorem ff_ew_sibling_bracket_order_read (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) (h : i ≠ j) :
    let g := ofQ (-inv (r249M k))
    B p (V p k i) (ffEWSiblingGenBracket p k i j (V p k j)) =
      (ofQ (L k) * ofQ (L k) * g) * (𝟙 + -(g*g)) := by
  dsimp only
  rw [ff_ew_sibling_gen_bracket_visible,
    omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
    r249_eval_unit, r249_eval_unit, ff_ew_sibling_visible_gram p k i j h,
    ff_ew_sibling_dark_gram p k i j h, neg_neg, one_mul, mul_one]
  let a := PE.var TreeN.zero
  let b := PE.var TreeN.one
  have hcert : polyCheck (a + -((b*a)*b)) (a*(PE.one + -(b*b))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [(ofQ (L k) * ofQ (L k)) * ofQ (-inv (r249M k)),
    ofQ (-inv (r249M k))]) hcert

theorem ff_ew_sibling_bracket_nonzero (p : N) (k : TreeN)
    (hk : TreeN.PathLT TreeN.zero k) (i j : Child (r248Arity k)) (h : i ≠ j) :
    ffEWSiblingGenBracket p k i j (V p k j) ≠ Z p := by
  intro he
  have hr := ff_ew_sibling_bracket_order_read p k i j h
  dsimp only at hr
  rw [he, omegaHaarCompletion_pair_zero_right] at hr
  exact ff_ew_sibling_order_scalar_ne_zero k hk hr.symm

def ffEWSiblingGramVisible (k : TreeN) (i j : Child (r248Arity k)) : F :=
    if i = j then 𝟙 else ofQ (-inv (r249M k))

def ffEWSiblingGramDark (k : TreeN) (i j : Child (r248Arity k)) : F :=
    if i = j then ofQ (ffAngleEnergyQ (L k))
    else -((ofQ (L k) * ofQ (L k)) * ofQ (-inv (r249M k)))

theorem ff_ew_sibling_visible_entries (p : N) (k : TreeN) (i j : Child (r248Arity k)) :
    B p (V p k i) (V p k j) = ffEWSiblingGramVisible k i j := by
  unfold ffEWSiblingGramVisible
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact r249_eval_unit p _ [] _
  · rw [ite_eq_right h]
    exact ff_ew_sibling_visible_gram p k i j h

theorem ff_ew_sibling_dark_entries (p : N) (k : TreeN) (i j : Child (r248Arity k)) :
    B p (W p k i) (W p k j) = ffEWSiblingGramDark k i j := by
  unfold ffEWSiblingGramDark
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact ff_ew_sibling_dark_diag p k i
  · rw [ite_eq_right h]
    exact ff_ew_sibling_dark_gram p k i j h

private theorem ff_ew_sibling_triple_energy_calc (p : N)
    (x y z : H p) (a b c s t : F)
    (hx : B p x x = s) (hy : B p y y = s) (hz : B p z z = s)
    (hxy : B p x y = t) (hxz : B p x z = t) (hyz : B p y z = t) :
    E p (A p (S p a x) (A p (S p b y) (S p c z))) =
      s * (a*a + (b*b + c*c)) + (𝟙 + 𝟙) * t * (a*b + (a*c + b*c)) := by
  rw [← omegaHaarCompletion_pair_self]
  have hyx : B p y x = t := (omegaHaarCompletion_pair_comm p _ _).trans hxy
  have hzx : B p z x = t := (omegaHaarCompletion_pair_comm p _ _).trans hxz
  have hzy : B p z y = t := (omegaHaarCompletion_pair_comm p _ _).trans hyz
  simp only [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
    hx, hy, hz, hxy, hxz, hyz, hyx, hzx, hzy]
  let h := PE.var TreeN.zero
  let d := PE.var TreeN.one
  let x := PE.var TreeN.two
  let y := PE.var (TreeN.succ TreeN.two)
  let z := PE.var (TreeN.succ (TreeN.succ TreeN.two))
  have he : polyCheck
    (x*(x*h + (y*d + z*d)) + (y*(x*d + (y*h + z*d)) + z*(x*d + (y*d + z*h))))
    (h*(x*x + (y*y + z*z)) + (PE.one+PE.one)*d*(x*y + (x*z + y*z))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [s,t,a,b,c]) he

theorem ff_ew_sibling_triple_visible_energy (p : N) (k : TreeN)
    (i j m : Child (r248Arity k)) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m)
    (a b c : F) :
    E p (A p (S p a (V p k i)) (A p (S p b (V p k j)) (S p c (V p k m)))) =
      (a*a + (b*b + c*c)) + (𝟙 + 𝟙) * ofQ (-inv (r249M k)) * (a*b + (a*c + b*c)) := by
  rw [← one_mul (a*a + (b*b + c*c))]
  exact ff_ew_sibling_triple_energy_calc p _ _ _ a b c 𝟙 _
    (r249_eval_unit p _ [] _) (r249_eval_unit p _ [] _) (r249_eval_unit p _ [] _)
    (ff_ew_sibling_visible_gram p k i j hij) (ff_ew_sibling_visible_gram p k i m him)
    (ff_ew_sibling_visible_gram p k j m hjm)

theorem ff_ew_sibling_triple_dark_energy (p : N) (k : TreeN)
    (i j m : Child (r248Arity k)) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m)
    (a b c : F) :
    let δ := -((ofQ (L k) * ofQ (L k)) * ofQ (-inv (r249M k)))
    E p (A p (S p a (W p k i)) (A p (S p b (W p k j)) (S p c (W p k m)))) =
      ofQ (ffAngleEnergyQ (L k)) * (a*a + (b*b + c*c)) +
        (𝟙 + 𝟙) * δ * (a*b + (a*c + b*c)) :=
  ff_ew_sibling_triple_energy_calc p _ _ _ a b c _ _
    (ff_ew_sibling_dark_diag p k i) (ff_ew_sibling_dark_diag p k j) (ff_ew_sibling_dark_diag p k m)
    (ff_ew_sibling_dark_gram p k i j hij) (ff_ew_sibling_dark_gram p k i m him)
    (ff_ew_sibling_dark_gram p k j m hjm)

end LocalStar.Rootless
