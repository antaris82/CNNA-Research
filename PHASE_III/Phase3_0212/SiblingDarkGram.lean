import Phase3_0212.SiblingCoupling
-- CL-93 (claim 5f645412c86b41028a9129cc0377ecfb): accepted candidate SiblingDarkGram.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffMCSibV
local notation "C" => ffEWSiblingCompression
local notation "A" => ffMCSibCut
local notation "q" => r249Base
local notation "L" => ffGapAdjacent

abbrev ffEWSiblingGen (p : N) (k : TreeN) (i : Child (r248Arity k)) :=
    omegaHaarCompletion_commutator p (q p k) (A p k i)

abbrev ffEWSiblingDark (p : N) (k : TreeN) (i : Child (r248Arity k)) :=
    ffEWSiblingGen p k i (V p k i)

theorem ff_ew_sibling_actual_disjoint (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) (h : i ≠ j) :
    R251EdgeDisjoint (A p k i) (A p k j) :=
  p3gp_sibling_disjoint p (TreeN.succ k) (TreeN.succ k) i.idx j.idx
    (fun h' => h (Child.ext h'))

theorem ff_ew_sibling_ancestral_compressed_fixed (p : N) (k : TreeN)
    (i : Child (r248Arity k)) (x : H p) :
    P p (q p k) (C p k i x) = C p k i x :=
  omegaHaarAngle_fixed_range p _ _ x

theorem ff_ew_sibling_dark_split (p : N) (k : TreeN) (i : Child (r248Arity k)) :
    ffEWSiblingDark p k i = D p (C p k i (V p k i)) (P p (A p k i) (V p k i)) := by
  unfold ffEWSiblingDark ffEWSiblingGen ffEWSiblingCompression omegaHaarCompletion_commutator omegaHaarAngle
  rw [r249_eval_fixed p k [] i]

theorem ff_ew_sibling_dark_visible_zero (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) :
    B p (ffEWSiblingDark p k i) (V p k j) = 𝟘 := by
  calc
    _ = B p (ffEWSiblingDark p k i) (P p (q p k) (V p k j)) :=
      congrArg (B p (ffEWSiblingDark p k i)) (r249_eval_fixed p k [] j).symm
    _ = B p (P p (q p k) (ffEWSiblingDark p k i)) (V p k j) :=
      (omegaHaarCompletion_reminimize_selfAdjoint p _ _ _).symm
    _ = 𝟘 := by
      rw [ff_ew_sibling_generator_dark, omegaHaarCompletion_pair_zero_left]

private theorem ff_ew_sibling_projected_pair (p : N) (k : TreeN)
    (x y : H p) (hx : P p (q p k) x = x) :
    B p x y = B p x (P p (q p k) y) := by
  rw [← omegaHaarCompletion_reminimize_selfAdjoint, hx]

theorem ff_ew_sibling_dark_gram (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) (h : i ≠ j) :
    B p (ffEWSiblingDark p k i) (ffEWSiblingDark p k j) =
      -((ofQ (L k) * ofQ (L k)) * ofQ (-inv (r249M k))) := by
  let xi := V p k i
  let xj := V p k j
  let ci := C p k i xi
  let cj := C p k j xj
  let ai := P p (A p k i) xi
  let aj := P p (A p k j) xj
  have hd : B p ai aj = 𝟘 :=
    omegaHaarCompletion_reminimize_disjoint_pair_zero p _ _ _ _ (ff_ew_sibling_actual_disjoint p k i j h)
  have hc : P p (q p k) ai = ci ∧ P p (q p k) aj = cj := by
    constructor
    · change _ = omegaHaarAngle p (q p k) (A p k i) xi
      unfold omegaHaarAngle
      rw [r249_eval_fixed p k [] i]
    · change _ = omegaHaarAngle p (q p k) (A p k j) xj
      unfold omegaHaarAngle
      rw [r249_eval_fixed p k [] j]
  have hi : B p ci aj = B p ci cj := by
    rw [← hc.2]
    exact ff_ew_sibling_projected_pair p k ci aj
      (ff_ew_sibling_ancestral_compressed_fixed p k i xi)
  have hj : B p ai cj = B p ci cj := by
    rw [omegaHaarCompletion_pair_comm p ai cj, omegaHaarCompletion_pair_comm p ci cj, ← hc.1]
    exact ff_ew_sibling_projected_pair p k cj ai
      (ff_ew_sibling_ancestral_compressed_fixed p k j xj)
  have hcc : B p ci cj = (ofQ (L k) * ofQ (L k)) * ofQ (-inv (r249M k)) := by
    change B p (C p k i xi) (C p k j xj) = _
    rw [ff_ew_sibling_compression_self, ff_ew_sibling_compression_self,
      omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
      ff_ew_sibling_visible_gram p k i j h, mul_assoc]
  rw [ff_ew_sibling_dark_split, ff_ew_sibling_dark_split]
  change B p (D p ci ai) (D p cj aj) = _
  rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right, hi, hj, hd, neg_zero, add_zero, add_neg_cancel, zero_add, hcc]

theorem ff_ew_sibling_dark_diag (p : N) (k : TreeN) (i : Child (r248Arity k)) :
    B p (ffEWSiblingDark p k i) (ffEWSiblingDark p k i) = ofQ (ffAngleEnergyQ (L k)) := by
  rw [omegaHaarCompletion_pair_self]
  have h := (ff_o4_visible_unit_attains p k i).2
  change E p (ffEWSiblingGen p k i (r249Eta p k [i])) =
    ofQ (ffAngleEnergyQ (L k)) at h
  rwa [ff_ew_sibling_eta_eval] at h

theorem ff_ew_sibling_gen_rank_two (p : N) (k : TreeN)
    (i : Child (r248Arity k)) (x : H p) :
    ffEWSiblingGen p k i x =
      D p (S p (B p (V p k i) x) (ffEWSiblingDark p k i))
          (S p (B p (ffEWSiblingDark p k i) x) (V p k i)) := by
  have h := ff_o4_global_commutator_two_modes p k i x
  change ffEWSiblingGen p k i x =
    D p (S p (B p (r249Eta p k [i]) x) (ffEWSiblingGen p k i (r249Eta p k [i])))
      (S p (B p (ffEWSiblingGen p k i (r249Eta p k [i])) x) (r249Eta p k [i])) at h
  rwa [ff_ew_sibling_eta_eval] at h

private theorem ff_ew_sibling_diff_zero_right (p : N) (x : H p) : D p x (Z p) = x := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_zero_right,
    neg_zero, add_zero]

theorem ff_ew_sibling_gen_on_dark (p : N) (k : TreeN) (i j : Child (r248Arity k)) :
    ffEWSiblingGen p k i (ffEWSiblingDark p k j) =
      S p (-(B p (ffEWSiblingDark p k i) (ffEWSiblingDark p k j))) (V p k i) := by
  rw [ff_ew_sibling_gen_rank_two,
    omegaHaarCompletion_pair_comm p (V p k i), ff_ew_sibling_dark_visible_zero,
    omegaHaarCompletion_scale_zero]
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_zero_right,
    zero_add, omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right, neg_mul]

abbrev ffEWSiblingGenBracket (p : N) (k : TreeN) (i j : Child (r248Arity k)) (x : H p) : H p :=
    omegaHaarOperatorBracket p (ffEWSiblingGen p k i) (ffEWSiblingGen p k j) x

theorem ff_ew_sibling_gen_bracket_visible (p : N) (k : TreeN)
    (i j m : Child (r248Arity k)) :
    let d := B p (ffEWSiblingDark p k i) (ffEWSiblingDark p k j)
    ffEWSiblingGenBracket p k i j (V p k m) =
      D p (S p (B p (V p k j) (V p k m) * (-d)) (V p k i))
        (S p (B p (V p k i) (V p k m) * (-d)) (V p k j)) := by
  have hv (a : Child (r248Arity k)) :
      ffEWSiblingGen p k a (V p k m) =
        S p (B p (V p k a) (V p k m)) (ffEWSiblingDark p k a) := by
    rw [ff_ew_sibling_gen_rank_two, ff_ew_sibling_dark_visible_zero, omegaHaarCompletion_scale_zero,
      ff_ew_sibling_diff_zero_right]
  have hscale (a : Child (r248Arity k)) (t : F) (x : H p) :
      ffEWSiblingGen p k a (S p t x) = S p t (ffEWSiblingGen p k a x) :=
    omegaHaarSkewOperator_scale p _ (omegaHaarSkewOperator_commutator p _ _) x t
  dsimp only [ffEWSiblingGenBracket, omegaHaarOperatorBracket]
  rw [hv j, hv i, hscale, hscale, ff_ew_sibling_gen_on_dark, ff_ew_sibling_gen_on_dark,
    omegaHaarCompletion_scale_mul, omegaHaarCompletion_scale_mul,
    omegaHaarCompletion_pair_comm p (ffEWSiblingDark p k j) (ffEWSiblingDark p k i)]

end LocalStar.Rootless
