import SuccessorSupport
import LocalStar.PolyIdentity

open CSR CRing TField TreeR
namespace LocalStar.Rootless.SuccessorRationalReduction
open SuccessorSupport FTree Ground PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "EC" => r164EdgeCoord
local notation "S" => omegaHaarCompletion_scale
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_pair
local notation "A" => ffFoilAdjacentNormalizer

def defect (b : TreeN) : QStar := ffAngleEnergyQ (ffGapAdjacent b)

def rawDetail (p : N) (b : TreeN) (c : Child (r248Arity b)) : H p :=
  omegaHaarCompletion_commutator p (r249Base p b)
    (r249Deep p b (s b) [c]) (r249Eta p b [c])

theorem detail_scale (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    ffFoilAdjacentChart p b c 𝟘 𝟙 = S p (A b) (rawDetail p b c) := by
  unfold ffFoilAdjacentChart omegaHaarSpectralPlane omegaHaarSpectralComplex rawDetail
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one]
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_zero_right,zero_add]

theorem reflection_scale (p : N) (a : OmegaHaarAnchorIndex) (t : F) (x : H p) :
    R p a (S p t x) = S p t (R p a x) := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [← omegaHaarCompletion_reflection_selfAdjoint p a y (S p t x),omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_reflection_selfAdjoint]

theorem word_scale (p : N) (xs : List OmegaHaarAnchorIndex) (t : F) (x : H p) :
    p3psWord p xs (S p t x) = S p t (p3psWord p xs x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
      change p3psWord p xs (R p a (S p t x)) = S p t (p3psWord p xs (R p a x))
      rw [reflection_scale,ih]

theorem normalizer_defect (b : TreeN) (c : Child (r248Arity b)) :
    (A b*A b)*ofQ (defect b) = 𝟙 := by
  unfold defect ffAngleEnergyQ
  rw [ofQ_mul,ofQ_add,ofQ_one,ofQ_neg]
  exact ff_foil_adjacent_normalizes b c

private theorem scale_switch {K : Type} [CRing K] (a b c d : K) :
    ((a*b)*(a*b))*(c*d) = ((a*a)*c)*((b*b)*d) := by
  let va := PE.var TreeN.zero
  let vb := PE.var TreeN.one
  let vc := PE.var TreeN.two
  let D := PE.var (s TreeN.two)
  have hc : polyCheck (((va*vb)*(va*vb))*(vc*D)) (((va*va)*vc)*((vb*vb)*D)) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [a,b,c,d]) hc

theorem read_forces_rational_square (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex) (q : QStar)
    (hr : EC p (p3psWord p xs (rawDetail p b c)) (selectedEdge p b c) = ofQ q)
    (hm : p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙) =
      ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙)) :
    (q*q)*defect (s b) =
      (ffExtraScale (s b) (s (s b))*ffExtraScale (s b) (s (s b)))*defect b := by
  have he := congrArg (fun x => EC p x (selectedEdge p b c)) hm
  rw [ff_foil_adjacent_transport_chart,detail_scale,word_scale] at he
  change EC p (S p (A b) (p3psWord p xs (rawDetail p b c))) (selectedEdge p b c) =
    EC p (ffFoilAdjacentChart p (s b) (liftChild b c) 𝟘 𝟙) (selectedEdge p b c) at he
  rw [show EC p (ffFoilAdjacentChart p (s b) (liftChild b c) 𝟘 𝟙) (selectedEdge p b c) =
    freshRead (s b) from detail_read p (s b) (liftChild b c)] at he
  unfold r164EdgeCoord at hr he
  rw [omegaHaarCompletion_pair_scale_left,hr] at he
  unfold freshRead at he
  let v := ofQ (ffExtraScale (s b) (s (s b)))
  let d := ofQ (defect b)
  let e := ofQ (defect (s b))
  have hs : ((A b*ofQ q)*(A b*ofQ q))*(d*e) =
      ((A (s b)*(-v))*(A (s b)*(-v)))*(e*d) := by
    rw [he,mul_comm d e]
  rw [scale_switch (A b) (ofQ q) d e, scale_switch (A (s b)) (-v) e d,
    normalizer_defect b c,normalizer_defect (s b) (liftChild b c),one_mul,one_mul,
    neg_mul_neg] at hs
  apply ofQ_injective
  simp only [ofQ_mul]
  exact hs

theorem no_matching_word_of_square_test (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex)
    (hr : ∃ q : QStar, EC p (p3psWord p xs (rawDetail p b c)) (selectedEdge p b c) = ofQ q)
    (hs : ∀ q : QStar, (q*q)*defect (s b) ≠
      (ffExtraScale (s b) (s (s b))*ffExtraScale (s b) (s (s b)))*defect b) :
    p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙) ≠
      ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙) := by
  intro hm
  obtain ⟨q,hq⟩ := hr
  exact hs q (read_forces_rational_square p b c xs q hq hm)

end LocalStar.Rootless.SuccessorRationalReduction
