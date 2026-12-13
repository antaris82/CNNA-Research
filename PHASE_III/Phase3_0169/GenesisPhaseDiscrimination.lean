import Phase3_0167.GenesisRegionalFeedback
import Phase3_0113.FixedArityWords

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "R" => TreeR QStar
local notation "J" => omegaHaarCompletion_reflection
local notation "z" => TreeN.zero
local notation "s" => TreeN.succ
local notation "two" => omegaRealTwo
local notation "half" => TreeR.ofQ (TOField.eps (K := QStar) TreeN.one)

private def v0 : PE := PE.var z
private def v1 : PE := PE.var (s z)
private def v2 : PE := PE.var (s (s z))

private theorem ffAmpCauchyCert : polyCheck
    ((v0 + -(v1*v1)) + -(v1*(v1 + -v1)))
    (v0 + -(v1*v1)) = true := by decide +kernel

theorem ff_amp_unit_pair_square (o : N) (x y : H o) (hx : B o x x = 𝟙) :
    B o x y * B o x y ≤ B o y y := by
  let b := B o x y
  let y' := D o y (S o b x)
  have he : B o y' y' = B o y y + -(b*b) := by
    unfold y'
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_comm o y x,hx,mul_one]
    exact polyCheck_sound (ρ := lookup [B o y y,b]) ffAmpCauchyCert
  have hn := omegaHaarCompletion_pair_nonneg o y'
  rw [he] at hn
  have hr := TreeR.add_le_add_right (b*b) hn
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hr
  exact hr

private theorem ffAmpContrastCert : polyCheck
    (((v0+v1)+(v1+v2)) + -((v0 + -v1) + -(v1 + -v2)))
    ((PE.one+PE.one)*(PE.one+PE.one)*v1) = true := by decide +kernel

theorem ff_amp_sector_phase_contrast (o : N) (p : OmegaHaarAnchorIndex) (x y : H o)
    (hxy : B o x y = 𝟘) :
    B o (P o p (A o (S o half x) y)) (P o p (A o (S o half x) y)) +
      -B o (P o p (D o (S o half x) y)) (P o p (D o (S o half x) y)) =
      B o x (J o p y) := by
  let a := P o p (S o half x)
  let b := P o p y
  have he : B o (A o a b) (A o a b) + -B o (D o a b) (D o a b) =
      (two*two)*B o a b := by
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_comm o b a]
    exact polyCheck_sound (ρ := lookup [B o a a,B o a b,B o b b]) ffAmpContrastCert
  simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_difference]
  rw [he]
  unfold a b
  rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_pair_reflection_right,hxy,neg_zero,add_zero]
  have hm : (two*two)*half = two := by
    rw [mul_assoc,mul_comm two half,r165Half_two,mul_one]
  rw [← mul_assoc,hm]

def ffAmpRead (o : N) (p : OmegaHaarAnchorIndex) (U : H o → H o) (x : H o) : R :=
  B o (P o p (U x)) (P o p (U x))

def ffAmpDelta (o : N) (p : OmegaHaarAnchorIndex) (U : H o → H o) (x y : H o) : R :=
  ffAmpRead o p U (A o (S o half x) y) + -ffAmpRead o p U (D o (S o half x) y)

theorem ff_amp_common_isometry_bound (o : N) (p : OmegaHaarAnchorIndex) (U : H o → H o)
    (ha : ∀ a b, U (A o a b) = A o (U a) (U b))
    (hd : ∀ a b, U (D o a b) = D o (U a) (U b))
    (hs : ∀ a, U (S o half a) = S o half (U a))
    (hi : ∀ a b, B o (U a) (U b) = B o a b)
    (x y : H o) (hx : B o x x = 𝟙) (hxy : B o x y = 𝟘) :
    ffAmpDelta o p U x y * ffAmpDelta o p U x y ≤ B o y y := by
  have he : B o (U x) (U x) = 𝟙 := (hi x x).trans hx
  have hxy' : B o (U x) (U y) = 𝟘 := (hi x y).trans hxy
  unfold ffAmpDelta ffAmpRead
  simp only [ha,hd,hs]
  rw [ff_amp_sector_phase_contrast o p (U x) (U y) hxy']
  have hb := ff_amp_unit_pair_square o (U x) (J o p (U y)) he
  rw [omegaHaarCompletion_reflection_pair,hi] at hb
  exact hb

theorem ff_amp_orthogonal_of_sector_exterior (o : N) (p : OmegaHaarAnchorIndex) (x y : H o)
    (hx : P o p x = x) (hy : P o p y = omegaHaarCompletion_zero o) :
    B o x y = 𝟘 := by
  rw [← hx,omegaHaarCompletion_reminimize_selfAdjoint,hy,omegaHaarCompletion_pair_zero_right]

private theorem ffAmpNegScale (o : N) (v : H o) :
    omegaHaarCompletion_neg o v = S o (-𝟙) v := by
  apply omegaHaarCompletion_pair_ext o
  intro t
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

theorem ff_amp_primitive_word_bound (o : N) (p : OmegaHaarAnchorIndex)
    (w : List OmegaHaarAnchorIndex) (x y : H o) (hx : B o x x = 𝟙) (hxy : B o x y = 𝟘) :
    let U := r181ResponseEval o (p3dkPrimitiveWordExpr w)
    ffAmpDelta o p U x y * ffAmpDelta o p U x y ≤ B o y y := by
  dsimp only
  apply ff_amp_common_isometry_bound o p _
    (r181ResponseEval_add o _) ?_ (r181ResponseEval_scale o _ half)
    (p3dk_primitive_word_pair o w) x y hx hxy
  intro a b
  unfold omegaHaarCompletion_difference
  rw [ffAmpNegScale,ffAmpNegScale,r181ResponseEval_add,r181ResponseEval_scale]

theorem ff_amp_binary_input_output_word (o : N) (c : Child (r248Arity z))
    (p : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex) (v : H o)
    (hv : P o (r249Base o z) v = omegaHaarCompletion_zero o) :
    let U := r181ResponseEval o (p3dkPrimitiveWordExpr w)
    let e := r249Eta o z [c]
    ffAmpDelta o p U e v * ffAmpDelta o p U e v ≤ B o v v := by
  dsimp only
  have he := p3cy_adjacent_angle_unit o z c
  rw [← omegaHaarCompletion_pair_self] at he
  exact ff_amp_primitive_word_bound o p w _ _ he
    (ff_amp_orthogonal_of_sector_exterior o _ _ _ (r249_eta_fixed o z [c]) hv)

private theorem ffAmpOverlapCert : polyCheck
    ((v0 + v1) + -(v1 + v2)) (v0 + -v2) = true := by decide +kernel

theorem ff_amp_opposite_phase_overlap (o : N) (u v : H o) :
    B o (A o u v) (D o u v) = B o u u + -B o v v := by
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_comm o v u]
  exact polyCheck_sound (ρ := lookup [B o u u,B o u v,B o v v]) ffAmpOverlapCert

theorem ff_amp_half_phase_overlap (o : N) (x y : H o) (hx : B o x x = 𝟙) :
    B o (A o (S o half x) y) (D o (S o half x) y) = half*half + -B o y y := by
  rw [ff_amp_opposite_phase_overlap,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,hx,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_amp_unit_pair_square
#print axioms LocalStar.Rootless.ff_amp_sector_phase_contrast
#print axioms LocalStar.Rootless.ff_amp_common_isometry_bound
#print axioms LocalStar.Rootless.ff_amp_orthogonal_of_sector_exterior

#print axioms LocalStar.Rootless.ff_amp_primitive_word_bound
#print axioms LocalStar.Rootless.ff_amp_binary_input_output_word

#print axioms LocalStar.Rootless.ff_amp_opposite_phase_overlap
#print axioms LocalStar.Rootless.ff_amp_half_phase_overlap
