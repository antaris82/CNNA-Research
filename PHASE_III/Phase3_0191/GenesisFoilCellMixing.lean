import Phase3_0190.GenesisFoilResidualRace
import Phase3_0175.GenesisExteriorOutlet

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "M" => ffBufferMode
local notation "two" => omegaRealTwo

def ffFoilCellMixNormal (p v : N) (k : TreeN) (c d : Child (r248Arity k))
    (i j : TreeN) (a b : F) : H p :=
  A p (S p a (M p v k (ffBufferWord k c i))) (S p b (M p v k (ffBufferWord k d j)))

def ffFoilCellReflect (p v : N) (k : TreeN) (c d : Child (r248Arity k))
    (i j : TreeN) (a b : F) (x : H p) : H p :=
  ffOutletRankReflection p two (ffFoilCellMixNormal p v k c d i j a b) x

theorem ff_foil_cell_mix_normal_pair (p v : N) (k : TreeN) (c d : Child (r248Arity k))
    (h : c ≠ d) (i j : TreeN) (a b : F) :
    B p (ffFoilCellMixNormal p v k c d i j a b) (ffFoilCellMixNormal p v k c d i j a b) = a*a+b*b := by
  have hu := (ff_buffer_arm_gram p v k c).1 i
  have hv := (ff_buffer_arm_gram p v k d).1 j
  have huv := ff_buffer_arms_orthogonal p v k c d h i j
  have hvu := ff_buffer_arms_orthogonal p v k d c (Ne.symm h) j i
  unfold ffFoilCellMixNormal
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hu,hv,huv,hvu,
    mul_zero,mul_one,add_zero,zero_add]

theorem ff_foil_cell_reflect_pair (p v : N) (k : TreeN) (c d : Child (r248Arity k))
    (h : c ≠ d) (i j : TreeN) (a b : F) (hn : a*a+b*b = 𝟙) (x y : H p) :
    B p (ffFoilCellReflect p v k c d i j a b x) (ffFoilCellReflect p v k c d i j a b y) = B p x y := by
  unfold ffFoilCellReflect
  apply ff_outlet_rank_pair
  change two * B p (ffFoilCellMixNormal p v k c d i j a b)
    (ffFoilCellMixNormal p v k c d i j a b) = two
  rw [ff_foil_cell_mix_normal_pair p v k c d h i j a b,hn,mul_one]

theorem ff_foil_cell_reflect_right_read (p v : N) (k : TreeN) (c d : Child (r248Arity k))
    (h : c ≠ d) (i j : TreeN) (a b : F) (x : H p) :
    let u := M p v k (ffBufferWord k c i)
    let w := M p v k (ffBufferWord k d j)
    B p w (ffFoilCellReflect p v k c d i j a b x) =
      B p w x + -((two*(a*B p u x+b*B p w x))*b) := by
  dsimp only
  have hv := (ff_buffer_arm_gram p v k d).1 j
  have hvu := ff_buffer_arms_orthogonal p v k d c (Ne.symm h) j i
  unfold ffFoilCellReflect ffFoilCellMixNormal ffOutletRankReflection
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_scale_left,hv,hvu,mul_zero,mul_one,zero_add]

theorem ff_foil_cell_reflect_cross (p v : N) (k : TreeN) (c d : Child (r248Arity k))
    (h : c ≠ d) (i j : TreeN) (a b : F) :
    B p (M p v k (ffBufferWord k d j))
      (ffFoilCellReflect p v k c d i j a b (M p v k (ffBufferWord k c i))) = -(two*a*b) := by
  rw [ff_foil_cell_reflect_right_read p v k c d h i j a b]
  skip
  rw [ff_buffer_arms_orthogonal p v k d c (Ne.symm h) j i,
    (ff_buffer_arm_gram p v k c).1 i,mul_one,mul_zero,add_zero,zero_add]

theorem ff_foil_cell_reflect_spectator (p v : N) (k : TreeN) (c d : Child (r248Arity k))
    (i j : TreeN) (a b : F) (x : H p)
    (hu : B p (M p v k (ffBufferWord k c i)) x = 𝟘)
    (hw : B p (M p v k (ffBufferWord k d j)) x = 𝟘) :
    ffFoilCellReflect p v k c d i j a b x = x := by
  unfold ffFoilCellReflect
  apply ff_outlet_rank_pass
  unfold ffFoilCellMixNormal
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left,hu,hw,mul_zero,mul_zero,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_cell_mix_normal_pair
#print axioms LocalStar.Rootless.ff_foil_cell_reflect_pair
#print axioms LocalStar.Rootless.ff_foil_cell_reflect_right_read
#print axioms LocalStar.Rootless.ff_foil_cell_reflect_cross
#print axioms LocalStar.Rootless.ff_foil_cell_reflect_spectator
