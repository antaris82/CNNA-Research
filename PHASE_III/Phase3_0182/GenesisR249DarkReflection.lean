import Phase3_0181.GenesisAlgebraicDarkProjector
import Rootless_Global.G659HaarTwistedLieBridge

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "G" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero

def ffR249Dark (o : N) (b d : TreeN) (w : R248Word b) : H o → H o :=
    ffAlgebraicDark o (r249Base o b) (r249Deep o b d w) (r249CL b d w) (r249CN b d w)

theorem ff_r249_dark_selfAdjoint (o : N) (b d : TreeN) (w : R248Word b) :
    R165SelfAdjoint o (ffR249Dark o b d w) :=
  ff_algebraic_dark_selfAdjoint o (r249Base o b) (r249Deep o b d w) (r249CL b d w) (r249CN b d w)

theorem ff_r249_dark_idem (o : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (x : H o) :
    ffR249Dark o b d (c::w) (ffR249Dark o b d (c::w) x) = ffR249Dark o b d (c::w) x :=
  ff_algebraic_dark_idem o (r249Base o b) (r249Deep o b d (c::w))
    (r249CL b d (c::w)) (r249CN b d (c::w))
    (r249C_path_poly o b d (TreeN.le_of_lt hlt) c w) (r249C_normalizes b d hlt c w) x

theorem ff_r249_dark_partner_zero (o : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (x : H o) :
    P o (r249Deep o b d (c::w)) (ffR249Dark o b d (c::w) x) = Z o :=
  ff_algebraic_dark_other_zero o (r249Base o b) (r249Deep o b d (c::w))
    (r249CL b d (c::w)) (r249CN b d (c::w))
    (r249C_path_poly o b d (TreeN.le_of_lt hlt) c w) (r249C_normalizes b d hlt c w) x

def ffR249DarkReflection (o : N) (b d : TreeN) (w : R248Word b) (x : H o) : H o :=
    D o x (S o omegaRealTwo (ffR249Dark o b d w x))

theorem ff_r249_dark_reflection_selfAdjoint (o : N) (b d : TreeN) (w : R248Word b) :
    R165SelfAdjoint o (ffR249DarkReflection o b d w) := by
  intro x y
  unfold ffR249DarkReflection
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
    ff_r249_dark_selfAdjoint o b d w x y,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right]

theorem ff_r249_dark_reflection_commutes (o : N) (b d : TreeN) (w : R248Word b) (x : H o) :
    P o (r249Base o b) (ffR249DarkReflection o b d w x) =
      ffR249DarkReflection o b d w (P o (r249Base o b) x) := by
  unfold ffR249DarkReflection ffR249Dark
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
    ff_algebraic_dark_commutes]

private theorem ff_r249_dark_reflection_project (o : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (x : H o) :
    ffR249Dark o b d (c::w) (ffR249DarkReflection o b d (c::w) x) = G o (ffR249Dark o b d (c::w) x) := by
  unfold ffR249DarkReflection
  rw [r165SelfAdjoint_difference o _ (ff_r249_dark_selfAdjoint o b d (c::w)),
    r165SelfAdjoint_scale o _ (ff_r249_dark_selfAdjoint o b d (c::w)),ff_r249_dark_idem o b d hlt c w x]
  apply omegaHaarCompletion_pair_ext o
  intro u
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_neg_right,omegaRealTwo_mul_eq_add,neg_add,← add_assoc,add_neg_cancel,zero_add]

theorem ff_r249_dark_reflection_involution (o : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (x : H o) :
    ffR249DarkReflection o b d (c::w) (ffR249DarkReflection o b d (c::w) x) = x := by
  change D o (ffR249DarkReflection o b d (c::w) x)
    (S o omegaRealTwo (ffR249Dark o b d (c::w) (ffR249DarkReflection o b d (c::w) x))) = x
  rw [ff_r249_dark_reflection_project o b d hlt c w x]
  unfold ffR249DarkReflection
  apply omegaHaarCompletion_pair_ext o
  intro u
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_neg_right,mul_neg,neg_neg,add_assoc,neg_add_cancel,add_zero]

theorem ff_r249_dark_reflection_pair (o : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (x y : H o) :
    B o (ffR249DarkReflection o b d (c::w) x) (ffR249DarkReflection o b d (c::w) y) = B o x y := by
  rw [ff_r249_dark_reflection_selfAdjoint o b d (c::w) x (ffR249DarkReflection o b d (c::w) y),
    ff_r249_dark_reflection_involution o b d hlt c w y]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffR249Dark
#print axioms LocalStar.Rootless.ff_r249_dark_selfAdjoint
#print axioms LocalStar.Rootless.ff_r249_dark_idem
#print axioms LocalStar.Rootless.ff_r249_dark_partner_zero
#print axioms LocalStar.Rootless.ffR249DarkReflection
#print axioms LocalStar.Rootless.ff_r249_dark_reflection_selfAdjoint
#print axioms LocalStar.Rootless.ff_r249_dark_reflection_commutes
#print axioms LocalStar.Rootless.ff_r249_dark_reflection_involution
#print axioms LocalStar.Rootless.ff_r249_dark_reflection_pair
