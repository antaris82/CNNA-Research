import Phase3_0168.GenesisSelfEnergyCertificate
import Rootless_Global.G603MarkedShellSpinAction

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "negV" => omegaHaarCompletion_neg

theorem ff_binary_symmetry_cross_zero (o : N) (K V : H o → H o)
    (hV : ∀ a b, B o (V a) (V b) = B o a b)
    (hK : ∀ a, V (K a) = K (V a)) (x y : H o)
    (hx : V x = x) (hy : V y = negV o y) :
    B o (K x) y = 𝟘 := by
  apply r166Real_eq_neg_zero
  calc
    B o (K x) y = B o (V (K x)) (V y) := (hV _ _).symm
    _ = B o (K x) (negV o y) := by rw [hK,hx,hy]
    _ = -B o (K x) y := omegaHaarCompletion_pair_neg_right o _ _

theorem ff_binary_symmetry_diagonal_equal (o : N) (K V : H o → H o)
    (hV : ∀ a b, B o (V a) (V b) = B o a b)
    (hK : ∀ a, V (K a) = K (V a)) (x : H o) :
    B o (K (V x)) (V x) = B o (K x) x := by
  rw [← hK,hV]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_binary_symmetry_cross_zero
#print axioms LocalStar.Rootless.ff_binary_symmetry_diagonal_equal
