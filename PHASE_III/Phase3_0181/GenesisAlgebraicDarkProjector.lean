import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "Cut" => OmegaHaarAnchorIndex

def ffAlgebraicDark (p : N) (a b : Cut) (l n : TreeR QStar) (x : H p) : H p :=
  r247E0 p a b l n (P p a x)

private theorem ff_algebraic_e0_commutes (p : N) (a b : Cut) (l n : TreeR QStar) (x : H p) :
    P p a (r247E0 p a b l n x) = r247E0 p a b l n (P p a x) := by
  have ha : omegaHaarAngle p a b (P p a x) = omegaHaarAngle p a b x := by
    unfold omegaHaarAngle
    rw [omegaHaarCompletion_reminimize_idem]
  unfold r247E0 r247Quad
  simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarAngle_fixed_range,ha]

theorem ff_algebraic_dark_fixed (p : N) (a b : Cut) (l n : TreeR QStar) (x : H p) :
    P p a (ffAlgebraicDark p a b l n x) = ffAlgebraicDark p a b l n x := by
  unfold ffAlgebraicDark
  rw [ff_algebraic_e0_commutes,omegaHaarCompletion_reminimize_idem]

theorem ff_algebraic_dark_commutes (p : N) (a b : Cut) (l n : TreeR QStar) (x : H p) :
    P p a (ffAlgebraicDark p a b l n x) = ffAlgebraicDark p a b l n (P p a x) := by
  rw [ff_algebraic_dark_fixed]
  unfold ffAlgebraicDark
  rw [omegaHaarCompletion_reminimize_idem]

theorem ff_algebraic_dark_selfAdjoint (p : N) (a b : Cut) (l n : TreeR QStar) (x y : H p) :
    B p (ffAlgebraicDark p a b l n x) y = B p x (ffAlgebraicDark p a b l n y) := by
  unfold ffAlgebraicDark
  rw [r247C_E0_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint,ff_algebraic_e0_commutes]

theorem ff_algebraic_dark_idem (p : N) (a b : Cut) (l n : TreeR QStar)
    (hp : ∀ x : H p, r228AnglePoly p a b l x = Z p) (hn : n*((𝟙 + -l)*l) = 𝟙) (x : H p) :
    ffAlgebraicDark p a b l n (ffAlgebraicDark p a b l n x) = ffAlgebraicDark p a b l n x := by
  change r247E0 p a b l n (P p a (ffAlgebraicDark p a b l n x)) = ffAlgebraicDark p a b l n x
  rw [ff_algebraic_dark_fixed]
  exact r247C_E0_idem p a b l n hp hn (P p a x)

theorem ff_algebraic_dark_other_zero (p : N) (a b : Cut) (l n : TreeR QStar)
    (hp : ∀ x : H p, r228AnglePoly p a b l x = Z p) (hn : n*((𝟙 + -l)*l) = 𝟙) (x : H p) :
    P p b (ffAlgebraicDark p a b l n x) = Z p :=
  r247_mode_zero_Q_zero p a b (ffAlgebraicDark p a b l n x)
    ⟨ff_algebraic_dark_fixed p a b l n x,r247_E_zero_eigen p a b l n hp hn (P p a x)⟩

theorem ff_algebraic_dark_identity (p : N) (a b : Cut) (l n : TreeR QStar) (x : H p)
    (ha : P p a x = x) (hb : P p b x = Z p) : ffAlgebraicDark p a b l n x = x := by
  unfold ffAlgebraicDark
  rw [ha]
  apply r247C_E0_on_zero p a b l n x
  unfold omegaHaarAngle
  rw [ha,hb,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_scale_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffAlgebraicDark
#print axioms LocalStar.Rootless.ff_algebraic_dark_fixed
#print axioms LocalStar.Rootless.ff_algebraic_dark_commutes
#print axioms LocalStar.Rootless.ff_algebraic_dark_selfAdjoint
#print axioms LocalStar.Rootless.ff_algebraic_dark_idem
#print axioms LocalStar.Rootless.ff_algebraic_dark_other_zero
#print axioms LocalStar.Rootless.ff_algebraic_dark_identity
