import Phase3_0114.StateReduction
import Phase3_0115.RegionalCoherence

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "Alg" => R181ResponseAlgebra
local notation "st" => r185VectorState

def ffVNRead (p : N) (v : H p) (k : F) (X : Alg p) : F :=
    k*st p v X

def ffVNCondition (p : N) (v : H p) (w : TreeR.ApartW (B p v v))
    (X : Alg p) : F :=
    ffVNRead p v (TreeR.rinv (B p v v) w) X

theorem ff_vn_read_weighted (p : N) (v : H p) (k : F)
    (hk : B p v v*k = 𝟙) (X : Alg p) :
    B p v v*ffVNRead p v k X = st p v X := by
    unfold ffVNRead
    rw [← mul_assoc,hk,one_mul]

theorem ff_vn_read_unit (p : N) (v : H p) (k : F) (hk : B p v v*k = 𝟙) :
    ffVNRead p v k (r181AlgebraOne p) = 𝟙 := by
    unfold ffVNRead r185VectorState
    rw [r181AlgebraOne_rep,mul_comm k,hk]

private theorem ff_vn_inverse_positive (e k : F) (he : 𝟘 ≤ e)
    (hk : e*k = 𝟙) : 𝟘 < k := by
    have hp : 𝟘 < e :=
      (TreeR.apart_of_mul_eq_one hk).elim (fun h => False.elim (TreeR.not_lt_of_le he h)) id
    have ha : TreeR.RApart k 𝟘 := TreeR.apart_of_mul_eq_one ((mul_comm k e).trans hk)
    cases ha with
    | inl h =>
      have hn := TreeR.mul_lt_mul_of_pos_left hp h
      rw [hk,mul_zero] at hn
      exact False.elim (TreeR.not_lt_of_le (TreeR.le_of_lt TreeR.zero_lt_one) hn)
    | inr h => exact h

theorem ff_vn_read_positive (p : N) (v : H p) (k : F) (hk : B p v v*k = 𝟙)
    (X : Alg p) :
    𝟘 ≤ ffVNRead p v k (r181AlgebraMul p (r181AlgebraStar p X) X) := by
    have hp := ff_vn_inverse_positive (B p v v) k (omegaHaarCompletion_pair_nonneg p v) hk
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp)
      (r181AlgebraStar_square_positive p X v)
    rw [mul_zero] at h
    exact h

theorem ff_vn_condition_independent (p : N) (v : H p)
    (w w' : TreeR.ApartW (B p v v)) :
    ffVNCondition p v w = ffVNCondition p v w' := by
    unfold ffVNCondition
    rw [TreeR.rinv_indep (B p v v) w w']

theorem ff_vn_condition_unit (p : N) (v : H p) (w : TreeR.ApartW (B p v v)) :
    ffVNCondition p v w (r181AlgebraOne p) = 𝟙 :=
    ff_vn_read_unit p v _ (TreeR.mul_rinv _ w)

theorem ff_vn_condition_positive (p : N) (v : H p)
    (w : TreeR.ApartW (B p v v)) (X : Alg p) :
    𝟘 ≤ ffVNCondition p v w (r181AlgebraMul p (r181AlgebraStar p X) X) :=
    ff_vn_read_positive p v _ (TreeR.mul_rinv _ w) X

theorem ff_vn_condition_available (p : N) (v : H p) (h : 𝟘 < B p v v) :
    Nonempty (TreeR.ApartW (B p v v)) :=
    TreeR.nonempty_apartW_of_apart (Or.inr h)

theorem ff_vn_projected_cut_reads (p : N) (a b : OmegaHaarAnchorIndex)
    (hd : r185AnchorDisjoint b a) (x : H p) (k : F)
    (hk : B p (P p a x) (P p a x)*k = 𝟙) :
    k*B p (P p a x) (P p a (P p a x)) = 𝟙 ∧
    k*B p (P p a x) (P p b (P p a x)) = 𝟘 := by
    constructor
    · rw [omegaHaarCompletion_reminimize_idem,mul_comm k,hk]
    · rw [omegaHaarCompletion_reminimize_disjoint_zero p b a x hd,
          omegaHaarCompletion_pair_zero_right,mul_zero]

theorem ff_vn_projected_repeat (p : N) (a : OmegaHaarAnchorIndex)
    (x : H p) (k : F) :
    ffVNRead p (P p a (P p a x)) k = ffVNRead p (P p a x) k := by
    rw [omegaHaarCompletion_reminimize_idem]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_vn_read_weighted
#print axioms LocalStar.Rootless.ff_vn_read_unit
#print axioms LocalStar.Rootless.ff_vn_read_positive
#print axioms LocalStar.Rootless.ff_vn_condition_independent
#print axioms LocalStar.Rootless.ff_vn_condition_unit
#print axioms LocalStar.Rootless.ff_vn_condition_positive
#print axioms LocalStar.Rootless.ff_vn_condition_available
#print axioms LocalStar.Rootless.ff_vn_projected_cut_reads
#print axioms LocalStar.Rootless.ff_vn_projected_repeat
