import Phase3_0240.CL140SharpCost
import Phase3_0240.CL140AttainCost

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.PaperFMemoryCost

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "K" => OmegaHaarAnchorIndex
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale

variable (p : N) (old target : K)

def CanReduce (x m : H p) (k ε : F) : Prop :=
    ∃ y, B p x y = 𝟘 ∧ P p old y = m ∧ E p y ≤ E p m + ε ∧
        E p (P p target (A p x y)) ≤ (𝟙 + -k)*(𝟙 + -k)*E p (P p target x)

theorem necessary (hd : ∀ v, P p target (P p old v) = Z p)
    (x m : H p) (hx : P p old x = Z p) (k ε : F) (hk : 𝟘 ≤ k) (hm : k ≤ 𝟙)
    (he : CanReduce p old target x m k ε) :
    k*k*E p (P p target x)*E p x ≤ E p (Q p target x)*ε := by
    obtain ⟨y,ho,hr,hy,hw⟩ := he
    rw [← hr] at hy
    exact TreeR.le_trans (sharp_loss p old target hd x y k hk hm ho hx hw)
        (TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p _)
            (leakage_budget p old y ε hy))

theorem budget_iff (hd : ∀ v, P p target (P p old v) = Z p)
    (x m : H p) (hx : P p old x = Z p) (hr : P p old m = m)
    (hc : 𝟘 < E p (Q p target x)) (k ε : F) (hk : 𝟘 ≤ k) (hm : k ≤ 𝟙) :
    CanReduce p old target x m k ε ↔
        k*k*E p (P p target x)*E p x ≤ E p (Q p target x)*ε := by
    refine ⟨necessary p old target hd x m hx k ε hk hm,?_⟩
    intro he
    obtain ⟨y,ho,hq,_,hw,hy⟩ := attain_cost p old target hd x m hx hr hc k
    refine ⟨y,ho,hq,?_,?_⟩
    · rw [omegaHaarCompletion_reminimize_pythagoras p old y,hq]
      apply TreeR.add_le_add_left
      apply TreeR.le_of_not_lt
      intro h
      rw [← hy] at he
      exact TreeR.not_lt_of_le he (TreeR.mul_lt_mul_of_pos_left hc h)
    · rw [hw]; exact TreeR.le_refl _

theorem no_outside (hd : ∀ v, P p target (P p old v) = Z p)
    (x m : H p) (hx : P p old x = Z p) (hb : 𝟘 < E p (P p target x))
    (hc : E p (Q p target x) = 𝟘) (k ε : F) (hk : 𝟘 < k) (hm : k ≤ 𝟙) :
    ¬ CanReduce p old target x m k ε := by
    intro h
    have e := necessary p old target hd x m hx k ε (TreeR.le_of_lt hk) hm h
    rw [omegaHaarCompletion_reminimize_pythagoras p target x,hc,add_zero,zero_mul] at e
    exact TreeR.not_lt_of_le e (TreeR.mul_pos (TreeR.mul_pos (TreeR.mul_pos hk hk) hb) hb)

theorem transported_bound (hd : ∀ v, P p target (P p old v) = Z p)
    (T : H p → H p) (ha : ∀ u v, T (A p u v) = A p (T u) (T v))
    (hi : ∀ u v, B p (T u) (T v) = B p u v)
    (x y : H p) (hx : P p old (T x) = Z p) (ho : B p x y = 𝟘)
    (k ε : F) (hk : 𝟘 ≤ k) (hm : k ≤ 𝟙)
    (hy : E p y ≤ E p (P p old (T y)) + ε)
    (hw : E p (P p target (T (A p x y))) ≤ (𝟙 + -k)*(𝟙 + -k)*E p (P p target (T x))) :
    k*k*E p (P p target (T x))*E p x ≤ E p (Q p target (T x))*ε := by
    have h (z : H p) : E p (T z) = E p z := by
        rw [← omegaHaarCompletion_pair_self,hi,omegaHaarCompletion_pair_self]
    rw [ha] at hw
    rw [← h y] at hy
    rw [← h x]
    exact necessary p old target hd (T x) _ hx k ε hk hm ⟨T y,(hi x y).trans ho,rfl,hy,hw⟩

end CNNA.PaperFMemoryCost
