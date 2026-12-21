import Phase3_0126.SpinFaithfulness

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperH
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "K" => R175Scalar
local notation "Q" => Quat.H4 K
local notation "J" => ResponseSpinFixture.LiftedUnit
local notation "l" => p3ebHamiltonLift
local notation "e" => p3ea_oneH
local notation "m" => Quat.hmulS (𝟙 : K)
local notation "d" => p3ea_dotH
local notation "i0" => (true,false,false)
local notation "j0" => (true,true,true)
local notation "k0" => (false,true,false)

variable {p : N} (F : R175Frame p) (T : R165Endo p)
local notation "W" => p3ea_writeH p F
local notation "R" => p3ea_readH p F
local notation "B" => omegaHaarCompletion_pair p
local notation "C" => omegaHaarCompletion_scale p
local notation "L" => p3ea_leftH p F

def spinCommutes : Prop :=
    ∀ q : J, ∀ x : Q, T (L (l q) (W x)) = L (l q) (T (W x))

variable (ht : R165SelfAdjoint p T) (hc : spinCommutes F T)

include hc in
theorem spin_columns (q : J) : T (W (l q)) = W (m (l q) (R (T (W e)))) := by
    have h := hc q e
    unfold p3ea_leftH at h
    rw [p3ea_read_writeH] at h
    have h1 : m (l q) e = l q := Quat.hmulS_one_right _ _
    rw [h1] at h
    exact h

include ht hc in
theorem spin_balance (q : J) :
    d (l q) (R (T (W e))) = d e (m (l q) (R (T (W e)))) := by
    have h := ht (W (l q)) (W e)
    rw [omegaHaarCompletion_pair_comm p _ (W e),spin_columns F T hc q,
        p3ea_hpair,p3ea_hpair,p3ea_read_writeH] at h
    exact h.symm

include ht hc in
theorem spin_real_column :
    R (T (W e)) = ⟨(R (T (W e))).a,𝟘,𝟘,𝟘⟩ := by
    have hi := spin_balance F T ht hc i0
    have hj := spin_balance F T ht hc j0
    have hk := spin_balance F T ht hc k0
    simp only [p3ebHamiltonLift,p3ea_dotH,p3ea_oneH,Quat.hmulS,Zorn.dot3,
        one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero] at hi hj hk
    exact Quat.h4_ext rfl (r166Real_eq_neg_zero _ hi)
        (r166Real_eq_neg_zero _ hj) (r166Real_eq_neg_zero _ hk)

include ht hc in
theorem spin_row (q : J) (v : OmegaHaarNamedEnergyCompletion p) :
    d (l q) (R (T v)) = (R (T (W e))).a * d (l q) (R v) := by
    have h := ht (W (l q)) v
    rw [spin_columns F T hc q,p3ea_hpair,p3ea_hpair] at h
    rw [← h,spin_real_column F T ht hc]
    simp only [Quat.hmulS,Zorn.dot3,Zorn.crs,p3ea_dotH,mul_zero,
        neg_zero,add_zero,zero_add,left_distrib,mul_assoc]
    rw [mul_left_comm (l q).a]

include ht hc in
theorem spin_clock_scalar (x : Q) : T (W x) = C (R (T (W e))).a (W x) := by
    have h1 := spin_row F T ht hc ResponseSpinFixture.one
    have hi := spin_row F T ht hc i0
    have hj := spin_row F T ht hc j0
    have hk := spin_row F T ht hc k0
    simp only [ResponseSpinFixture.one,p3ebHamiltonLift,p3ea_dotH,one_mul,
        zero_mul,zero_add,add_zero] at h1 hi hj hk
    apply omegaHaarCompletion_pair_ext p
    intro v
    rw [← ht,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p _ (W x),
        omegaHaarCompletion_pair_comm p v (W x),p3ea_hpair,p3ea_hpair]
    unfold p3ea_dotH
    rw [h1,hi,hj,hk,left_distrib,left_distrib,left_distrib,
        mul_left_comm x.a,mul_left_comm x.x1,mul_left_comm x.x2,mul_left_comm x.x3]

theorem spin_commutes_iff (hs : R165SelfAdjoint p T) :
    spinCommutes F T ↔ ∃ r : K, ∀ x : Q, T (W x) = C r (W x) := by
    constructor
    · intro h
      exact ⟨_,spin_clock_scalar F T hs h⟩
    · rintro ⟨r,h⟩ q x
      have hscale (y : OmegaHaarNamedEnergyCompletion p) :
          L (l q) (C r y) = C r (L (l q) y) := by
          apply omegaHaarCompletion_pair_ext p
          intro v
          rw [omegaHaarCompletion_pair_comm,
              p3ea_leftH_adjoint,omegaHaarCompletion_pair_scale_left,
              omegaHaarCompletion_pair_scale_right,
              omegaHaarCompletion_pair_comm p v,p3ea_leftH_adjoint]
      rw [h x,hscale]
      exact h (m (l q) (R (W x)))

theorem spin_zero_lock (hs : R165SelfAdjoint p T) (h : spinCommutes F T)
    (hz : T (W e) = omegaHaarCompletion_zero p) (x : Q) :
    T (W x) = omegaHaarCompletion_zero p := by
    rw [spin_clock_scalar F T hs h,hz]
    change C (B (omegaHaarCompletion_zero p) F.a) (W x) = _
    rw [omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_scale_zero]

section
variable (o : N) (b : TreeN) (c : Child (r248Arity b)) (w : R248Word b)
local notation "M" => p3fFrame4 o b c w
local notation "V" => p3ebVisibleAct o b (c::w)
local notation "E" => r175Embed o M

theorem visible_fixed_iff (x : R175Coordinates) :
    (∀ q : J, V (ResponseSpinFixture.visible q) (E x) = E x) ↔
      x.y2 = 𝟘 ∧ x.y3 = 𝟘 ∧ x.y4 = 𝟘 := by
    constructor
    · intro h
      have hi := h i0
      have hk := h k0
      rw [p3ed_response_diagonal] at hi hk
      have a := (r175Embed_injective o M _ _ hi).symm
      have z := (r175Embed_injective o M _ _ hk).symm
      exact ⟨r166Real_eq_neg_zero _ (congrArg Cliff.V4.y2 z),
          r166Real_eq_neg_zero _ (congrArg Cliff.V4.y3 a),
          r166Real_eq_neg_zero _ (congrArg Cliff.V4.y4 a)⟩
    · rintro ⟨i,j,k⟩ q
      rw [p3ed_response_diagonal]
      have h0 (a : Bool) : p3edSign a (𝟘 : K) = 𝟘 := by
          cases a
          · rfl
          · exact neg_zero
      change E ⟨x.y1,p3edSign q.2.1 x.y2,p3edSign (Bool.xor q.1 q.2.1) x.y3,p3edSign q.1 x.y4⟩ = E x
      cases x
      dsimp only at i j k ⊢
      rw [i,j,k,h0,h0,h0]

theorem marked_spin_clock (A : R165Endo o) (ha : R165SelfAdjoint o A)
    (hc' : spinCommutes M A)
    (h0 : A (p3ea_writeH o M e) = omegaHaarCompletion_zero o)
    (x : R175Coordinates) : A (E x) = omegaHaarCompletion_zero o := by
    exact spin_zero_lock M A ha hc' h0 (r175ToHamilton x)

end
end LocalStar.Rootless.PaperH
