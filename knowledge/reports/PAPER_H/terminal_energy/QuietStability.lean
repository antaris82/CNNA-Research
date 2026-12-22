import QuietHorizon

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.QuietTerminal CNNA.QuietDecisionLogic CNNA.QuietHorizon
open CNNA.JointStep (rotor rotor_unit)
namespace CNNA.QuietStability

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_difference
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "R" => nativeOutletSurvival

variable (p : N) (c : CNNA.SixArm.Site)

def distSq (q x : C) : F := E p (A p (CNNA.SixArm.prepare p c q) (CNNA.SixArm.prepare p c x))

theorem prepare_pair (q x : C) :
        B p (CNNA.SixArm.prepare p c q) (CNNA.SixArm.prepare p c x) = q.1*x.1 + q.2*x.2 := by
    obtain ⟨hl,hr,ho⟩ := CNNA.SixArm.frame p c
    unfold CNNA.SixArm.prepare
    rw [r169Frame_pair _ _ _ _ _ hl hr ho,one_mul,one_mul]

theorem distance (q z : C) (hq : G q) (hz : G z) :
        distSq p c q (M q z) = (𝟙 + -z.1) + (𝟙 + -z.1) := by
    have hh : B p (CNNA.SixArm.prepare p c q) (CNNA.SixArm.prepare p c (M q z)) = z.1 := by
        rw [prepare_pair]
        have h : q.1*(M q z).1 + q.2*(M q z).2 = D q*z.1 := by
            let X := PE.var o
            let Y := PE.var (s o)
            let T := PE.var (s (s o))
            let U := PE.var (s (s (s o)))
            exact polyCheck_sound (lookup [q.1,q.2,z.1,z.2]) (show polyCheck
                (X*(X*T+ -(Y*U))+Y*(Y*T+X*U)) ((X*X+Y*Y)*T) = true from by decide +kernel)
        change D q = 𝟙 at hq
        rw [h,hq,one_mul]
    have hl : B p (CNNA.SixArm.prepare p c q) (CNNA.SixArm.prepare p c q) = 𝟙 :=
        (prepare_pair p c q q).trans hq
    have hr : B p (CNNA.SixArm.prepare p c (M q z)) (CNNA.SixArm.prepare p c (M q z)) = 𝟙 :=
        (prepare_pair p c _ _).trans (r173Rotation_mul_unit _ _ hq hz)
    rw [distSq,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,hl,hr,
        omegaHaarCompletion_pair_comm _ (CNNA.SixArm.prepare p c (M q z)) (CNNA.SixArm.prepare p c q),
        hh,neg_add,neg_neg,add_comm (-z.1)]

theorem dyadic_tilt (k : TreeN) :
        ∃ a t : F, 𝟘 < a ∧ 𝟘 < t ∧ G (a,t) ∧ (𝟙 + -a)+(𝟙 + -a) ≤ ofQ (eps k) := by
    let t := ofQ (eps (K := QStar) (s k))
    have ht : 𝟘 < t := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    have ht1 : t < 𝟙 := by
        have h := eps_lt_of_lt (K:=QStar) (TreeN.zero_lt_succ k)
        rw [eps_zero] at h
        rw [← ofQ_one]
        exact ofQ_lt_ofQ h
    have h2 := TreeR.mul_lt_mul_of_pos_left ht ht1
    rw [mul_one] at h2
    have hh := TreeR.add_lt_add_right (-(t*t)) (TreeR.lt_trans h2 ht1)
    rw [add_neg_cancel] at hh
    let a := r84C_sqrtR (𝟙+ -(t*t))
    have ha : a*a = 𝟙 + -(t*t) := r84C_sqrtR_square _ (TreeR.le_of_lt hh)
    have hu : G (a,t) := by
        change a*a+t*t = 𝟙
        rw [ha,add_assoc,neg_add_cancel,add_zero]
    have hp : 𝟘 < a := pos_of_pos_square a (r84C_sqrtR_nonneg _) (by rwa [ha])
    have hn : a ≤ 𝟙 := (unit_coord_bounds _ hu).1
    have he := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hn
    rw [mul_one,ha] at he
    have hs := TreeR.add_le_add_right (t*t) he
    rw [add_assoc,neg_add_cancel,add_zero] at hs
    have hr := TreeR.add_le_add_right (-a) hs
    rw [c109_add_neg_cancel_left] at hr
    have hw := TreeR.le_trans hr (TreeR.le_of_lt h2)
    have hv := TreeR.add_le_add hw hw
    unfold t at hv
    rw [← ofQ_add,eps_succ_add] at hv
    exact ⟨a,t,hp,ht,hu,hv⟩

private theorem tilted (q v : C) (m a t : F) (ha : M (csq q) v = creal m) :
        gap (M q (a,t)) v = m*(t*a+a*t) := by
    have he : csq (M q (a,t)) = M (csq (a,t)) (csq q) :=
        (c106_mul_four q (a,t) q (a,t)).trans (r173Rotation_mul_comm _ _)
    rw [gap,he,r173Rotation_mul_assoc,ha,r173Rotation_mul_comm _ (creal m),creal_scale]
    rfl

theorem perturb_both_sides (b : TreeN) (v : C) (hv : MomentSpec (R b) (rotor b) v) :
        ∃ q : C, G q ∧ Tied p c b q ∧
        ∀ k : TreeN, ∃ x y : C, G x ∧ G y ∧
            distSq p c q x ≤ ofQ (eps k) ∧ distSq p c q y ≤ ofQ (eps k) ∧
            𝟘 < gap x v ∧ gap y v < 𝟘 ∧ Fires p c b x ∧ Fires p c b y := by
    obtain ⟨q,hq,m,hm,ha,_⟩ := align b v hv
    refine ⟨q,hq,(tied_iff_zero p c b q v hq hv).mpr ?_,?_⟩
    · rw [gap,ha]
      rfl
    intro k
    obtain ⟨a,t,h1,h2,hu,hd⟩ := dyadic_tilt k
    have hn : G (a,-t) := r173Rotation_inv_unit (a,t) hu
    have hx := r173Rotation_mul_unit _ _ hq hu
    have hy := r173Rotation_mul_unit _ _ hq hn
    have hl : 𝟘 < gap (M q (a,t)) v := by
        rw [tilted q v m a t ha]
        exact TreeR.mul_pos hm (c109_pos_add (TreeR.le_of_lt (TreeR.mul_pos h2 h1)) (TreeR.mul_pos h1 h2))
    have hr : gap (M q (a,-t)) v < 𝟘 := by
        have hh := TreeR.add_lt_add_right (-(gap (M q (a,t)) v)) hl
        rw [zero_add,add_neg_cancel,tilted q v m a t ha] at hh
        rw [tilted q v m a (-t) ha,neg_mul,mul_neg,← neg_add,mul_neg]
        exact hh
    refine ⟨_,_,hx,hy,?_,?_,hl,hr,(fires_iff_gap p c b _ v hx hv).mpr (Or.inr hl),
        (fires_iff_gap p c b _ v hy hv).mpr (Or.inl hr)⟩
    · rw [distance p c q _ hq hu]
      exact hd
    · rw [distance p c q _ hq hn]
      exact hd

end CNNA.QuietStability
