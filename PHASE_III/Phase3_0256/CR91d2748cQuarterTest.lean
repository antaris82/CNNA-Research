import Phase3_0256.CR91d2748cOutsideBank

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.OrbitShift CNNA.PortHolonomy CNNA.FiniteTurns

namespace CNNA.QuarterTest

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "Q" => r73HaarSqDist
local notation "U" => ((𝟘,𝟙) : C)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "J" => MovingSupport.Joint p c b t weak
local notation "T" => translate p c b t weak
local notation "R" => turn p c b t weak
local notation "X" => Acts p c b t weak

theorem unit : r173RotationUnit U := by
    change 𝟘 * (𝟘 : K) + 𝟙*𝟙 = 𝟙
    rw [zero_mul,one_mul,zero_add]

theorem mode (ht : (𝟙+r)*t=𝟙) (u : C) (a d : K)
    (i j : TreeN) (v : C) :
    T i j (P (a+d*u.1,d*u.2) v) = A p (S p a (T i j v)) (S p d (T i j (P u v))) := by
    have e : P (a+d*u.1,d*u.2) v = (a*v.1+d*(P u v).1,a*v.2+d*(P u v).2) := by
        dsimp only [r173RotationMul]
        rw [right_distrib,right_distrib,mul_assoc d,mul_assoc d,mul_assoc d,mul_assoc d,
            add_assoc,left_distrib,mul_neg,left_distrib,← add_assoc (d*(u.2*v.1)),
            add_comm (d*(u.2*v.1)) (a*v.2),add_assoc]
    rw [e,as_frame p c b t weak ht i j v,as_frame p c b t weak ht i j (P u v),
        as_frame p c b t weak ht i j (a*v.1+d*(P u v).1,a*v.2+d*(P u v).2)]
    apply omegaHaarCompletion_pair_ext p
    intro w
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        r169Frame_pair_right,right_distrib,left_distrib,mul_assoc]
    exact add_add_add_comm _ _ _ _

theorem linear (ht : (𝟙+r)*t=𝟙) (u : C) (a d : K)
    {x y : V p} (h : X u x y) : X (a+d*u.1,d*u.2) x (A p (S p a x) (S p d y)) := by
    induction h with
    | zero =>
        rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,
            omegaHaarCompletion_add_zero]
        exact .zero
    | mode i j v =>
        rw [← mode p c b t weak ht u a d i j v]
        exact .mode i j v
    | @add x y w z _ _ hx hw =>
        have e : A p (S p a (A p x w)) (S p d (A p y z)) =
            A p (A p (S p a x) (S p d y)) (A p (S p a w) (S p d z)) := by
            apply omegaHaarCompletion_pair_ext p
            intro l
            simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
                left_distrib]
            exact add_add_add_comm _ _ _ _
        rw [e]
        exact .add hx hw
    | scale k _ ih =>
        rw [omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm a k,
            mul_comm d k,← omegaHaarCompletion_scale_mul,← omegaHaarCompletion_scale_mul,
            ← omegaHaarCompletion_scale_add]
        exact .scale k ih

theorem asymptotic (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : J x)
    (u : C) (hu : r173RotationUnit u) (a d : K)
    (hq : r173RotationUnit (a+d*u.1,d*u.2)) (k : TreeN) :
    ∃ j, ∀ n, TreeN.PathLE j n →
        Q p (R (a+d*u.1,d*u.2) n x) (A p (S p a x) (S p d (R u n x))) ≤ ofQ (eps k) := by
    obtain ⟨i,hi⟩ := StrongTurns.shrink (a*a) (s (s (s (s k))))
    obtain ⟨j,hj⟩ := StrongTurns.shrink (d*d) (s (s (s (s k))))
    obtain ⟨z,hz,hxz⟩ := StrongTurns.approximate p c b t weak ht hx
        (TreeN.maxN (TreeN.maxN i j) (s (s k)))
    obtain ⟨w,hw⟩ := PortHolonomy.total p c b t weak u hz
    obtain ⟨l,hl⟩ := eventual p c b t weak ht u hu hw
    obtain ⟨m,hm⟩ := eventual p c b t weak ht _ hq (linear p c b t weak ht u a d hw)
    have hsmall : Q p x z ≤ ofQ (eps (TreeN.maxN i j)) :=
        TreeR.le_trans hxz (ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_left _ _)))
    have he : Q p x z ≤ ofQ (eps (s (s k))) :=
        TreeR.le_trans hxz (ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_right _ _)))
    have ha : a*a*Q p x z ≤ ofQ (eps (s (s (s (s k))))) :=
        TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg a)
            (TreeR.le_trans hsmall (ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_left _ _))))) hi
    have hd : d*d*Q p x z ≤ ofQ (eps (s (s (s (s k))))) :=
        TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg d)
            (TreeR.le_trans hsmall (ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_right _ _))))) hj
    refine ⟨TreeN.maxN l m,fun n hn => ?_⟩
    apply TreeR.le_trans (p3j_sqdist_triangle_bound p _ (R (a+d*u.1,d*u.2) n z) _)
    apply StrongTurns.combine
    · rw [MarkDynamics.distance p _ (FiniteTurns.pair p c b t weak ht _ hq n)]
      exact he
    · rw [hm n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn),
          ← hl n (TreeN.le_trans (TreeN.le_maxN_left _ _) hn),p3g_sqdist_symm]
      apply TreeR.le_trans (p3h_sqdist_add_bound p _ _ _ _)
      rw [p3h_sqdist_scale,p3h_sqdist_scale,MarkDynamics.distance p _ (FiniteTurns.pair p c b t weak ht u hu n)]
      exact StrongTurns.combine _ _ _ ha hd

theorem affine (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : J x)
    (u : C) (hu : r173RotationUnit u) {y : V p}
    (h : OmegaHaarCompletionConverges p (fun n => R u n x) y)
    (a d : K) (hq : r173RotationUnit (a+d*u.1,d*u.2)) :
    OmegaHaarCompletionConverges p (fun n => R (a+d*u.1,d*u.2) n x)
        (A p (S p a x) (S p d y)) := by
    apply (RayConvergence.limit_equiv p _ _ _ (asymptotic p c b t weak ht hx u hu a d hq)).mpr
    have hc : OmegaHaarCompletionConverges p (fun _ => S p a x) (S p a x) := by
        apply (r73_haarConverges_iff_sqDist p _ _).mpr
        intro k
        refine ⟨o,fun _ _ => ?_⟩
        rw [MarkGap.sq,add_neg_cancel,← ofQ_zero]
        exact ofQ_le_ofQ (eps_nonneg k)
    exact OutsideBank.sum_limit p _ _ _ _ hc (MarkSpan.scaled_limit p _ _ h d)

theorem quarter (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : J x) {y : V p}
    (h : OmegaHaarCompletionConverges p (fun n => R U n x) y) (q : C) (hq : r173RotationUnit q) :
    OmegaHaarCompletionConverges p (fun n => R q n x) (A p (S p q.1 x) (S p q.2 y)) := by
    have e : (q.1+q.2*𝟘,q.2*𝟙) = q := by rw [mul_zero,add_zero,mul_one]
    have hh := affine p c b t weak ht hx U unit h q.1 q.2
    change r173RotationUnit (q.1+q.2*𝟘,q.2*𝟙) → OmegaHaarCompletionConverges p
        (fun n => R (q.1+q.2*𝟘,q.2*𝟙) n x) (A p (S p q.1 x) (S p q.2 y)) at hh
    rw [e] at hh
    exact hh hq

theorem apart (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : J x)
    (u : C) (hu : r173RotationUnit u) (ha : TreeR.RApart u.2 𝟘) {y : V p}
    (h : OmegaHaarCompletionConverges p (fun n => R u n x) y) :
    ∃ z, ∀ q : C, r173RotationUnit q →
        OmegaHaarCompletionConverges p (fun n => R q n x) (A p (S p q.1 x) (S p q.2 z)) := by
    obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart ha
    have e : (-(d*u.1)+d*u.1,d*u.2) = U := by
        rw [neg_add_cancel,mul_comm d u.2,hd]
    have hh := affine p c b t weak ht hx u hu h (-(d*u.1)) d
    rw [e] at hh
    exact ⟨_,quarter p c b t weak ht hx (hh unit)⟩

theorem square (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : J x) {y : V p}
    (h : OmegaHaarCompletionConverges p (fun n => R U n x) y) :
    OmegaHaarCompletionConverges p (fun n => R U n y) (S p (-𝟙) x) := by
    have hu := r173Rotation_inv_unit U unit
    have hb := quarter p c b t weak ht hx h (r173RotationInv U) hu
    change OmegaHaarCompletionConverges p _ (A p (S p 𝟘 x) (S p (-𝟙) y)) at hb
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add] at hb
    have hn := MarkSpan.scaled_limit p _ _ hb (-𝟙)
    rw [omegaHaarCompletion_scale_mul,neg_mul,mul_neg,one_mul,neg_neg,omegaHaarCompletion_scale_one] at hn
    apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro k
    obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hn k
    refine ⟨i,fun n hni => ?_⟩
    rw [← MarkDynamics.distance p _ (FiniteTurns.pair p c b t weak ht (r173RotationInv U) hu n),
        FiniteTurns.inverse p c b t weak ht U unit,FiniteTurns.scale p c b t weak ht _ hu,
        p3g_sqdist_symm]
    exact hi n hni

theorem orthogonal (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : J x) {y : V p}
    (h : OmegaHaarCompletionConverges p (fun n => R U n x) y) : B p x y = 𝟘 := by
    have hh := OutsideBank.limit_pair p c b t weak ht U unit _ _ _ _ h
        (square p c b t weak ht hx h)
    rw [omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,omegaHaarCompletion_pair_comm p y x] at hh
    exact TimeDensity.double_zero _ hh.symm

theorem skew (ht : (𝟙+r)*t=𝟙) {x y z w : V p} (hz : J z)
    (h : OmegaHaarCompletionConverges p (fun n => R U n x) y)
    (g : OmegaHaarCompletionConverges p (fun n => R U n z) w) :
    B p x w = -B p y z := by
    have hh := OutsideBank.limit_pair p c b t weak ht U unit _ _ _ _ h
        (square p c b t weak ht hz g)
    rw [omegaHaarCompletion_pair_scale_right,neg_mul,one_mul] at hh
    exact hh.symm

theorem cosine (ht : (𝟙+r)*t=𝟙) {x y : V p} (hx : J x)
    (h : OmegaHaarCompletionConverges p (fun n => R U n x) y)
    (q : C) (hq : r173RotationUnit q) {z : V p}
    (g : OmegaHaarCompletionConverges p (fun n => R q n x) z) :
    B p z x = q.1 * B p x x := by
    have he := omegaHaarCompletion_limit_unique p _ _ _ g (quarter p c b t weak ht hx h q hq)
    rw [he,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_comm p y x,
        orthogonal p c b t weak ht hx h,mul_zero,add_zero]

theorem ray_error (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u)
    (f : Bool → V p) (hf : RayLaw p c b t weak u f) (d : Bool) (n : TreeN) :
    Q p (f d) (R u n (MemoryGeometry.ray p c b t d)) =
        cl104Pow r n * cl104Pow r n * ((𝟙 + -u.1) + (𝟙 + -u.1)) := by
    rw [RayConvergence.error p c b t weak ht u hu f hf]
    let i := FeedbackLaw.orders weak d n
    let x := MemoryGeometry.ray p c b t i
    have hx : J x := fun _ _ hm => hm i
    obtain ⟨g,hg⟩ := OutsideBank.existence p c b t weak ht U unit
    have hh := cosine p c b t weak ht hx
        (RayConvergence.converges p c b t weak ht U unit g hg i) u hu
        (RayConvergence.converges p c b t weak ht u hu f hf i)
    rw [MarkGap.sq,OutsideBank.gram p c b t weak ht u hu f hf,hh,
        MemoryLaw.ray_unit p c b t ht,mul_one,neg_add,neg_neg,add_comm (-u.1) 𝟙]

end CNNA.QuarterTest
