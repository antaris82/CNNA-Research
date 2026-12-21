import Phase3_0256.CR91d2748cOutsideBank

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.OrbitShift CNNA.PortHolonomy CNNA.FeedbackLaw
open CNNA.PairedRadiation CNNA.WeightedPair

open PolyId
namespace CNNA.BankDefect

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
local notation "Q" => r173RotationInv
local notation "D" => omegaHaarCompletion_difference
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K)
local notation "r" => (cl104A b * cl104A b)
local notation "G" => (r*r)
local notation "M" => MemoryGeometry.ray p c b t
local notation "Y" => RayTurn.image p c b t
local notation "W" => MemoryGeometry.spare p c
local notation "E" => MovingFrame.embed p c b t false o
local notation "J" => BankPath.readBank p c
local notation "O" => write p c o
local notation "U" => cl104U p c.g.first c.k

theorem blank (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (f : Bool → V p)
    (hf : RayLaw p c b t true u f) (w : C) (d : Bool) : B p (O w) (f d) = 𝟘 := by
    apply p3f_pair_zero_of_strong_limit p _ _ _
        ((RayConvergence.partial_iff p c b t true ht u hu _).mp hf d)
    intro n
    induction n with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons hd n ih =>
        cases hd
        have h₀ (v : C) : B p (O w) (translate p c b t true o (s n) v) = 𝟘 := by
            change B p (translate p c b t true o o w) _ = _
            rw [wandering p c b t true ht,TreeN.add_zero,TreeN.add_zero,
                ite_eq_right (TreeN.succ_ne_zero n)]
        rw [RayConvergence.trainImage,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,h₀,ih,mul_zero,add_zero]

theorem compare (ht : (𝟙+r)*t=𝟙) (weak : Bool) (u : C) (f : Bool → V p)
    (hf : RayLaw p c b t weak u f)
    (hb : ∀ w d, B p (O w) (f d) = 𝟘) (d e : Bool) :
    B p (M e) (f d) = G * B p (M (follow weak e)) (f (follow weak d)) +
        B p (O (shape b e)) (O (P u (shape b d))) := by
    rw [← MemoryLaw.pair p c b t ht weak,MemoryLaw.on_ray p c b t ht,hf]
    have h₀ (w : C) (i : Bool) : B p (M i) (O w) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm,read_pair,MemoryLaw.ray_blank]
        dsimp only
        rw [mul_zero,mul_zero,add_zero]
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hb,h₀,
        mul_zero,zero_add,add_zero,mul_assoc]

theorem step (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (f : Bool → V p)
    (hf : RayLaw p c b t true u f) (d e : Bool) :
    B p (M e) (f d) =
        G * B p (M (!e)) (f (!d)) + (𝟙 + -G) * B p (M e) (Y u d) := by
    have hb (w : C) (i : Bool) : B p (O w) (Y u i) = 𝟘 := by
        rw [read_pair,RayTurn.image,MovingFrame.silent]
        dsimp only
        rw [mul_zero,mul_zero,add_zero]
    have h := compare p c b t ht false u _ (RayTurn.straight p c b t ht u) hb d e
    simp only [follow] at h
    rw [compare p c b t ht true u f hf (blank p c b t ht u hu f hf)]
    simp only [follow]
    have he (x y : K) (hh : x = G*x+y) : (𝟙 + -G)*x = y := by
        rw [right_distrib,one_mul,neg_mul,add_comm]
        exact (congrArg (fun z => -(G*x) + z) hh).trans (by rw [← add_assoc,neg_add_cancel,zero_add])
    rw [he _ _ h]

theorem solve (x y a z : K) (h : x = G*y+(𝟙 + -G)*a) (k : y = G*x+(𝟙 + -G)*z) :
    (𝟙+G)*x = a + G*z := by
    have hr : 𝟘 < r ∧ r < 𝟙 := PaperFNativeSampling.native_outlet_survival_interval b
    have hm := TreeR.mul_lt_mul_of_pos_left hr.1 hr.2
    rw [mul_one] at hm
    have hp := TreeR.add_lt_add_right (-G) (TreeR.lt_trans hm hr.2)
    rw [add_neg_cancel] at hp
    apply TreeR.mul_left_cancel_of_ne (r171Positive_ne_zero _ hp)
    rw [k] at h
    have hh : (𝟙 + -G)*((𝟙+G)*x) = x + -(G*(G*x)) := by
        rw [right_distrib,one_mul,neg_mul,right_distrib,one_mul,left_distrib,neg_add,
            ← add_assoc,add_assoc x,add_neg_cancel,add_zero]
    rw [hh,left_distrib,mul_comm (𝟙 + -G) (G*z),mul_assoc G z,mul_comm z (𝟙 + -G)]
    rw [left_distrib] at h
    exact (congrArg (fun w => w + -(G*(G*x))) h).trans (by
        rw [add_assoc (G*(G*x)),add_comm (G*(G*x)),add_assoc,add_neg_cancel,add_zero,add_comm])

def projected (u : C) (d : Bool) := A p (Y u d) (S p G (Y (Q u) d))
def residual (u : C) (f : Bool → V p) (d : Bool) := D p (S p (𝟙+G) (f d)) (projected p c b t u d)
local notation "R" => residual p c b t
local notation "X" => projected p c b t

theorem perpendicular (ht : (𝟙+r)*t=𝟙) (z : V p) (h : ∀ i, B p (M i) z = 𝟘) (v : C) :
    B p (E v) z = 𝟘 := by
    have hu : B p U z = 𝟘 := h false
    have hw : B p W z = 𝟘 := by
        have h₀ : B p (A p (S p (t*(cl104A b + cl104A b)) U)
            (S p (t*(cl104Beta b * cl104Beta b)) W)) z = 𝟘 := h true
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left,hu,mul_zero,zero_add] at h₀
        exact TreeR.eq_zero_of_mul_eq_zero_of_ne (BankPath.sine_ne b t ht)
            h₀
    change B p (r169Frame p U W v.1 v.2) z = _
    rw [r169Frame_pair_left,hu,hw,mul_zero,mul_zero,zero_add]

theorem remainder_energy (x y : V p) (h : B p y (D p x y) = 𝟘)
    (hx : B p x x = (𝟙+G)*(𝟙+G)) :
    B p (D p x y) (D p x y) = (𝟙+G)*(𝟙+G) + -(B p y y) := by
    have hh : B p y x = B p y y := by
        rw [omegaHaarCompletion_pair_difference_right] at h
        have h₀ := congrArg (fun u => u + B p y y) h
        rw [add_assoc,neg_add_cancel,add_zero,zero_add] at h₀
        exact h₀
    rw [omegaHaarCompletion_pair_difference_left,h,neg_zero,add_zero,
        omegaHaarCompletion_pair_difference_right,hx,omegaHaarCompletion_pair_comm p x y,hh]

theorem scalar_defect (u : C) (hu : r173RotationUnit u) :
    (𝟙+G)*(𝟙+G) + -(𝟙 + G*(u.1*u.1 + -(u.2*u.2)) +
        G*((u.1*u.1 + -(u.2*u.2)) + G*𝟙)) = G*((u.2+u.2)*(u.2+u.2)) := by
    let a := PE.var o
    let l := PE.var (s o)
    let k := PE.var (s (s o))
    let z := l*l + -(k*k)
    let e := PE.one
    have hp := polyCheck_sound (lookup [G,u.1,u.2]) (show polyCheck
        ((e+a)*(e+a) + -(e + a*z + a*(z + a*e)))
        (a*((k+k)*(k+k))+(a+a)*(e + -(l*l+k*k))) = true from by decide +kernel)
    change _ = G*((u.2+u.2)*(u.2+u.2))+(G+G)*(𝟙 + -(u.1*u.1+u.2*u.2)) at hp
    change u.1*u.1+u.2*u.2=𝟙 at hu
    rw [hu,add_neg_cancel,mul_zero,add_zero] at hp
    exact hp

theorem bank_dot (v w : C) : B p (E v) (E w) = v.1*w.1 + v.2*w.2 := by
    have h₀ := RayTurn.read_embed p c b t w
    have e₁ : B p U (E w) = w.1 := congrArg Prod.fst h₀
    have e₂ : B p W (E w) = w.2 := congrArg Prod.snd h₀
    change B p (r169Frame p U W v.1 v.2) (E w) = _
    rw [r169Frame_pair_left,e₁,e₂]

theorem same_ray_dot (ht : (𝟙+r)*t=𝟙) (u v : C) (d : Bool) :
    B p (Y u d) (Y v d) = u.1*v.1 + u.2*v.2 := by
    have h : r173RotationUnit (J (M d)) := by
        change (J (M d)).1*(J (M d)).1 + (J (M d)).2*(J (M d)).2 = 𝟙
        rw [← bank_dot p c b t,RayTurn.embed_read,MemoryLaw.ray_unit p c b t ht]
    unfold RayTurn.image
    rw [bank_dot,r173Rotation_mul_comm u,r173Rotation_mul_comm v,PortHolonomy.unit_dot _ h]

theorem cross_diag (ht : (𝟙+r)*t=𝟙) (u : C) (d : Bool) :
    B p (Y u d) (Y (Q u) d) = u.1*u.1 + -(u.2*u.2) := by
    rw [same_ray_dot p c b t ht,r173RotationInv,mul_neg]

theorem reverse_mixed (ht : (𝟙+r)*t=𝟙) (u : C) (d e : Bool) :
    B p (M (!e)) (Y u (!d)) = B p (M e) (Y (Q u) d) := by
    have h (v : C) (i : Bool) : B p (M i) (Y v i) = v.1 := by
        have hh := same_ray_dot p c b t ht r173RotationOne v i
        have hi : Y r173RotationOne i = M i := by
            rw [RayTurn.image,r173Rotation_mul_comm,r173Rotation_mul_one,RayTurn.embed_read]
        rw [hi,r173RotationOne,one_mul,zero_mul,add_zero] at hh
        exact hh
    have hm (i j : Bool) (v : C) : B p (M i) (Y v j) =
        (J (M i)).1*(P v (J (M j))).1 + (J (M i)).2*(P v (J (M j))).2 := by
        rw [← bank_dot p c b t,RayTurn.embed_read]
        rfl
    cases d <;> cases e
    · rw [h,h]; rfl
    · simp only [Bool.not_true,Bool.not_false,hm,BankPath.read_first,r173Rotation_mul_one]
      simp only [r173RotationOne,r173RotationMul,r173RotationInv,one_mul,zero_mul,add_zero,mul_neg]
      rw [mul_comm u.1,mul_comm u.2]
    · simp only [Bool.not_true,Bool.not_false,hm,BankPath.read_first,r173Rotation_mul_one]
      simp only [r173RotationOne,r173RotationMul,r173RotationInv,one_mul,zero_mul,add_zero,neg_mul,neg_neg]
      rw [mul_comm u.1,mul_comm u.2]
    · rw [h,h]; rfl

theorem orthogonal (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (f : Bool → V p)
    (hf : RayLaw p c b t true u f) (d : Bool) (v : C) :
    B p (E v) (R u f d) = 𝟘 := by
    apply perpendicular p c b t ht
    intro e
    have h := step p c b t ht u hu f hf (!d) (!e)
    rw [Bool.not_not,Bool.not_not,reverse_mixed p c b t ht] at h
    have he := solve b _ _ _ _ (step p c b t ht u hu f hf d e) h
    rw [residual,projected,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,he,add_neg_cancel]

theorem proj_perp (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (f : Bool → V p)
    (hf : RayLaw p c b t true u f) (d : Bool) :
    B p (X u d) (R u f d) = 𝟘 := by
    rw [projected,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        RayTurn.image,RayTurn.image,orthogonal p c b t ht u hu f hf,orthogonal p c b t ht u hu f hf,
        mul_zero,zero_add]

theorem exact_energy (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (f : Bool → V p)
    (hf : RayLaw p c b t true u f) (d : Bool) :
    B p (R u f d) (R u f d) = G*((u.2+u.2)*(u.2+u.2)) := by
    have hx : B p (S p (𝟙+G) (f d)) (S p (𝟙+G) (f d)) = (𝟙+G)*(𝟙+G) := by
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
            OutsideBank.gram p c b t true ht u hu f hf,MemoryLaw.ray_unit p c b t ht,mul_one]
    rw [residual,remainder_energy p b _ _ (proj_perp p c b t ht u hu f hf d) hx]
    have hb : r173RotationUnit (Q u) := PortHolonomy.orient_unit true u hu
    simp only [projected,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        RayTurn.image_pair p c b t u hu,RayTurn.image_pair p c b t (Q u) hb,
        MemoryLaw.ray_unit p c b t ht]
    rw [omegaHaarCompletion_pair_comm p (Y (Q u) d) (Y u d),cross_diag p c b t ht]
    exact scalar_defect b u hu

theorem projection_perp (x : V p) (v : C) : B p (E v) (D p x (E (J x))) = 𝟘 := by
    have hh : B p (E v) x = v.1*(J x).1 + v.2*(J x).2 :=
        r169Frame_pair_left p U W x v.1 v.2
    rw [omegaHaarCompletion_pair_difference_right,bank_dot,hh,add_neg_cancel]

theorem distance (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (f : Bool → V p)
    (hf : RayLaw p c b t true u f) (d : Bool) :
    ((𝟙+G)*(𝟙+G)) * r73HaarSqDist p (f d) (E (J (f d))) =
        G*((u.2+u.2)*(u.2+u.2)) := by
    let z := D p (f d) (E (J (f d)))
    have hh : B p (X u d) z = 𝟘 := by
        rw [projected,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            RayTurn.image,RayTurn.image,projection_perp,projection_perp,mul_zero,zero_add]
    have h₀ : B p (R u f d) z = (𝟙+G) * B p z z := by
        have h₁ : B p z z = B p (f d) z := by
            change B p (D p (f d) (E (J (f d)))) z = _
            rw [omegaHaarCompletion_pair_difference_left,projection_perp,neg_zero,add_zero]
        rw [residual,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
            hh,neg_zero,add_zero,h₁]
    have h₂ : B p z (R u f d) = B p (f d) (R u f d) := by
        rw [show z = D p (f d) (E (J (f d))) from rfl,omegaHaarCompletion_pair_difference_left,
            orthogonal p c b t ht u hu f hf,neg_zero,add_zero]
    have h₃ : B p (R u f d) (R u f d) = (𝟙+G)*B p (f d) (R u f d) := by
        change B p (D p (S p (𝟙+G) (f d)) (X u d)) (R u f d) = _
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
            proj_perp p c b t ht u hu f hf,neg_zero,add_zero]
    rw [← exact_energy p c b t ht u hu f hf d,h₃,← h₂,omegaHaarCompletion_pair_comm p z,
        h₀,← mul_assoc (𝟙+G) (𝟙+G),r73HaarSqDist,← omegaHaarCompletion_pair_self]

theorem outside (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (hn : u ≠ Q u)
    (f : Bool → V p) (hf : RayLaw p c b t true u f) (d : Bool) :
    ¬ MovingFrame.member p c b t true o (f d) := by
    rintro ⟨l,k,hk⟩
    have he : f d = E (l,k) := by
        have h₀ : f d = MovingFrame.embed p c b t true o (l,k) := hk
        have hz (g : V p → V p) (x : V p) : cnnaMemory_iter p g o x = x := rfl
        simp only [MovingFrame.embed,hz] at h₀ ⊢
        exact h₀
    have h₀ := distance p c b t ht u hu f hf d
    rw [he,RayTurn.read_embed,r73HaarSqDist,
        (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
        ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left,mul_zero] at h₀
    have h₁ : u.2 + u.2 ≠ 𝟘 := by
        intro hz
        exact (LoopCharacters.nonreal_iff u).mp hn (TimeDensity.double_zero _
            (add_left_cancel (hz.trans (add_neg_cancel u.2).symm)))
    have hr : r ≠ 𝟘 := r171Positive_ne_zero _ (PaperFNativeSampling.native_outlet_survival_interval b).1
    exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' hr hr) (TreeR.mul_ne_zero' h₁ h₁) h₀.symm

end CNNA.BankDefect
