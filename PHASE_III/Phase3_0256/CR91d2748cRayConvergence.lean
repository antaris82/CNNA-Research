import Phase3_0256.CR91d2748cRayTurn
import Phase3_0256.CR91d2748cStrongTurns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.OrbitShift CNNA.PortHolonomy CNNA.FiniteTurns CNNA.FeedbackLaw
open CNNA.PairedRadiation CNNA.WeightedPair

namespace CNNA.RayConvergence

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
local notation "D" => omegaHaarCompletion_difference
local notation "I" => UnaryPath.iterate
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "L" => cl104Pow r
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "M" => MemoryGeometry.ray p c b t
local notation "T" => translate p c b t weak
local notation "R" => turn p c b t weak
local notation "H" => RayTurn.image p c b t

def trainImage (u : C) (d : Bool) : TreeN → V p
    | [] => Z p
    | _ :: m => A p (S p (L m) (T o (s m) (P u (shape b (orders weak d m)))))
        (trainImage u d m)

local notation "W" => trainImage p c b t weak

theorem unroll (ht : (𝟙+r)*t=𝟙) (u : C) (f : Bool → V p)
    (hf : RayLaw p c b t weak u f) (d : Bool) (n : TreeN) :
    f d = A p (S p (L n) (I G n (f (orders weak d n)))) (W u d n) := by
    induction n with
    | nil =>
        change f d = A p (S p 𝟙 (f d)) (Z p)
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero]
    | cons hd n ih =>
        cases hd
        have h : I G n (f (orders weak d n)) =
            I G (s n) (F (f (orders weak d n))) := by
            rw [shift p G,(MemoryLaw.reversible p c b t ht weak _).1]
        rw [h,hf,cl104_iterate_add p G (backwards_add p c b t weak ht),
            cl104_iterate_scale p G (backwards_scale p c b t weak ht),
            omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,
            mul_comm (L n) r,omegaHaarCompletion_add_assoc] at ih
        exact ih

theorem blank_fixed (ht : (𝟙+r)*t=𝟙) (u : C) (d : Bool) (n : TreeN) :
    R u n (I G n (M d)) = I G n (M d) := by
    have hz (i : TreeN) (v : C) : B p (I G n (M d)) (T i n v) = 𝟘 := by
        rw [OrbitShift.translate,MarkDynamics.powers p G (backward_pair p c b t weak ht),
            omegaHaarCompletion_pair_comm,read_pair,MemoryLaw.ray_blank]
        dsimp only
        rw [mul_zero,mul_zero,zero_add]
    have h (m : TreeN) : sweep p c b t weak u n m (I G n (M d)) = I G n (M d) := by
        induction m with
        | nil => rfl
        | cons hd m ih =>
            rw [sweep,ih]
            exact r174AmbientRotation_fixed_of_orthogonal p _ _ _ u (hz m _) (hz m _)
    exact h (s (n+n))

theorem rotate_train (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u)
    (d : Bool) (n m : TreeN) (hm : TreeN.PathLE m n) :
    R u n (W r173RotationOne d m) = W u d m := by
    induction m with
    | nil =>
        exact fixed_normal p c b t weak u n (Z p)
            (fun _ _ _ => omegaHaarCompletion_pair_zero_left p _)
    | cons hd m ih =>
        cases hd
        rw [trainImage,trainImage,r173Rotation_mul_comm r173RotationOne,r173Rotation_mul_one,
            FiniteTurns.add p c b t weak ht u hu,FiniteTurns.scale p c b t weak ht u hu,
            ih (TreeN.le_of_lt (TreeN.lt_of_succ_le hm)),
            orbit p c b t weak ht u o (s m) n (TreeN.zero_le n) hm]

theorem launch (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u)
    (d : Bool) (n : TreeN) :
    R u n (M d) = A p (S p (L n) (I G n (M (orders weak d n)))) (W u d n) := by
    have hm : RayLaw p c b t weak r173RotationOne M := by
        intro j
        rw [MemoryLaw.on_ray p c b t ht,r173Rotation_mul_comm r173RotationOne,r173Rotation_mul_one]
    rw [unroll p c b t weak ht _ _ hm d n,
        FiniteTurns.add p c b t weak ht u hu,FiniteTurns.scale p c b t weak ht u hu,
        blank_fixed p c b t weak ht,rotate_train p c b t weak ht u hu d n n (TreeN.le_refl n)]

theorem shift_distance (x y z : V p) : Q p (A p x z) (A p y z) = Q p x y := by
        have h : D p (A p x z) (A p y z) = D p x y := by
            apply omegaHaarCompletion_pair_ext p
            intro w
            rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
                omegaHaarCompletion_pair_add_right,neg_add,add_add_add_comm,add_neg_cancel,add_zero,
                omegaHaarCompletion_pair_difference_right]
        rw [r73HaarSqDist,h]
        rfl

theorem error (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (f : Bool → V p)
    (hf : RayLaw p c b t weak u f) (d : Bool) (n : TreeN) :
    Q p (f d) (R u n (M d)) =
        L n * L n * Q p (f (orders weak d n)) (M (orders weak d n)) := by
    rw [unroll p c b t weak ht u f hf d n,launch p c b t weak ht u hu d n,
        shift_distance,p3h_sqdist_scale,MarkDynamics.distance p (I G n)
            (MarkDynamics.powers p G (backward_pair p c b t weak ht) n)]

theorem converges (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (f : Bool → V p)
    (hf : RayLaw p c b t weak u f) (d : Bool) :
    OmegaHaarCompletionConverges p (fun n => R u n (M d)) (f d) := by
    have h (e : Bool) : ConvergesTo (fun n => L n * L n * Q p (f e) (M e)) 𝟘 := by
        have hp := PaperFOutletLimit.fixed_tail_limit b
        have hh := TreeR.converges_mul (TreeR.converges_mul hp hp)
            (omegaRealConverges_constant (Q p (f e) (M e)))
        rw [mul_zero,zero_mul] at hh
        exact hh
    apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro k
    obtain ⟨i,hi⟩ := h false k
    obtain ⟨j,hj⟩ := h true k
    refine ⟨TreeN.maxN i j,fun n hn => ?_⟩
    rw [error p c b t weak ht u hu f hf]
    cases orders weak d n
    · have h₀ := (hi n (TreeN.le_trans (TreeN.le_maxN_left _ _) hn)).1
      rw [zero_add] at h₀
      exact h₀
    · have h₁ := (hj n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)).1
      rw [zero_add] at h₁
      exact h₁

theorem straight_limit (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (d : Bool) :
    OmegaHaarCompletionConverges p (fun n => turn p c b t false u n (M d)) (H u d) :=
    converges p c b t false ht u hu _ (RayTurn.straight p c b t ht u) d

theorem partial_action (ht : (𝟙+r)*t=𝟙) (u : C) (d : Bool) (n : TreeN) :
    Acts p c b t weak u (partialTrain p c b t weak d n) (W u d n) := by
    rw [finite_sum p c b t weak ht]
    induction n with
    | nil => exact .zero
    | cons hd n ih =>
        exact .add (.scale (L n) (.mode o (s n) (shape b (orders weak d n)))) ih

theorem limit_equiv (x y : TreeN → V p) (z : V p)
    (h : ∀ k, ∃ j, ∀ n, TreeN.PathLE j n → Q p (x n) (y n) ≤ ofQ (eps k)) :
    OmegaHaarCompletionConverges p x z ↔ OmegaHaarCompletionConverges p y z := by
    have transfer (f g : TreeN → V p)
        (he : ∀ k, ∃ j, ∀ n, TreeN.PathLE j n → Q p (f n) (g n) ≤ ofQ (eps k))
        (hf : OmegaHaarCompletionConverges p f z) : OmegaHaarCompletionConverges p g z := by
        apply (r73_haarConverges_iff_sqDist p _ _).mpr
        intro k
        obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hf (s (s k))
        obtain ⟨j,hj⟩ := he (s (s k))
        refine ⟨TreeN.maxN i j,fun n hn => ?_⟩
        exact TreeR.le_trans (p3j_sqdist_triangle_bound p _ (f n) _)
            (StrongTurns.combine _ _ k (hi n (TreeN.le_trans (TreeN.le_maxN_left _ _) hn))
                (hj n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)))
    refine ⟨transfer x y h,transfer y x ?_⟩
    intro k
    obtain ⟨j,hj⟩ := h k
    refine ⟨j,fun n hn => ?_⟩
    rw [p3g_sqdist_symm]
    exact hj n hn

theorem law_iff (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (f : Bool → V p) :
    RayLaw p c b t weak u f ↔ ∀ d, OmegaHaarCompletionConverges p (fun n => R u n (M d)) (f d) := by
    refine ⟨fun h d => converges p c b t weak ht u hu f h d,?_⟩
    intro h d
    have hx : MovingSupport.Joint p c b t weak (M d) := fun _ _ hm => hm d
    have h₁ : OmegaHaarCompletionConverges p (fun n => R u n (F (M d))) (F (f d)) := by
        apply (limit_equiv p _ (fun n => F (R u n (M d))) _ ?_).mpr
        · exact MarkDynamics.continuous p F (MemoryLaw.pair p c b t ht weak) _ _ (h d)
        · intro k
          obtain ⟨j,hj⟩ := StrongTurns.uniform_both p c b t weak ht hx k
          exact ⟨j,fun n hn => (hj u hu n n hn hn).1⟩
    apply omegaHaarCompletion_limit_unique p _ _ _ h₁
    apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro k
    obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist p _ _).mp
        (MarkSpan.scaled_limit p _ _ (h (follow weak d)) r) k
    refine ⟨j,fun n hn => ?_⟩
    rw [MemoryLaw.on_ray p c b t ht,FiniteTurns.add p c b t weak ht u hu,
        FiniteTurns.scale p c b t weak ht u hu]
    have hw : R u n (write p c o (shape b d)) = write p c o (P u (shape b d)) :=
        orbit p c b t weak ht u o o n (TreeN.zero_le n) (TreeN.zero_le n) _
    rw [hw,shift_distance]
    exact hj n hn

theorem partial_iff (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (f : Bool → V p) :
    RayLaw p c b t weak u f ↔ ∀ d, OmegaHaarCompletionConverges p (W u d) (f d) := by
    rw [law_iff p c b t weak ht u hu]
    apply forall_congr'
    intro d
    apply limit_equiv
    intro k
    obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist p _ _).mp
        (reconstruction p c b t weak ht d) k
    refine ⟨j,fun n hn => ?_⟩
    have he : partialTrain p c b t weak d n = W r173RotationOne d n := by
        exact single_valued p c b t weak ht r173RotationOne r173Rotation_one_unit
            (endpoints p c b t weak _ (partial_action p c b t weak ht u d n)).1
            (partial_action p c b t weak ht r173RotationOne d n)
    rw [← rotate_train p c b t weak ht u hu d n n (TreeN.le_refl n),← he,
        MarkDynamics.distance p (R u n) (FiniteTurns.pair p c b t weak ht u hu n)]
    exact hj n hn

theorem bank_iff (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) :
    (∃ f : Bool → V p, (∀ d : Bool, OmegaHaarCompletionConverges p (fun n => R u n (M d)) (f d)) ∧
        ∀ d, MovingFrame.member p c b t weak o (f d)) ↔ weak=false ∨ u=r173RotationInv u := by
    rw [← RayTurn.classification p c b t ht weak u]
    apply exists_congr
    intro f
    rw [law_iff p c b t weak ht u hu]

theorem image_iff (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) :
    (∀ d, OmegaHaarCompletionConverges p (fun n => R u n (M d)) (H u d)) ↔
        weak=false ∨ u=r173RotationInv u :=
    (law_iff p c b t weak ht u hu _).symm.trans (RayTurn.image_iff p c b t ht weak u)

end CNNA.RayConvergence
