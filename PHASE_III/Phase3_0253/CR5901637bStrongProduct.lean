import Phase3_0250.CL160NativeO6Concurrent
import Phase3_0212.CR19b74OutletNonfinite
import Phase3_0010.PresentedClosure

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent

namespace CNNA.StrongProduct

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "L" => ffLateralLimit
local notation "E" => r181ResponseEval
local notation "Q" => r73HaarSqDist
local notation "C" => OmegaHaarCompletionConverges
local notation "R" => R181ResponseExpr

set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable (p : N)

def Stages (t : TreeN → R) (F : H p → H p) : Prop :=
    (∀ n x y, B p (E p (t n) x) (E p (t n) y) = B p x y) ∧
        ∀ x, C p (fun n => E p (t n) x) (F x)

theorem distance (T : H p → H p) (h : ∀ x y, B p (T x) (T y) = B p x y)
    (x y : H p) : Q p (T x) (T y) = Q p x y := by
    unfold r73HaarSqDist
    simp only [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,h]

theorem compose (t u : TreeN → R) (F G : H p → H p) (ht : Stages p t F) (hu : Stages p u G) :
    Stages p (fun n => .product (t n) (u n)) (fun x => F (G x)) := by
    constructor
    · intro n x y
      exact (ht.1 n _ _).trans (hu.1 n x y)
    intro x
    apply (r73_haarConverges_iff_sqDist p _ _).2
    intro k
    obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist p _ _).1 (ht.2 (G x)) (s (s k))
    obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist p _ _).1 (hu.2 x) (s (s k))
    refine ⟨i+j, fun m hm => ?_⟩
    change Q p (F (G x)) (E p (t m) (E p (u m) x)) ≤ _
    apply TreeR.le_trans (p3j_sqdist_triangle_bound p _ (E p (t m) (G x)) _)
    rw [distance p _ (ht.1 m),← omegaRealFourEps_shift k]
    exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
        (hi m (TreeN.le_trans (TreeN.le_add_right i j) hm)))
        (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
        (hj m (TreeN.le_trans (TreeN.le_add_left j i) hm)))

theorem fixed (J : H p → H p) (hj : ∀ x y, B p (J x) (J y) = B p x y)
    (e : R) (he : ∀ x, E p e x = J x) : Stages p (fun _ => e) J := by
    constructor
    · intro n x y
      rw [he,he,hj]
    intro x
    apply (r73_haarConverges_iff_sqDist p _ _).2
    intro k
    refine ⟨o,fun m _ => ?_⟩
    unfold r73HaarSqDist
    rw [he,(omegaHaarCompletion_difference_zero_iff p _ _).2 rfl,
        ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right,← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (eps_nonneg k)

theorem window (g : FFLateralSite) :
    Stages p (ffWindowDirection p g false) (L p g false) := by
    have h (n : TreeN) (x : H p) :
        omegaHaarCompletion_energy p (E p (ffWindowDirection p g false n) x) =
        omegaHaarCompletion_energy p x :=
        (ff_window_step_energy p g.node g.arity g.out g.inlet
            (fun he => g.separate (congrArg Child.idx he)) n x).1
    refine ⟨?_,ff_lateral_limit p g false⟩
    intro n x y
    unfold omegaHaarCompletion_pair
    rw [← r181ResponseEval_add,h,h,h]

theorem cell_pair (g : FFLateralSite) (k : Child (r248Arity g.arity)) (hk : k.idx ≠ g.out.idx)
    (b : TreeN) (x y : H p) :
    B p (ewBridgeOutletCell p g k b x) (ewBridgeOutletCell p g k b y) = B p x y := by
    rw [← ff_lateral_limit_pair p g false]
    exact cl104_step_pair p g k hk b x y

def outlet (g : FFLateralSite) (k : Child (r248Arity g.arity)) (b n : TreeN) : R :=
    .product (ffWindowDirection p g false n) (cl104OutletCellCutExpr p g k b)

theorem outlet_stages (g : FFLateralSite) (k : Child (r248Arity g.arity)) (hk : k.idx ≠ g.out.idx)
    (b : TreeN) : Stages p (outlet p g k b) (ewBridgeOutletStep p g k b) :=
    compose p _ _ (L p g false) (ewBridgeOutletCell p g k b) (window p g) (fixed p _ (cell_pair p g k hk b) _ (cl104_outlet_cell_cut_expr_eval p g k b))

variable (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second

def paired (n : TreeN) : R :=
    .product (outlet p h c.k b n) (outlet p g c.k b n)

theorem paired_stages : Stages p (paired p c b) (run p c b) :=
    compose p _ _ (ewBridgeOutletStep p h c.k b) (ewBridgeOutletStep p g c.k b) (outlet_stages p h c.k c.lo b) (outlet_stages p g c.k c.ko b)

theorem corrected (J : H p → H p) (hj : ∀ x y, B p (J x) (J y) = B p x y)
    (e : R) (he : ∀ x, E p e x = J x) :
    ∃ t : TreeN → R, (∀ n x y, B p (E p (t n) x) (E p (t n) y) = B p x y) ∧
        ∀ x, C p (fun n => E p (t n) x) (J (run p c b x)) :=
    ⟨_,compose p _ _ _ _ (fixed p J hj e he) (paired_stages p c b)⟩


def firstSectors (f : FFLateralSite) : R :=
    .sum (.sector (ffBufferRead f.node f.arity f.out))
         (.sector (ffBufferRead f.node f.arity f.inlet))

theorem sector_pair (f : FFLateralSite) (x y : H p) :
    B p x (E p (firstSectors f) y) = B p (E p (firstSectors f) x) y := by
    simp only [firstSectors,r181ResponseEval,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_reminimize_selfAdjoint]

theorem outside (f : FFLateralSite) (x : H p) :
    L p f true (D p x (E p (firstSectors f) x)) = D p x (E p (firstSectors f) x) := by
    apply ff_lateral_limit_off_bank
    intro j
    have hu : E p (firstSectors f) (ffLateralOut p f j) = ffLateralOut p f j := by
        unfold ffLateralOut firstSectors
        simp only [r181ResponseEval]
        rw [ff_buffer_read_same,ff_buffer_read_cross p f.node f.arity f.inlet f.out (Ne.symm f.separate),
            omegaHaarCompletion_add_zero]
    have hv : E p (firstSectors f) (ffLateralIn p f j) = ffLateralIn p f j := by
        unfold ffLateralIn firstSectors
        simp only [r181ResponseEval]
        rw [ff_buffer_read_same,ff_buffer_read_cross p f.node f.arity f.out f.inlet f.separate,
            omegaHaarCompletion_zero_add]
    constructor
    · rw [omegaHaarCompletion_pair_difference_right,sector_pair,hu,add_neg_cancel]
    · rw [omegaHaarCompletion_pair_difference_right,sector_pair,hv,add_neg_cancel]

theorem split (f : FFLateralSite) (x : H p) :
    L p f false x = A p (E p (firstSectors f) (L p f false x))
          (A p x (omegaHaarCompletion_scale p (-𝟙) (E p (firstSectors f) x))) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    have hh := ff_lateral_limit_adjoint p f true (D p z (E p (firstSectors f) z)) x
    rw [outside,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left] at hh
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        sector_pair,neg_mul,one_mul]
    rw [hh,add_comm,Bool.not_true,LocalStar.sub_add_cancel']

theorem spectator (f : FFLateralSite) (k : Child (r248Arity f.arity)) (hk : k.idx ≠ f.out.idx)
    (b : TreeN) (u : Child (r248Arity f.arity))
    (hu : u.idx ≠ f.out.idx) (hi : u.idx ≠ f.inlet.idx) (hv : u.idx ≠ k.idx) (x : H p) :
    P p (ffBufferRead f.node f.arity u) (ewBridgeOutletStep p f k b x) =
        P p (ffBufferRead f.node f.arity u) x := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    let a := ffBufferRead f.node f.arity u
    have hu₀ : P p a (cl104U p f k) = omegaHaarCompletion_zero p :=
        ff_buffer_read_cross p f.node f.arity u k hv o
    have hw₀ : P p a (ffLateralOut p f o) = omegaHaarCompletion_zero p :=
        ff_buffer_read_cross p f.node f.arity u f.out hu o
    have h₀ : B p (cl104U p f k) (P p a y) = 𝟘 := by
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,hu₀,omegaHaarCompletion_pair_zero_left]
    have h₁ : B p (ffLateralOut p f o) (P p a y) = 𝟘 := by
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,hw₀,omegaHaarCompletion_pair_zero_left]
    have ht : ewBridgeOutletStep p f k b (P p a y) = P p a y := by
        rw [ewBridgeOutletStep,cl104_rot_spectator p f k b _ h₀ h₁]
        exact ff_lateral_other_cut_fixed p f false u hu hi y
    have hs := cl104_step_pair p f k hk b (P p a y) x
    rw [ht] at hs
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,← omegaHaarCompletion_reminimize_selfAdjoint]
    exact hs

theorem extract (x : H p) :
    E p (firstSectors g) (run p c b x) =
        E p (firstSectors g) (ewBridgeOutletStep p g c.k b x) := by
    unfold run
    have h₁ := spectator p h c.k c.lo b c.g.first.out c.g.outOut c.g.outIn (Ne.symm c.ko)
        (ewBridgeOutletStep p g c.k b x)
    have h₂ := spectator p h c.k c.lo b c.g.first.inlet c.g.inOut c.g.inIn (Ne.symm c.ki)
        (ewBridgeOutletStep p g c.k b x)
    apply congr (congrArg (A p) h₁) h₂

theorem not_finite (T : R) : run p c b ≠ E p T := by
    intro ht
    let u := cl104OutletCellCutExpr p g c.k b
    let a := firstSectors g
    apply cl104_outlet_not_cut_expr p g c.k c.ko b
        (.sum (.product a T) (.sum u (.scale (-𝟙) (.product a u))))
    funext x
    change ewBridgeOutletStep p g c.k b x =
        A p (E p a (E p T x)) (A p (E p u x) (omegaHaarCompletion_scale p (-𝟙) (E p a (E p u x))))
    unfold a u
    rw [← ht,extract,cl104_outlet_cell_cut_expr_eval]
    exact split p g (ewBridgeOutletCell p g c.k b x)

theorem corrected_not_finite (J : H p → H p) (hj : ∀ x y, B p (J x) (J y) = B p x y)
    (e : R) (he : ∀ x, E p e x = J x) (T : R) :
    (fun x => J (run p c b x)) ≠ E p T := by
    intro ht
    apply not_finite p c b (.product (r181ResponseStar e) T)
    funext x
    apply omegaHaarCompletion_pair_ext p
    intro y
    change B p y (run p c b x) = B p y (E p (r181ResponseStar e) (E p T x))
    rw [← r181ResponseStar_pair,he,← ht]
    exact (hj y (run p c b x)).symm

theorem corrected_not_word (J : H p → H p) (hj : ∀ x y, B p (J x) (J y) = B p x y)
    (e : R) (he : ∀ x, E p e x = J x) (w : List OmegaHaarAnchorIndex) :
    (fun x => J (run p c b x)) ≠ p3psWord p w := by
    intro ht
    apply corrected_not_finite p c b J hj e he (p3dkPrimitiveWordExpr (p3dnReverseWord w))
    exact ht.trans (funext (p3ps_word_existing p w))

def power (t : TreeN → R) : TreeN → TreeN → R
    | [] => fun _ => .unit
    | _ :: m => fun n => .product (t n) (power t m n)

theorem power_eval (t : TreeN → R) (m n : TreeN) (x : H p) :
    E p (power t m n) x = cnnaMemory_iter p (E p (t n)) m x := by
    induction m with
    | nil => rfl
    | cons u m ih =>
      cases u
      exact congrArg (E p (t n)) ih

theorem power_stages (t : TreeN → R) (F : H p → H p) (ht : Stages p t F) (m : TreeN) :
    Stages p (power t m) (cnnaMemory_iter p F m) := by
    induction m with
    | nil => exact fixed p id (fun _ _ => rfl) .unit (fun _ => rfl)
    | cons u m ih =>
      cases u
      exact compose p t (power t m) F (cnnaMemory_iter p F m) ht ih

theorem power_converges (t : TreeN → R) (F : H p → H p) (ht : Stages p t F) (m : TreeN) (x : H p) :
    C p (fun n => cnnaMemory_iter p (E p (t n)) m x) (cnnaMemory_iter p F m x) := by
    have hh := (power_stages p t F ht m).2 x
    simp only [power_eval] at hh
    exact hh

end CNNA.StrongProduct
