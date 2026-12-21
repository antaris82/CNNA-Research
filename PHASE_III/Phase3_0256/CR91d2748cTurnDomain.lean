import Phase3_0256.CR91d2748cOutsideBank
import Phase3_0256.CR91d2748cResponseTurns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PortHolonomy CNNA.MovingSupport CNNA.OrbitShift CNNA.FiniteTurns

namespace CNNA.TurnDomain

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Q" => r73HaarSqDist
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "bar" => r173RotationInv
local notation "I" => r173RotationOne
local notation "L" => OmegaHaarCompletionConverges
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "J" => Joint p c b t weak
local notation "R" => turn p c b t weak
local notation "T" => translate p c b t weak
local notation "H" => MemoryGeometry.ray p c b t

def Graph (q : C) (x y : V p) : Prop := L p (fun n => R q n x) y
local notation "Y" => Graph p c b t weak

def Domain (x : V p) : Prop := J x ∧ ∀ q : C, r173RotationUnit q → ∃ y, Y q x y
local notation "D" => Domain p c b t weak

theorem unique {q : C} {x y z : V p} (h : Y q x y) (g : Y q x z) : y = z :=
    omegaHaarCompletion_limit_unique p _ _ _ h g

theorem eventual {q : C} {x y : V p} (h : ∃ k, ∀ n, TreeN.PathLE k n → R q n x = y) :
    Y q x y := by
    obtain ⟨j,hj⟩ := h
    apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro k
    refine ⟨j,fun n hn => ?_⟩
    rw [hj n hn,MarkGap.sq,add_neg_cancel]
    exact MarkCoupling.tol_nonneg _

theorem pulses (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : Span p c b t weak x) : D x := by
    refine ⟨(SingleOrbit.joint_iff p c b t weak _).mpr (finite_inside p c b t weak ht hx),
        fun q hq => ?_⟩
    obtain ⟨y,h⟩ := PortHolonomy.total p c b t weak q hx
    exact ⟨y,eventual p c b t weak (FiniteTurns.eventual p c b t weak ht q hq h)⟩

theorem dense (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : J x) (k : TreeN) :
    ∃ y, D y ∧ Q p x y ≤ ofQ (eps k) := by
    obtain ⟨y,hy,h⟩ := StrongTurns.approximate p c b t weak ht hx k
    exact ⟨y,pulses p c b t weak ht hy,h⟩

theorem starts (ht : (𝟙+r)*t=𝟙) (d : Bool) : D (H d) := by
    refine ⟨fun _ _ h => h d,fun q hq => ?_⟩
    obtain ⟨f,_,_,_,_,h,_⟩ := OutsideBank.complete p c b t weak ht q hq
    exact ⟨f d,h d⟩

theorem joint_turn (ht : (𝟙+r)*t=𝟙) (q : C) (n : TreeN) {x : V p} (hx : J x) :
    J (R q n x) := by
    intro U hU h
    have hu (i j : TreeN) (v : C) : U (T i j v) := by
        have hm : Acts p c b t weak I (T i j v) (T i j (P I v)) := .mode _ _ _
        exact (pulses p c b t weak ht (endpoints p c b t weak I hm).1).1 U hU h
    have hd {y z : V p} (hy : U y) (hz : U z) : U (omegaHaarCompletion_difference p y z) := by
        have e : omegaHaarCompletion_difference p y z = A p y (S p (-𝟙) z) := by
            apply omegaHaarCompletion_pair_ext p
            intro w
            rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
                omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
        rw [e]
        exact hU.add _ _ hy (hU.scale _ _ hz)
    have hs (m : TreeN) : U (sweep p c b t weak q n m x) := by
        induction m with
        | nil => exact hx U hU h
        | cons e m ih =>
          rw [sweep,spin,r174AmbientRotation,r174PlaneComplement,r174PlaneProjection,
              r173RotationAction,r169Frame,r169Frame]
          exact hU.add _ _ (hd ih (hU.add _ _ (hU.scale _ _ (hu _ _ _)) (hU.scale _ _ (hu _ _ _))))
              (hU.add _ _ (hU.scale _ _ (hu _ _ _)) (hU.scale _ _ (hu _ _ _)))
    exact hs _

theorem compose_iff (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u)
    {q : C} {x y : V p} (h : Y q x y) (z : V p) :
    Y (P u q) x z ↔ Y u y z := by
    apply RayConvergence.limit_equiv
    intro k
    obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist p _ _).mp h k
    refine ⟨j,fun n hn => ?_⟩
    rw [← FiniteTurns.product p c b t weak ht u hu,
        MarkDynamics.distance p _ (FiniteTurns.pair p c b t weak ht u hu n)]
    rw [p3g_sqdist_symm]
    exact hj n hn

theorem invariant (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    {x y : V p} (hx : D x) (h : Y q x y) : D y := by
    refine ⟨fun U hU hM => hU.limit _ _ (fun n => joint_turn p c b t weak ht q n hx.1 U hU hM) h,
        fun u hu => ?_⟩
    obtain ⟨z,hz⟩ := hx.2 _ (r173Rotation_mul_unit u q hu hq)
    exact ⟨z,(compose_iff p c b t weak ht u hu h z).mp hz⟩

theorem undo (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    {x y : V p} (h : Y q x y) : Y (bar q) y x := by
    apply (compose_iff p c b t weak ht _ (r173Rotation_inv_unit q hq) h x).mp
    rw [r173Rotation_mul_comm,r173Rotation_mul_inv q hq]
    exact eventual p c b t weak ⟨o,fun n _ => FiniteTurns.identity p c b t weak n x⟩

theorem time (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    {x y : V p} (hx : J x) (h : Y q x y) : Y q (F x) (F y) ∧ Y q (G x) (G y) := by
    constructor
    · apply (RayConvergence.limit_equiv p _ (fun n => F (R q n x)) (F y) ?_).mpr
      · exact MarkDynamics.continuous p F (MemoryLaw.pair p c b t ht weak) _ _ h
      · intro k
        obtain ⟨j,hj⟩ := StrongTurns.uniform_both p c b t weak ht hx k
        exact ⟨j,fun n hn => (hj q hq n n hn hn).1⟩
    · apply (RayConvergence.limit_equiv p _ (fun n => G (R q n x)) (G y) ?_).mpr
      · exact MarkDynamics.continuous p G (backward_pair p c b t weak ht) _ _ h
      · intro k
        obtain ⟨j,hj⟩ := StrongTurns.uniform_both p c b t weak ht hx k
        exact ⟨j,fun n hn => (hj q hq n n hn hn).2⟩

theorem motion (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : D x) : D (F x) ∧ D (G x) := by
    constructor
    · refine ⟨fun U hU hM => hU.forward x (hx.1 U hU hM),fun q hq => ?_⟩
      obtain ⟨y,h⟩ := hx.2 q hq
      exact ⟨F y,(time p c b t weak ht q hq hx.1 h).1⟩
    · refine ⟨fun U hU hM => hU.backward x (hx.1 U hU hM),fun q hq => ?_⟩
      obtain ⟨y,h⟩ := hx.2 q hq
      exact ⟨G y,(time p c b t weak ht q hq hx.1 h).2⟩

theorem linear (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    {x y u v : V p} (hx : Y q x y) (hu : Y q u v) (a : K) :
    Y q (A p x u) (A p y v) ∧ Y q (S p a x) (S p a y) ∧ B p y v = B p x u := by
    refine ⟨?_,?_,OutsideBank.limit_pair p c b t weak ht q hq _ _ _ _ hx hu⟩
    · simp only [Graph,FiniteTurns.add p c b t weak ht q hq]
      exact OutsideBank.sum_limit p _ _ _ _ hx hu
    · simp only [Graph,FiniteTurns.scale p c b t weak ht q hq]
      exact MarkSpan.scaled_limit p _ _ hx a

theorem subspace (ht : (𝟙+r)*t=𝟙) {x u : V p} (hx : D x) (hu : D u) (a : K) :
    D (A p x u) ∧ D (S p a x) := by
    constructor
    · refine ⟨fun U hU hM => hU.add _ _ (hx.1 U hU hM) (hu.1 U hU hM),fun q hq => ?_⟩
      obtain ⟨y,hy⟩ := hx.2 q hq
      obtain ⟨v,hv⟩ := hu.2 q hq
      exact ⟨_,(linear p c b t weak ht q hq hy hv a).1⟩
    · refine ⟨fun U hU hM => hU.scale _ _ (hx.1 U hU hM),fun q hq => ?_⟩
      obtain ⟨y,hy⟩ := hx.2 q hq
      exact ⟨_,(linear p c b t weak ht q hq hy hy a).2.1⟩

theorem mirror_limit (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    {x y : V p} (h : Y q x y) (k : TreeN) :
    ∃ j, ∀ n, TreeN.PathLE j n → ∃ f g, MirrorWord.Word p f ∧ MirrorWord.Word p g ∧
        (∀ z, g (f z) = z) ∧ (∀ z, f (g z) = z) ∧
        Q p y (f x) ≤ MarkCoupling.tol k ∧ Q p x (g y) ≤ MarkCoupling.tol k ∧
        ∀ z, Q p (R q n z) (f z) ≤ MarkCoupling.tol n * omegaHaarCompletion_energy p z := by
    obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist p _ _).mp h (s (s k))
    obtain ⟨a,ha⟩ := CoherentTurns.tail p x (s (s k))
    refine ⟨TreeN.maxN i a,fun n hn => ?_⟩
    obtain ⟨f,g,hf,hg,hgf,hfg,ef,_⟩ := IsometricTurns.both p c b t weak ht q hq n n
    have hh := CoherentTurns.via p y (R q n x) (f x) k
        (hi n (TreeN.le_trans (TreeN.le_maxN_left _ _) hn))
        (TreeR.le_trans (ef x) (ha n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)))
    refine ⟨f,g,hf,hg,hgf,hfg,hh,?_,ef⟩
    rw [← MarkDynamics.distance p f (MirrorWord.pair p hf),hfg,p3g_sqdist_symm]
    exact hh

end CNNA.TurnDomain
