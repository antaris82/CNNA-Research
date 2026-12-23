import Phase3_0250.CL160ReturnBoundary
import Phase3_0172.GenesisLateralWindow

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.ClosedReturn

namespace CNNA.FullReturn

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "ep" => (fun k : TreeN => ofQ (eps (K := QStar) k))

variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.second
local notation "W" => ffLateralIn p g
local notation "T" => round p c b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c
local notation "I" => slot p c
local notation "H" => bank p c
local notation "Y" => record p c

set_option maxHeartbeats 200000
set_option maxRecDepth 4096

theorem active_bound (z : V p) : X z ≤ E p z := by
    let x := prep p c (H z) (Y z)
    have h : B p x z = X z := by
        unfold x prep activeEnergy bank record
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left]
    have hh : B p x x = X z := prep_energy p c _ _
    have hd := omegaHaarCompletion_energy_nonneg p (D p z x)
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p z x,h,hh,add_neg_cancel,neg_zero,add_zero,
        omegaHaarCompletion_pair_self] at hd
    exact (TreeR.nonneg_iff _).1 hd

private theorem sum_bound (u v : F) :
    (u+v)*(u+v) ≤ (u*u+u*u)+(v*v+v*v) := by
    let i := PE.var o
    let j := PE.var (s o)
    have h : (u+v)*(u+v)+(u+ -v)*(u+ -v) = (u*u+u*u)+(v*v+v*v) :=
        polyCheck_sound (lookup [u,v]) (show polyCheck
            ((i+j)*(i+j)+(i+ -j)*(i+ -j)) ((i*i+i*i)+(j*j+j*j)) = true from by decide +kernel)
    have he := TreeR.add_le_add_left ((u+v)*(u+v)) (c109_mul_self_nonneg (u+ -v))
    rwa [add_zero,h] at he

theorem active_sum (x y : V p) :
    X (A p x y) ≤ (X x+X x)+(X y+X y) := by
    have hh := TreeR.add_le_add (sum_bound (H x) (H y)) (sum_bound (Y x) (Y y))
    rw [add_add_add_comm,add_add_add_comm (H x * H x),add_add_add_comm (H y * H y)] at hh
    unfold activeEnergy bank record
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
    exact hh

theorem orbit_add (x y : V p) (n : TreeN) :
    U n (A p x y) = A p (U n x) (U n y) := by
    induction n with
    | nil => rfl
    | cons i n ih =>
        change T (U n (A p x y)) = A p (T (U n x)) (T (U n y))
        rw [ih,round_add]

theorem orbit_time (x : V p) (m n : TreeN) :
    U (m+n) x = U n (U m x) := by
    induction n with
    | nil =>
        change U (m+o) x = U m x
        rw [TreeN.add_zero]
    | cons i n ih =>
        cases i
        change U (m+s n) x = T (U n (U m x))
        rw [TreeN.add_succ]
        exact congrArg T ih

theorem inlet (x : V p) (n j : TreeN) :
    B p (W j) (U n x) = B p (W (j+n)) x := by
    induction n generalizing j with
    | nil =>
        change B p (W j) x = B p (W (j+o)) x
        rw [TreeN.add_zero]
    | cons i n ih =>
        cases i
        change B p (W j) (T (U n x)) = B p (W (j+s n)) x
        rw [right_inlet,ih,TreeN.succ_add,TreeN.add_succ]

def inletCut (c : Ports) (l : TreeN) :=
    ffTailArm c.g.second.node c.g.second.arity c.g.second.inlet l

theorem small_cut (x : V p) (k : TreeN) :
    ∃ l, E p (P p (inletCut c l) x) ≤ ep k := by
    obtain ⟨l,hl⟩ := ff_tail_uniform_sector p x k
    refine ⟨l,hl _ ?_⟩
    unfold inletCut FFLateralSite.node
    rw [ff_tail_arm_depth]
    exact TreeN.lt_of_lt_of_le (TreeN.lt_succ_self l) (TreeN.le_add _ _)

theorem remote_zero (x : V p) (l j : TreeN) (hj : TreeN.PathLE l j) :
    B p (W j) (Q p (inletCut c l) x) = 𝟘 := by
    have hf : P p (inletCut c l) (W j) = W j :=
        ff_window_front_contains p c.g.second.node c.g.second.arity c.g.second.inlet l j hj
    have h := omegaHaarCompletion_reminimize_residual_pair_zero p (inletCut c l) x (W j)
    rwa [hf] at h

theorem eventually_clean (x : V p) (l : TreeN) :
    clean p c (U (s l) (Q p (inletCut c l) x)) := by
    constructor
    · change I (T (U l (Q p (inletCut c l) x))) = 𝟘
      rw [right_slot,inlet,TreeN.zero_add]
      exact remote_zero p c x l l (TreeN.le_refl l)
    · intro j
      rw [inlet,TreeN.add_comm j]
      exact remote_zero p c x l _ (TreeN.le_trans (TreeN.le_succ l) (TreeN.le_add _ _))

theorem uniform_tail (x : V p) (k : TreeN) :
    ∃ l, clean p c (U (s l) (Q p (inletCut c l) x)) ∧
        ∀ n : TreeN, X (U n (P p (inletCut c l) x)) ≤ ep k := by
    obtain ⟨l,hl⟩ := small_cut p c x k
    refine ⟨l,eventually_clean p c b x l,fun n => TreeR.le_trans (active_bound p c _) ?_⟩
    rw [← omegaHaarCompletion_pair_self,cl104_iterate_pair p T (round_pair p c b),
        omegaHaarCompletion_pair_self]
    exact hl

theorem full_decay (x : V p) : ConvergesTo (fun n => X (U n x)) 𝟘 := by
    intro k
    obtain ⟨l,hc,hu⟩ := uniform_tail p c b x (s (s k))
    obtain ⟨m,hm⟩ := drains p c b _ hc (s (s k))
    refine ⟨s l+m,fun n hn => ?_⟩
    obtain ⟨i,hi⟩ := TreeN.exists_of_le hn
    rw [TreeN.add_assoc] at hi
    have hr := (hm (m+i) (TreeN.le_add _ _)).1
    dsimp only at hr
    rw [← orbit_time,← hi,zero_add] at hr
    have he := TreeR.add_le_add (TreeR.add_le_add (hu n) (hu n)) (TreeR.add_le_add hr hr)
    have ht := TreeR.le_trans (active_sum p c _ _) he
    dsimp only at ht
    rw [← orbit_add,omegaHaarCompletion_residual_decompose,← ofQ_add,eps_succ_add,
        ← ofQ_add,eps_succ_add] at ht
    have hq := ofQ_le_ofQ (eps_nonneg (K := QStar) k)
    rw [ofQ_zero] at hq
    rw [zero_add]
    exact ⟨ht,c109_add_nonneg (active_nonnegative p c _) hq⟩

end CNNA.FullReturn
