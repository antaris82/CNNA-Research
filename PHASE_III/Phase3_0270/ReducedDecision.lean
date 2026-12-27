import Phase3_0269.ReducedScores
import Phase3_0269.AdjacentOmega
import Phase3_0261.CL288OmegaTerminalDecision

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.RealProtectedDecision
open CNNA.ReducedScores
namespace CNNA.ReducedDecision

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "W" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex
local notation "U" => r173RotationOne
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE

def Exhausts (e : TreeN → A) : Prop :=
    ∀ a : A, ∃ d : TreeN, ∀ b, d ≤ₚ b → OmegaHaarAnchorLE a (e b)

private theorem half (k : TreeN) : E (s k)+E (s k) = E k := by
    change ofQ (eps (s k))+(ofQ (eps (s k)) : F) = ofQ (eps k)
    rw [← ofQ_add,eps_succ_add]

private theorem join {x y z : F} {k : TreeN} (h : x ≤ y+E (s k)) (g : y ≤ z+E (s k)) :
        x ≤ z+E k := by
    have hh := TreeR.le_trans h (TreeR.add_le_add_right (E (s k)) g)
    rw [add_assoc,half] at hh
    exact hh

theorem limit_equivalence (p : N) (x : V p) (e : TreeN → A) (he : Exhausts e)
        (c : TreeN → SixArm.Site) (b : TreeN → TreeN) (u : TreeN → C)
        (hu : ∀ i, r173RotationUnit (u i)) (n : TreeN → TreeN) (d : Bool) (v : F) :
        ConvergesTo (fun i => SixArm.score p (c i) (b i) (u i) (weight d) x (n i)) v ↔
        ConvergesTo (fun i => SixArm.score p (c i) (b i) (u i) (weight d) (P p (e i) x) (n i)) v := by
    constructor
    · intro h k
      obtain ⟨a,ha⟩ := all_scores p x (s k)
      obtain ⟨j,hj⟩ := he a
      obtain ⟨l,hl⟩ := h (s k)
      refine ⟨TreeN.maxN j l,?_⟩
      intro i hi
      have h1 := ha (e i) (hj i (TreeN.le_trans (TreeN.le_maxN_left _ _) hi))
          (c i) (b i) (u i) (hu i) (n i) d
      have h2 := hl i (TreeN.le_trans (TreeN.le_maxN_right _ _) hi)
      exact ⟨join h1.1 h2.1,join h2.2 h1.2⟩
    · intro h k
      obtain ⟨a,ha⟩ := all_scores p x (s k)
      obtain ⟨j,hj⟩ := he a
      obtain ⟨l,hl⟩ := h (s k)
      refine ⟨TreeN.maxN j l,?_⟩
      intro i hi
      have h1 := ha (e i) (hj i (TreeN.le_trans (TreeN.le_maxN_left _ _) hi))
          (c i) (b i) (u i) (hu i) (n i) d
      have h2 := hl i (TreeN.le_trans (TreeN.le_maxN_right _ _) hi)
      exact ⟨join h1.2 h2.1,join h2.2 h1.1⟩

theorem account_bound (p : N) (c : SixArm.Site) (x : V p) (t : F)
        (ht : ConvergesTo (inputPrefix (SixArm.inlet p c x)) t) :
        r173RotationNorm (SixArm.bank p c x)+t ≤ W p x := by
    let a := r173RotationNorm (SixArm.bank p c x)
    have h := TreeR.converges_add (omegaRealConverges_constant a) ht
    have h1 := TreeR.lub_of_monotone_converges
        (f:=fun i => a+inputPrefix (SixArm.inlet p c x) i)
        (fun _ _ h => TreeR.add_le_add_left _ (prefix_mono _ h)) h
    apply h1.2
    rintro y ⟨n,rfl⟩
    rw [← omegaHaarCompletion_pair_self]
    exact ReadBudget.joint_budget p c x n

def Protected (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (n : TreeN) : Prop :=
    ∃ t : F, ∃ ht : ∀ j, inputPrefix (SixArm.inlet p c x) j ≤ t,
        ConvergesTo (inputPrefix (SixArm.inlet p c x)) t ∧
        (omegaLedger p c b u hu x t ht).StableL n

theorem stable_reduced_majority (p : N) (x : V p) (e : TreeN → A) (he : Exhausts e)
        (c : TreeN → SixArm.Site) (b : TreeN → TreeN) (u : TreeN → C)
        (hu : ∀ i, r173RotationUnit (u i)) (n : TreeN → TreeN) (v : F)
        (hv : ConvergesTo (fun i => SixArm.score p (c i) (b i) (u i) plus x (n i)) v)
        (hgap : W p x < v+v) :
        ∃ j, ∀ i, j ≤ₚ i → Protected p (c i) (b i) (u i) (hu i) (P p (e i) x) (n i) := by
    have hl := (limit_equivalence p x e he c b u hu n false v).mp hv
    have h := TreeR.converges_add (TreeR.converges_add hl hl)
        (omegaRealConverges_constant (-(W p x)))
    have hp : 𝟘 < (v+v)+ -W p x := (TreeR.pos_iff _).2 hgap
    obtain ⟨j,hj⟩ := OmegaTerminalDecision.eventual_positive hp h
    refine ⟨j,?_⟩
    intro i hi
    let y := P p (e i) x
    obtain ⟨t,ht,ht'⟩ := inlet_total_exists p (c i) y
    refine ⟨t,ht',ht,?_⟩
    let l := omegaLedger p (c i) (b i) (u i) (hu i) y t ht'
    apply l.stable_left
    apply (left_lock_iff_majority (l.balance (n i))).mpr
    have hs := (omega_ledger_reads p (c i) (b i) (u i) (hu i) y t ht' (n i)).1
    have hh := TreeR.add_lt_add_right (W p x) (hj i hi)
    let a := SixArm.score p (c i) (b i) (u i) plus y (n i)
    change 𝟘 + W p x < (a+a + -W p x) + W p x at hh
    rw [zero_add,add_assoc (a+a),neg_add_cancel,add_zero] at hh
    rw [hs]
    exact TreeR.lt_of_le_of_lt (TreeR.le_trans (account_bound p (c i) y t ht)
        (omegaHaarCompletion_reminimize_energy_le p (e i) x)) hh

theorem adjacent_protected (p : N) (c : SixArm.Site) (e : TreeN → A) (he : Exhausts e)
        (n : TreeN → TreeN) (hn : LongWindow n) :
        ∃ j, ∀ b, j ≤ₚ b → Protected p c b (AdjacentBeat.comparison b)
          (SixArm.beat_unit b (s b)) (P p (e b) (SixArm.prepare p c U)) (n b) := by
    apply stable_reduced_majority p (SixArm.prepare p c U) e he (fun _ => c) (fun b => b)
        AdjacentBeat.comparison (fun b => SixArm.beat_unit b (s b)) n
        ((𝟙+limitMoment.2)*c109Half) (AdjacentOmega.beat_scores p c n hn).1
    rw [← omegaHaarCompletion_pair_self,prepare_energy,← left_distrib,c109_half_double,mul_one]
    have h := TreeR.add_lt_add_right 𝟙 AdjacentOmega.positive_beat
    rw [zero_add,add_comm limitMoment.2] at h
    exact h

end CNNA.ReducedDecision
