import NeighborBalance
import SameTime

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.ReferenceAudit

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => omegaHaarCompletion_energy
local notation "Δ" => omegaHaarCompletion_difference
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "R" => nativeOutletSurvival
local notation "H" => c109Half
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
open CNNA.BornLimit CNNA.BornAction CNNA.BornEffect CNNA.JointReduction
open CNNA.BornEscape CNNA.EarlyInlet CNNA.ReducedDecision
open CNNA.BornReadout CNNA.BornTerminal
local notation "Q" => r73HaarSqDist
open CNNA.BornApprox
local notation "J" => restrictInput
open CNNA.BornWindow
open CNNA.BornDistance CNNA.BornConclusion CNNA.NativeEuler
open CNNA.BornThreshold CNNA.BornClock

local notation "U" => r173RotationOne
local notation "r" => (Prod.snd limitMoment)
local notation "u" => AdjacentBeat.comparison
open CNNA.NeighborPrice CNNA.NeighborWitness

open CNNA.NeighborBalance

def protectedMinus (p : N) (c : SixArm.Site) (b : TreeN) (x : V p) (n : TreeN) : Prop :=
    ∃ t : F, ∃ ht : ∀ j, inputPrefix (SixArm.inlet p c x) j ≤ t,
        ConvergesTo (inputPrefix (SixArm.inlet p c x)) t ∧
        let z := omegaLedger p c b (rotor b) (rotor_unit b) x t ht
        ∀ m, n ≤ₚ m → RealProtectedDecision.LeftLock (z.right m) (z.left m) (z.rest m)

theorem lock_minus (p : N) (c : SixArm.Site) (b : TreeN) (x : V p) (n : TreeN)
        (h : let v := SixArm.score p c b (rotor b) minus x n
             W p x < v+v) : protectedMinus p c b x n := by
    obtain ⟨t,ht,ht'⟩ := inlet_total_exists p c x
    refine ⟨t,ht',ht,?_⟩
    intro z m hm
    have hc : z.right m + z.left m + z.rest m = D (SixArm.bank p c x)+t := by
        rw [add_comm (z.right m)]
        exact z.balance m
    apply (RealProtectedDecision.left_lock_iff_majority hc).mpr
    have hr := (omega_ledger_reads p c b (rotor b) (rotor_unit b) x t ht' n).2.1
    have hg := (z.accounts_monotone hm).2
    have he : z.right n = _ := hr
    rw [he] at hg
    exact TreeR.lt_of_lt_of_le (TreeR.lt_of_le_of_lt (account_bound p c x t ht) h)
        (TreeR.add_le_add hg hg)

theorem minus_limit (p : N) (c : SixArm.Site) (t : F) (ht : 𝟘 ≤ t)
        (n : TreeN → TreeN) (hn : LongWindow n) :
        ConvergesTo (fun i => SixArm.score p c i (rotor i) minus (state p c t) (i+n i)) (t+H) := by
    have h := scalar_limit p (state p c t) (fun _ => c) (fun i => i+n i) true _ _ _
        (later _ n diagonal_deep) (omegaRealConverges_constant _)
        (long_gain _ (enlarge (fun i => i) n hn)) (omegaRealConverges_constant _)
    rw [state_bank,unit_energy,state_minus p c t ht,one_mul,one_mul] at h
    exact h

theorem minus_eventually (p : N) (c : SixArm.Site) (t : F) (ht : 𝟘 < t)
        (n : TreeN → TreeN) (hn : LongWindow n)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (l : TreeN → TreeN) (hl : Deep l) :
        ∃ j, ∀ i, j ≤ₚ i → protectedMinus p c i (cut p c (state p c t) (e i) (l i)) (i+n i) := by
    let x := state p c t
    have h := (joint_limits p x e he l hl (fun _ => c) (fun i => i) rotor rotor_unit
        (fun i => i+n i) true (t+H)).mp (minus_limit p c t (TreeR.le_of_lt ht) n hn)
    have h1 : W p x < (t+H)+(t+H) := by
        unfold x
        rw [state_energy _ _ _ (TreeR.le_of_lt ht),add_add_add_comm,c109_half_double,add_comm 𝟙]
        have hr := TreeR.add_lt_add_right t ht
        rw [zero_add] at hr
        exact TreeR.add_lt_add_right _ hr
    have hh := TreeR.converges_add (TreeR.converges_add h h) (omegaRealConverges_constant (-W p x))
    obtain ⟨j,hj⟩ := OmegaTerminalDecision.eventual_positive ((TreeR.pos_iff _).2 h1) hh
    refine ⟨j,fun i hi => lock_minus _ _ _ _ _ ?_⟩
    exact TreeR.lt_of_le_of_lt (contract p c x (e i) (l i)) ((TreeR.pos_iff _).1 (hj i hi))

theorem plus_eventually (p : N) (c : SixArm.Site) (t : F) (ht : 𝟘 ≤ t) (htr : t < r)
        (n : TreeN → TreeN) (hn : LongWindow n)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (l : TreeN → TreeN) (hl : Deep l) :
        ∃ j, ∀ i, j ≤ₚ i → Protected p c i (u i) (SixArm.beat_unit i (s i))
            (cut p c (state p c t) (e i) (l i)) (i+n i) := by
    have h := (channels p (state p c t) (fun _ => c) n hn (fun _ => state_bank p c t)
        _ _ (omegaRealConverges_constant _) (omegaRealConverges_constant _)).1
    rw [state_plus,zero_add] at h
    apply joint_majority p (state p c t) e he l hl (fun _ => c) (fun i => i) u
        (fun i => SixArm.beat_unit i (s i)) (fun i => i+n i) _ h
    rw [state_energy _ _ _ ht,← left_distrib,c109_half_double,mul_one,add_comm 𝟙,add_comm 𝟙]
    exact TreeR.add_lt_add_right _ htr

def nativeGap (p : N) (c : SixArm.Site) (x : V p) (e : TreeN → OmegaHaarAnchorIndex)
        (l n : TreeN → TreeN) (i : TreeN) : F :=
    let f := fun d => observation p x e l (fun _ => c) d (fun j => j+n j)
    f false i + -f true i

def orientedGap (p : N) (c : SixArm.Site) (x : V p) (e : TreeN → OmegaHaarAnchorIndex)
        (l n : TreeN → TreeN) : TreeN → F :=
    gap p (fun _ => c) (fun i => cut p c x (e i) (l i)) n

theorem limits (p : N) (c : SixArm.Site) (x : V p) (hb : SixArm.bank p c x = U)
        (n : TreeN → TreeN) (hn : LongWindow n)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (l : TreeN → TreeN) (hl : Deep l) :
        let v := mass p c x false + -mass p c x true
        ConvergesTo (nativeGap p c x e l n) v ∧
        ConvergesTo (orientedGap p c x e l n) (v+r) := by
    exact ⟨contrast p x e he l hl c _ (later _ n diagonal_deep) _
        (long_gain _ (enlarge (fun i => i) n hn)),
        reduced_gap p x (fun _ => c) n hn (fun _ => hb) _ _ (omegaRealConverges_constant _)
            (omegaRealConverges_constant _) e he l hl⟩

theorem separation (p : N) (c : SixArm.Site) (x : V p) (hb : SixArm.bank p c x = U)
        (n : TreeN → TreeN) (hn : LongWindow n)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (l : TreeN → TreeN) (hl : Deep l) :
        ConvergesTo (fun i => orientedGap p c x e l n i + -nativeGap p c x e l n i) r := by
    obtain ⟨ha,hb'⟩ := limits p c x hb n hn e he l hl
    have h := TreeR.converges_add hb' (TreeR.converges_neg ha)
    rw [add_comm _ r,add_assoc,add_neg_cancel,add_zero] at h
    exact h

theorem minimax (p : N) (c : SixArm.Site) (x : V p) (hb : SixArm.bank p c x = U)
        (n : TreeN → TreeN) (hn : LongWindow n)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (l : TreeN → TreeN) (hl : Deep l)
        (δ : TreeN → F) (z : F) (hz : ConvergesTo δ z)
        (j : TreeN) (hj : ∀ i, j ≤ₚ i →
            orientedGap p c x e l n i ≤ δ i ∧ -nativeGap p c x e l n i ≤ δ i) :
        r*H ≤ z := by
    have h := SameTime.bound (separation p c x hb n hn e he l hl)
        (TreeR.converges_add hz hz) j (fun i hi => TreeR.add_le_add (hj i hi).1 (hj i hi).2)
    have ht := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h
    rw [mul_comm H r,left_distrib,← right_distrib,c109_half_double,one_mul] at ht
    exact ht

theorem opposite (p : N) (c : SixArm.Site) (t : F) (ht : 𝟘 < t) (htr : t < r)
        (n : TreeN → TreeN) (hn : LongWindow n)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (l : TreeN → TreeN) (hl : Deep l) :
        ∃ j, ∀ i, j ≤ₚ i →
            let y := cut p c (state p c t) (e i) (l i)
            protectedMinus p c i y (i+n i) ∧
            Protected p c i (u i) (SixArm.beat_unit i (s i)) y (i+n i) := by
    obtain ⟨a,ha⟩ := minus_eventually p c t ht n hn e he l hl
    obtain ⟨b,hb⟩ := plus_eventually p c t (TreeR.le_of_lt ht) htr n hn e he l hl
    exact ⟨TreeN.maxN a b,fun i hi =>
        ⟨ha i (TreeN.le_of_maxN_le_left hi),hb i (TreeN.le_of_maxN_le_right hi)⟩⟩

theorem sharp (p : N) (c : SixArm.Site) :
        ∃ x : V p, SixArm.bank p c x = U ∧ W p x = 𝟙+r*H ∧
        ∀ n, LongWindow n → ∀ e, Exhausts e → ∀ l, Deep l →
            ConvergesTo (nativeGap p c x e l n) (-(r*H)) ∧
            ConvergesTo (orientedGap p c x e l n) (r*H) ∧
            ∃ j, ∀ i, j ≤ₚ i →
                let y := cut p c x (e i) (l i)
                protectedMinus p c i y (i+n i) ∧
                Protected p c i (u i) (SixArm.beat_unit i (s i)) y (i+n i) := by
    have hp := TreeR.mul_pos AdjacentOmega.positive_beat c109_half_pos
    have hn' := TreeR.le_of_lt hp
    have ht : r*H+r*H = r := by rw [← left_distrib,c109_half_double,mul_one]
    have hr := TreeR.add_lt_add_right (r*H) hp
    rw [zero_add,ht] at hr
    refine ⟨state p c (r*H),state_bank _ _ _,state_energy _ _ _ hn',?_⟩
    intro n hn e he l hl
    obtain ⟨ha,hb⟩ := limits p c (state p c (r*H)) (state_bank _ _ _) n hn e he l hl
    rw [state_plus,state_minus _ _ _ hn',zero_add] at ha hb
    have h1 : -(r*H)+r = r*H := by
        exact (congrArg (fun v => -(r*H)+v) ht.symm).trans
            (by rw [← add_assoc,neg_add_cancel,zero_add])
    rw [h1] at hb
    exact ⟨ha,hb,opposite p c _ hp hr n hn e he l hl⟩

def eighthQ : QStar := eps (s (s (s o)))
def residueQ : QStar := (fiveQ*twoQ+𝟙)*(fifthQ*eighthQ)

theorem eighth_inverse : eightQ*eighthQ = 𝟙 := by
    have h (k : TreeN) : twoQ*eps (s k) = eps k := by
        rw [twoQ,right_distrib,one_mul,eps_succ_add]
    rw [eightQ,fourQ,eighthQ,mul_assoc,mul_assoc,h,h,h,eps_zero]

theorem eleven : fiveQ*twoQ+𝟙+fiveQ = twoQ*eightQ := by
    simp only [fiveQ,eightQ,fourQ,twoQ,right_distrib,one_mul,add_assoc]

theorem eighth_pos : (𝟘 : F) < ofQ eighthQ := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (eps_pos _)

theorem exact_residue : -ofQ eighthQ + r = ofQ residueQ := by
    have h1 : fiveQ*(fifthQ*eighthQ) = eighthQ := by rw [← mul_assoc,fifth_inverse,one_mul]
    have h2 : (twoQ*eightQ)*(fifthQ*eighthQ) = twoQ*fifthQ := by
        rw [mul_mul_mul_comm,eighth_inverse,mul_one]
    have h3 := congrArg (fun z => z*(fifthQ*eighthQ)) eleven
    rw [right_distrib,h1,h2] at h3
    change -ofQ eighthQ + ofQ (twoQ*fifthQ) = ofQ residueQ
    rw [← h3,ofQ_add,add_comm _ (ofQ eighthQ),← add_assoc,neg_add_cancel,zero_add]
    rfl

theorem eighth_lt : ofQ eighthQ < r := by
    have hp : (𝟘 : QStar) < fiveQ*twoQ+𝟙 := by
        have h := TOField.add_lt_add_of_lt_of_le (TOField.mul_pos five_pos c109_two_pos)
            (TOField.le_of_lt (TOField.zero_lt_one (K := QStar)))
        rw [zero_add] at h
        exact h
    have hs : (𝟘 : F) < ofQ residueQ := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (TOField.mul_pos hp (TOField.mul_pos (TOField.inv_pos five_pos) (eps_pos _)))
    rw [← exact_residue,add_comm] at hs
    exact (TreeR.pos_iff _).1 hs

theorem eighth_test (p : N) (c : SixArm.Site) :
        ∃ x : V p, SixArm.bank p c x = U ∧ W p x = 𝟙+ofQ eighthQ ∧
        ∀ n, LongWindow n → ∀ e, Exhausts e → ∀ l, Deep l →
            ConvergesTo (nativeGap p c x e l n) (-ofQ eighthQ) ∧
            ConvergesTo (orientedGap p c x e l n) (ofQ residueQ) ∧
            ∃ j, ∀ i, j ≤ₚ i →
                let y := cut p c x (e i) (l i)
                protectedMinus p c i y (i+n i) ∧
                Protected p c i (u i) (SixArm.beat_unit i (s i)) y (i+n i) := by
    have hp := TreeR.le_of_lt eighth_pos
    refine ⟨state p c (ofQ eighthQ),state_bank _ _ _,state_energy _ _ _ hp,?_⟩
    intro n hn e he l hl
    obtain ⟨ha,hb⟩ := limits p c (state p c (ofQ eighthQ)) (state_bank _ _ _) n hn e he l hl
    rw [state_plus,state_minus _ _ _ hp,zero_add] at ha hb
    rw [exact_residue] at hb
    exact ⟨ha,hb,opposite p c _ eighth_pos eighth_lt n hn e he l hl⟩

end CNNA.ReferenceAudit
