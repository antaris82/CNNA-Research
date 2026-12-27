import Phase3_0270.BornStrong
import Phase3_0269.TruncatedScores

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling
open CNNA.JointStep CNNA.SixArmBudget CNNA.ReducedScores
open CNNA.BornEffect CNNA.BornTail CNNA.SixArmDecision
open CNNA.BornNest CNNA.TruncatedScores
namespace CNNA.BornTerminal

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "D" => r173RotationNorm
local notation "R" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

section Word
variable (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
local notation "T" => SixArm.path p c b u
local notation "P" => effect p c b u
local notation "O" => slots p c
local notation "K" => SixArm.packet p c
local notation "E" => (fun k => (ofQ (eps k) : F))
local notation "Q" => r73HaarSqDist
local notation "score" => SixArm.score p c b u

def Graph (d : Bool) (x y : V p) : Prop :=
    OmegaHaarCompletionConverges p (fun n => P d n x) y

local notation "G" => Graph p c b u

theorem exists_unique (hu : r173RotationUnit u) (d : Bool) (x : V p) :
        ∃ y, G d x y ∧ ∀ z, G d x z → z = y := by
    obtain ⟨y,hy⟩ := BornStrong.terminal p c b u hu d x
    exact ⟨y,hy,fun z hz => omegaHaarCompletion_limit_unique p _ z y hz hy⟩

theorem stage (hu : r173RotationUnit u) (d : Bool) (x y : V p) (h : G d x y) (m : TreeN) :
        P d m y = P d m x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [← self p c b u hu]
    apply p3g_pair_eventually_constant p _ y (P d m w) h _ m
    intro n hn
    rw [self p c b u hu,nested p c b u hu d m n x hn]

theorem same (d : Bool) (x y z : V p) (h : G d x y)
        (hz : ∀ n, P d n x = P d n z) : G d z y := by
    unfold Graph
    rw [← funext hz]
    exact h

theorem fixed (hu : r173RotationUnit u) (d : Bool) (x y : V p) (h : G d x y) : G d y y :=
    same p c b u d x y y h (fun n => (stage p c b u hu d x y h n).symm)

theorem disjoint (hu : r173RotationUnit u) (d : Bool) (x y : V p) (h : G (!d) x y)
        (m : TreeN) : P d m y = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [← self p c b u hu,omegaHaarCompletion_pair_zero_right]
    apply p3g_pair_eventually_constant p _ y (P d m w) h _ m
    intro n hn
    rw [self p c b u hu]
    have hc : P d m (P (!d) n x) = Z p := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [← self p c b u hu,omegaHaarCompletion_pair_zero_right]
        have hj : P d n (P d m z) = P d m z := by
            apply omegaHaarCompletion_pair_ext p
            intro v
            rw [← self p c b u hu,← self p c b u hu,nested p c b u hu d m n v hn,
                self p c b u hu]
        rw [← hj,orthogonal p c b u hu]
    rw [hc,omegaHaarCompletion_pair_zero_right]

theorem annihilate (hu : r173RotationUnit u) (d : Bool) (x y : V p) (h : G (!d) x y) :
        G d y (Z p) :=
    p3c_eventual_constant_converges p _ _ o (fun n _ => disjoint p c b u hu d x y h n)

theorem null_pair (hu : r173RotationUnit u) (d : Bool) (x y z : V p) (h : G d x y)
        (hz : ∀ n, P d n z = Z p) : B p z y = 𝟘 := by
    apply p3g_pair_eventually_constant p _ y z h _ o
    intro n _
    rw [← self p c b u hu,hz,omegaHaarCompletion_pair_zero_left]

theorem opposite (hu : r173RotationUnit u) (d : Bool) (x y z w : V p)
        (h : G d x y) (h' : G (!d) z w) : B p y w = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm]
    exact null_pair p c b u hu d x y w h (disjoint p c b u hu d z w h')

theorem pair_equal (hu : r173RotationUnit u) (d : Bool) (x y z w : V p)
        (h : G d x y) (ha : ∀ n, P d n z = P d n w) : B p z y = B p w y := by
    apply CRing.eq_of_add_neg_eq_zero
    rw [← omegaHaarCompletion_pair_difference_left]
    apply null_pair p c b u hu d x y _ h
    intro n
    rw [diff p c b u hu,ha]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).2 rfl

theorem symmetric (hu : r173RotationUnit u) (d : Bool) (x y z w : V p)
        (h : G d x y) (h' : G d z w) : B p y z = B p x w := by
    rw [omegaHaarCompletion_pair_comm,
        ← pair_equal p c b u hu d x y w z h (stage p c b u hu d z w h'),
        omegaHaarCompletion_pair_comm,
        pair_equal p c b u hu d z w y x h' (stage p c b u hu d x y h)]

theorem scores (d : Bool) (x y : V p) (h : G d x y) (hu : r173RotationUnit u) :
        ConvergesTo (score (weight d) x) (W p y) := by
    have h1 : score (weight d) x = (fun n => W p (P d n x)) :=
        funext (fun n => (energy p c b u hu d n x).symm)
    rw [h1]
    exact p3g_strong_energy_converges p _ y h


theorem linear (hu : r173RotationUnit u) (d : Bool) (x y z w : V p)
        (h : G d x y) (h' : G d z w) (a : F) :
        G d (A p (S p a x) z) (A p (S p a y) w) := by
    obtain ⟨v,hv,_⟩ := exists_unique p c b u hu d (A p (S p a x) z)
    have he : v = A p (S p a y) w := by
        apply omegaHaarCompletion_pair_ext p
        intro q
        obtain ⟨r,hr,_⟩ := exists_unique p c b u hu d q
        rw [← symmetric p c b u hu d q r _ _ hr hv,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,symmetric p c b u hu d q r x y hr h,
            symmetric p c b u hu d q r z w hr h']
    exact he ▸ hv

theorem ignore (hu : r173RotationUnit u) (d : Bool) (x z : V p)
        (hb : SixArm.bank p c z = SixArm.bank p c x)
        (hi : SixArm.inlet p c z = SixArm.inlet p c x) (n : TreeN) :
        P d n z = P d n x := by
    let r := R p z x
    have hz (v : C) : c106Diff v v = czero := Prod.ext (add_neg_cancel _) (add_neg_cancel _)
    have hb' : SixArm.bank p c r = czero := by rw [bank_difference,hb,hz]
    have hi' : inputPrefix (SixArm.inlet p c r) n = 𝟘 := by
        apply front_zero
        intro j _
        rw [inlet_difference,hi,hz]
    have h : W p (P d n r) ≤ D (SixArm.bank p c r) + inputPrefix (SixArm.inlet p c r) n := by
        rw [energy p c b u hu,SixArm.score_eq p c b u hu]
        cases d
        · exact prefix_plus_bound b u hu (SixArm.read p c r) n
        · exact prefix_minus_bound b u hu (SixArm.read p c r) n
    have hc : D czero = 𝟘 := by unfold r173RotationNorm czero; rw [zero_mul,zero_add]
    rw [hb',hc,hi',zero_add,← omegaHaarCompletion_pair_self] at h
    have he := (omegaHaarCompletion_pair_definite p _).1
        (TreeR.le_antisymm h (omegaHaarCompletion_pair_nonneg p _))
    apply (omegaHaarCompletion_difference_zero_iff p _ _).1
    rw [← diff p c b u hu]
    exact he

theorem refer (hu : r173RotationUnit u) (d : Bool) (x y z : V p)
        (h : G d x y) (hb : SixArm.bank p c z = SixArm.bank p c x)
        (hi : SixArm.inlet p c z = SixArm.inlet p c x) : B p z y = W p y := by
    rw [← omegaHaarCompletion_pair_self]
    apply pair_equal p c b u hu d x y _ _ h
    intro n
    rw [stage p c b u hu d x y h,ignore p c b u hu d x z hb hi]

theorem budget (hu : r173RotationUnit u) (x y z : V p)
        (h : G false x y) (h' : G true x z) (i : F)
        (hi : ConvergesTo (inputPrefix (SixArm.inlet p c x)) i) :
        W p y + W p z = D (SixArm.bank p c x) + i := by
    obtain ⟨I,_,L,M,hI,hL,hM,_,ht,_⟩ := omega_complete_decision p c b u hu x
    have hl := TreeR.limit_unique (scores p c b u false x y h hu) hL
    have hm := TreeR.limit_unique (scores p c b u true x z h' hu) hM
    rw [hl,hm,← TreeR.limit_unique hI hi]
    exact ht.1

theorem complete (hu : r173RotationUnit u) (x y z : V p)
        (h : G false x y) (h' : G true x z) :
        OmegaHaarCompletionConverges p
            (preparePrefix p c (SixArm.bank p c x) (SixArm.inlet p c x)) (A p y z) := by
    let a := SixArm.inlet p c x
    let q := SixArm.bank p c x
    obtain ⟨v,hv⟩ := StreamSynthesis.synthesis p c q a (StreamSynthesis.admissible_inlet p c x)
    obtain ⟨hb,ha,_⟩ := StreamSynthesis.limit_read p c q a v hv
    obtain ⟨I,hI,_⟩ := inlet_total_exists p c x
    have he : B p v v = W p y + W p z :=
        (StreamSynthesis.limit_energy p c q a v hv I hI).trans (budget p c b u hu x y z h h' I hI).symm
    have hw : B p v (A p y z) = W p y + W p z := by
        rw [omegaHaarCompletion_pair_add_right,refer p c b u hu false x y v h hb ha,
            refer p c b u hu true x z v h' hb ha]
    have hyz : B p y z = 𝟘 := opposite p c b u hu false x y x z h h'
    have hh : B p (A p y z) (A p y z) = W p y + W p z := by
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p z y,
            hyz,add_zero,zero_add,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    have eq : v = A p y z := by
        apply (omegaHaarCompletion_difference_zero_iff p _ _).1
        apply (omegaHaarCompletion_pair_definite p _).1
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm p (A p y z) v,
            he,hw,hh,add_neg_cancel]
    exact eq ▸ hv

end Word
end CNNA.BornTerminal
