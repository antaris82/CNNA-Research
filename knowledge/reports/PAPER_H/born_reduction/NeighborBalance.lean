import NeighborPrice
import NeighborWitness
import NeighborSplit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.NeighborBalance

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

def gap (p : N) (c : TreeN → SixArm.Site) (x : TreeN → V p) (n : TreeN → TreeN) (i : TreeN) : F :=
    SixArm.score p (c i) i (u i) plus (x i) (i+n i) + -SixArm.score p (c i) i (u i) minus (x i) (i+n i)

theorem channels (p : N) (x : V p) (c : TreeN → SixArm.Site) (n : TreeN → TreeN)
        (hn : LongWindow n) (hb : ∀ i, SixArm.bank p (c i) x = U) (a b : F)
        (ha : ConvergesTo (fun i => mass p (c i) x false) a)
        (hh : ConvergesTo (fun i => mass p (c i) x true) b) :
        ConvergesTo (fun i => SixArm.score p (c i) i (u i) plus x (i+n i)) (a+(𝟙+r)*H) ∧
        ConvergesTo (fun i => SixArm.score p (c i) i (u i) minus x (i+n i)) (b+(𝟙+ -r)*H) := by
    obtain ⟨hl,hr⟩ := reference p c n hn
    have hu (i : TreeN) : r173RotationUnit (u i) := SixArm.beat_unit i (s i)
    exact ⟨NeighborSplit.split p x c u hu false n a _ hb ha hl,
        NeighborSplit.split p x c u hu true n b _ hb hh hr⟩

theorem reduced_gap (p : N) (x : V p) (c : TreeN → SixArm.Site) (n : TreeN → TreeN)
        (hn : LongWindow n) (hb : ∀ i, SixArm.bank p (c i) x = U) (a b : F)
        (ha : ConvergesTo (fun i => mass p (c i) x false) a)
        (hh : ConvergesTo (fun i => mass p (c i) x true) b)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e) (l : TreeN → TreeN) (hl : Deep l) :
        ConvergesTo (gap p c (fun i => cut p (c i) x (e i) (l i)) n) (a+ -b+r) := by
    obtain ⟨h1,h2⟩ := channels p x c n hn hb a b ha hh
    have hu (i : TreeN) : r173RotationUnit (u i) := SixArm.beat_unit i (s i)
    have h := TreeR.converges_add
        ((joint_limits p x e he l hl c (fun i => i) u hu (fun i => i+n i) false _).mp h1)
        (TreeR.converges_neg ((joint_limits p x e he l hl c (fun i => i) u hu
            (fun i => i+n i) true _).mp h2))
    rw [contrast_formula] at h
    exact h

theorem fixed_iff (p : N) (x : V p) (c : SixArm.Site) (n : TreeN → TreeN) (hn : LongWindow n)
        (hb : SixArm.bank p c x = U) (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e)
        (l : TreeN → TreeN) (hl : Deep l) :
        ConvergesTo (gap p (fun _ => c) (fun i => cut p c x (e i) (l i)) n) 𝟘 ↔
        mass p c x true = mass p c x false+r := by
    have h := reduced_gap p x (fun _ => c) n hn (fun _ => hb) _ _ (omegaRealConverges_constant _)
        (omegaRealConverges_constant _) e he l hl
    constructor
    · intro hg
      exact (tie_iff _ _).mp (TreeR.limit_unique h hg)
    · intro hg
      rw [(tie_iff _ _).mpr hg] at h
      exact h

theorem price (p : N) (x : V p) (c : SixArm.Site) (hb : SixArm.bank p c x = U)
        (hh : mass p c x true = mass p c x false+r) :
        let v := mass p c x false + mass p c x true
        r ≤ v ∧ (v = r ↔ ∀ j, axis false (SixArm.inlet p c x j) = 𝟘) ∧ 𝟙+r ≤ W p x := by
    intro v
    obtain ⟨hm,he⟩ := minimum _ _ (plus_nonnegative p c x) ((tie_iff _ _).mpr hh)
    exact ⟨hm,he.trans (mass_zero_iff p c x false),
        TreeR.le_trans (TreeR.add_le_add_left _ hm) (total_budget p c x hb)⟩

theorem attained (p : N) (c : SixArm.Site) :
        ∃ x : V p, SixArm.bank p c x = U ∧ W p x = 𝟙+r ∧
        mass p c x false + mass p c x true = r ∧
        ∀ n, LongWindow n → ∀ e, Exhausts e → ∀ l, Deep l →
            ConvergesTo (gap p (fun _ => c) (fun i => cut p c x (e i) (l i)) n) 𝟘 := by
    obtain ⟨x,hb,ha,hh,hw⟩ := realize p c r (TreeR.le_of_lt AdjacentOmega.positive_beat)
    refine ⟨x,hb,hw,?_,?_⟩
    · rw [ha,hh,zero_add]
    · intro n hn e he l hl
      apply (fixed_iff p x c n hn hb e he l hl).mpr
      rw [ha,hh,zero_add]

theorem terminal_gap (p : N) (x : V p) (c : SixArm.Site) (hb : SixArm.bank p c x = U)
        (y : Bool → TreeN → V p) (hy : ∀ d i, Graph p c i (u i) d x (y d i)) :
        ConvergesTo (fun i => W p (y false i) + -W p (y true i))
            (mass p c x false + -mass p c x true + r) := by
    obtain ⟨n,hn⟩ := BornStrong.diagonal p x cubicWindow
    have hl : LongWindow n := by
        intro k
        obtain ⟨b,hb'⟩ := cubic_long_window k
        exact ⟨b,fun i hi => TOField.le_trans (hb' i hi) (TOField.natCast_le (hn i).1)⟩
    obtain ⟨ha,hb'⟩ := channels p x (fun _ => c) n hl (fun _ => hb) _ _
        (omegaRealConverges_constant _) (omegaRealConverges_constant _)
    have h (d : Bool) (a : F)
            (hs : ConvergesTo (fun i => SixArm.score p c i (u i) (weight d) x (i+n i)) a) :
            ConvergesTo (fun i => W p (y d i)) a := by
        apply energy_move p _ (fun i => effect p c i (u i) d (i+n i) x)
        · exact change_limit hs (fun i => BornEffect.energy p c i _ (SixArm.beat_unit i (s i)) d _ x)
        apply small (fun i => r73_sqDist_nonneg p _ _)
        intro k
        refine ⟨k,fun i hi => ?_⟩
        change Q p _ _ ≤ _
        rw [p3g_sqdist_symm]
        exact TreeR.le_trans ((hn i).2 (i+n i) (by rw [TreeN.add_comm]; exact TreeN.le_add _ _)
            c _ (SixArm.beat_unit i (s i)) d _ (hy d i)) (ofQ_le_ofQ (eps_le_eps hi))
    have hh := TreeR.converges_add (h false _ ha) (TreeR.converges_neg (h true _ hb'))
    rw [contrast_formula] at hh
    exact hh

def oriented (i : TreeN) : PairName :=
    mulName (BornFamily.native (s i)) ((BornFamily.native i).1,negSeq (BornFamily.native i).2)

theorem images (p : N) (x : V p) (c : SixArm.Site) :
        ∃ y : Bool → TreeN → V p, ∀ d i, Graph p c i (u i) d x (y d i) := by
    have hu (i : TreeN) : r173RotationUnit (val (oriented i)) := SixArm.beat_unit i (s i)
    obtain ⟨a,ha⟩ := BornFamily.family p (fun _ => c) (fun i => i) oriented hu false x
    obtain ⟨b,hb⟩ := BornFamily.family p (fun _ => c) (fun i => i) oriented hu true x
    refine ⟨fun d i => omegaHaarNamedEnergy_class p (if d then b i else a i),?_⟩
    intro d i
    cases d
    · exact ha i
    · exact hb i

theorem terminal_iff (p : N) (x : V p) (c : SixArm.Site) (hb : SixArm.bank p c x = U) :
        (∃ y : Bool → TreeN → V p, (∀ d i, Graph p c i (u i) d x (y d i)) ∧
            ConvergesTo (fun i => W p (y false i) + -W p (y true i)) 𝟘) ↔
        mass p c x true = mass p c x false+r := by
    constructor
    · rintro ⟨y,hy,h⟩
      exact (tie_iff _ _).mp (TreeR.limit_unique (terminal_gap p x c hb y hy) h)
    · intro h
      obtain ⟨y,hy⟩ := images p x c
      have hh := terminal_gap p x c hb y hy
      rw [(tie_iff _ _).mpr h] at hh
      exact ⟨y,hy,hh⟩

theorem shifted (p : N) (x : V p) (c : TreeN → SixArm.Site) (n : TreeN → TreeN)
        (hb : ∀ i, SixArm.bank p (c i) x = U) (d : Bool) (a : F)
        (ha : ConvergesTo (fun i => SixArm.score p (c i) i (u i) (weight d)
            (SixArm.prepare p (c i) U) (i+n i)) a)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e) (l : TreeN → TreeN) (hl : Deep l) :
        ConvergesTo (fun i => SixArm.score p (c i) i (u i) (weight d)
            (cut p (c i) x (e i) (l i)) (i+n i) + -mass p (c i) x d) a := by
    have hu (i : TreeN) : r173RotationUnit (u i) := SixArm.beat_unit i (s i)
    have h := atom_difference p x (fun i => i) diagonal_deep diagonal_gain c u hu d
    have h' := energy_move p _ _ (NeighborSplit.late_bank p c u hu d n U a ha)
        (NeighborSplit.late_error p x c u hu d n U hb)
    have ht := TreeR.converges_add h' h
    rw [add_zero] at ht
    have hf : ConvergesTo (fun i => SixArm.score p (c i) i (u i) (weight d)
            x (i+n i) + -mass p (c i) x d) a := by
        apply change_limit ht
        intro i
        dsimp only
        rw [concat p (c i) x i _ (hu i),BornEffect.energy p (c i) i _ (hu i),add_assoc]
    intro k
    obtain ⟨v,m,hv⟩ := joint_uniform p x (s k)
    obtain ⟨j,hj⟩ := he v
    obtain ⟨q,hq⟩ := hl m
    obtain ⟨b,hb'⟩ := hf (s k)
    refine ⟨TreeN.maxN (TreeN.maxN j q) b,fun i hi => ?_⟩
    have hi' := TreeN.le_of_maxN_le_left hi
    have hn := hv (e i) (hj i (TreeN.le_of_maxN_le_left hi')) (l i)
        (hq i (TreeN.le_of_maxN_le_right hi')) (c i) i (u i) (hu i) (i+n i) d
    have hr := hb' i (TreeN.le_of_maxN_le_right hi)
    have hx := TreeR.add_le_add_right (-mass p (c i) x d) hn.1
    have hy := TreeR.add_le_add_right (-mass p (c i) x d) hn.2
    rw [add_assoc,add_comm (E (s k)),← add_assoc] at hx hy
    have hx' := TreeR.le_trans hx (TreeR.add_le_add_right _ hr.1)
    have hy' := TreeR.le_trans hr.2 (TreeR.add_le_add_right _ hy)
    rw [add_assoc,half] at hx' hy'
    exact ⟨hx',hy'⟩

theorem moving (p : N) (x : V p) (c : TreeN → SixArm.Site) (n : TreeN → TreeN)
        (hn : LongWindow n) (hb : ∀ i, SixArm.bank p (c i) x = U)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e) (l : TreeN → TreeN) (hl : Deep l) :
        let v := gap p c (fun i => cut p (c i) x (e i) (l i)) n
        ConvergesTo (fun i => v i + (mass p (c i) x true + -mass p (c i) x false)) r := by
    intro v
    obtain ⟨ha,hh⟩ := reference p c n hn
    have h := TreeR.converges_add (shifted p x c n hb false _ ha e he l hl)
        (TreeR.converges_neg (shifted p x c n hb true _ hh e he l hl))
    have ht := contrast_formula 𝟘 𝟘
    rw [zero_add,zero_add,zero_add,neg_zero,zero_add] at ht
    rw [ht] at h
    apply change_limit h
    intro i
    dsimp only [v,gap]
    rw [neg_add,neg_neg,add_comm (mass _ _ _ true),add_add_add_comm]
    rfl

theorem moving_price (p : N) (x : V p) (c : TreeN → SixArm.Site) (n : TreeN → TreeN)
        (hn : LongWindow n) (hb : ∀ i, SixArm.bank p (c i) x = U)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e) (l : TreeN → TreeN) (hl : Deep l)
        (ht : ConvergesTo (gap p c (fun i => cut p (c i) x (e i) (l i)) n) 𝟘) :
        ConvergesTo (fun i => mass p (c i) x true + -mass p (c i) x false) r ∧
        (∀ k, ∃ j, ∀ i, j ≤ₚ i → r ≤ (mass p (c i) x false + mass p (c i) x true) + E k) ∧
        𝟙+r ≤ W p x := by
    have hh := TreeR.converges_add (TreeR.converges_neg ht) (moving p x c n hn hb e he l hl)
    rw [neg_zero,zero_add] at hh
    have hd : ConvergesTo (fun i => mass p (c i) x true + -mass p (c i) x false) r := by
        apply change_limit hh
        intro i
        rw [← add_assoc,neg_add_cancel,zero_add]
    have hm (k : TreeN) : ∃ j, ∀ i, j ≤ₚ i →
            r ≤ (mass p (c i) x false + mass p (c i) x true) + E k := by
        obtain ⟨j,hj⟩ := hd k
        refine ⟨j,fun i hi => TreeR.le_trans (hj i hi).2 (TreeR.add_le_add_right _ ?_)⟩
        have h1 := plus_nonnegative p (c i) x
        have h2 := TreeR.add_le_add_right (-mass p (c i) x false) h1
        rw [zero_add,add_neg_cancel] at h2
        rw [add_comm (mass _ _ _ false)]
        exact TreeR.add_le_add_left _ (TreeR.le_trans h2 h1)
    refine ⟨hd,hm,?_⟩
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨j,hj⟩ := hm k
    have h := TreeR.add_le_add_left 𝟙 (hj j (TreeN.le_refl j))
    rw [← add_assoc] at h
    exact TreeR.le_trans h (TreeR.add_le_add_right _ (total_budget p (c j) x (hb j)))

theorem moving_iff (p : N) (x : V p) (c : TreeN → SixArm.Site) (n : TreeN → TreeN)
        (hn : LongWindow n) (hb : ∀ i, SixArm.bank p (c i) x = U)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e) (l : TreeN → TreeN) (hl : Deep l) :
        ConvergesTo (gap p c (fun i => cut p (c i) x (e i) (l i)) n) 𝟘 ↔
        ConvergesTo (fun i => mass p (c i) x true + -mass p (c i) x false) r := by
    constructor
    · exact fun h => (moving_price p x c n hn hb e he l hl h).1
    intro h
    have hh := TreeR.converges_add (moving p x c n hn hb e he l hl) (TreeR.converges_neg h)
    rw [add_neg_cancel] at hh
    apply change_limit hh
    intro i
    rw [add_assoc,add_neg_cancel,add_zero]

theorem moving_deficit (p : N) (x : V p) (c : TreeN → SixArm.Site) (n : TreeN → TreeN)
        (hn : LongWindow n) (hb : ∀ i, SixArm.bank p (c i) x = U)
        (e : TreeN → OmegaHaarAnchorIndex) (he : Exhausts e) (l : TreeN → TreeN) (hl : Deep l)
        (k : TreeN) :
        let v := gap p c (fun i => cut p (c i) x (e i) (l i)) n
        ∃ j, ∀ i, j ≤ₚ i → r ≤ v i + (mass p (c i) x false + mass p (c i) x true) + E k := by
    intro v
    obtain ⟨j,hj⟩ := moving p x c n hn hb e he l hl k
    refine ⟨j,fun i hi => TreeR.le_trans (hj i hi).2
        (TreeR.add_le_add_right _ (TreeR.add_le_add_left _ ?_))⟩
    have h1 := plus_nonnegative p (c i) x
    have h2 := TreeR.add_le_add_right (-mass p (c i) x false) h1
    rw [zero_add,add_neg_cancel] at h2
    rw [add_comm (mass _ _ _ false)]
    exact TreeR.add_le_add_left _ (TreeR.le_trans h2 h1)

end CNNA.NeighborBalance
