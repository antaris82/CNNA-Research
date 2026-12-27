import Phase3_0269.TruncatedScores
import Phase3_0270.EnclosingCut
import Phase3_0270.FixedBoth

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain
open CNNA.ReducedScores CNNA.ReducedDecision
namespace CNNA.JointReduction

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "D" => omegaHaarCompletion_difference
local notation "R" => r173RotationNorm
local notation "W" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex
local notation "U" => r173RotationOne
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE

def cut (p : N) (c : SixArm.Site) (x : V p) (e : A) (L : TreeN) : V p :=
    preparePrefix p c (SixArm.bank p c (P p e x)) (SixArm.inlet p c (P p e x)) L

theorem contract (p : N) (c : SixArm.Site) (x : V p) (e : A) (L : TreeN) :
        W p (cut p c x e L) ≤ W p x := by
    apply TreeR.le_trans _ (omegaHaarCompletion_reminimize_energy_le p e x)
    rw [cut,← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,prefix_prepare_energy]
    exact ReadBudget.joint_budget p c _ L

theorem visible_error (p : N) (c : SixArm.Site) (x : V p) (e : A) (L n : TreeN) :
        let v := D p x (cut p c x e L)
        R (SixArm.bank p c v)+inputPrefix (SixArm.inlet p c v) (L+n) ≤
            W p (D p x (P p e x)) + inputPrefix (fun j => SixArm.inlet p c x (L+j)) n := by
    intro v
    let y := P p e x
    let z := D p x y
    obtain ⟨hb,_,hf,ht⟩ := omega_prefix_realization p c (SixArm.bank p c y) (SixArm.inlet p c y) L
    have h0 : SixArm.bank p c v = SixArm.bank p c z := by
        unfold v z cut
        rw [TruncatedScores.bank_difference,TruncatedScores.bank_difference,hb]
    have h1 : inputPrefix (SixArm.inlet p c v) L = inputPrefix (SixArm.inlet p c z) L := by
        apply (prefix_agree o U (SixArm.read p c v) (SixArm.read p c z) h0 L _).2
        intro j hj
        change SixArm.inlet p c v j = SixArm.inlet p c z j
        unfold v z cut
        rw [TruncatedScores.inlet_difference,TruncatedScores.inlet_difference,hf j hj]
    have h2 : (fun j => SixArm.inlet p c v (L+j)) = (fun j => SixArm.inlet p c x (L+j)) := by
        funext j
        unfold v cut
        rw [TruncatedScores.inlet_difference,ht _ (TreeN.le_add L j)]
        unfold c106Diff czero
        rw [neg_zero,add_zero,add_zero]
    rw [prefix_concat,h0,h1,h2,add_comm (inputPrefix _ n),← add_assoc,← omegaHaarCompletion_pair_self]
    exact TreeR.add_le_add_right _ (ReadBudget.joint_budget p c z L)

theorem score_error (p : N) (c : SixArm.Site) (x : V p) (e : A) (L n : TreeN)
        (b : TreeN) (u : C) (hu : r173RotationUnit u) (d : Bool) :
        SixArm.score p c b u (weight d) (D p x (cut p c x e L)) n ≤
            W p (D p x (P p e x)) + inputPrefix (fun j => SixArm.inlet p c x (L+j)) n := by
    apply TreeR.le_trans _ (visible_error p c x e L n)
    have hn : n ≤ₚ L+n := by rw [TreeN.add_comm]; exact TreeN.le_add _ _
    apply TreeR.le_trans _ (TreeR.add_le_add_left _ (prefix_mono _ hn))
    rw [SixArm.score_eq p c b u hu]
    cases d
    · exact prefix_plus_bound b u hu (SixArm.read p c _) n
    · exact prefix_minus_bound b u hu (SixArm.read p c _) n

theorem joint_uniform (p : N) (x : V p) (k : TreeN) :
        ∃ (a : A) (m : TreeN), ∀ e, OmegaHaarAnchorLE a e → ∀ L, m ≤ₚ L →
        ∀ (c : SixArm.Site) (b : TreeN) (u : C), r173RotationUnit u →
        ∀ (n : TreeN) (d : Bool), Near k
            (SixArm.score p c b u (weight d) (cut p c x e L) n)
            (SixArm.score p c b u (weight d) x n) := by
    obtain ⟨j,hj⟩ := dyadic (W p x) (s k)
    rw [mul_comm] at hj
    have hp : 𝟘 < E j := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    have hi0 : 𝟘 ≤ i := TreeR.le_of_lt (c109_pos_of_mul_pos hp
        (by rw [mul_comm,hi]; exact TreeR.zero_lt_one : 𝟘 < i*E j))
    obtain ⟨l,hl⟩ := dyadic (𝟙+i) (s k)
    obtain ⟨a,ha⟩ := r185Directed_response_energy p x (s l)
    obtain ⟨m,hm⟩ := TruncatedScores.input_uniform p x (s l)
    refine ⟨a,m,?_⟩
    intro e he L hL c b u hu n d
    let y := cut p c x e L
    have h1 := TreeR.add_le_add (ha e he) (hm L hL c n)
    rw [half] at h1
    have hf := TreeR.le_trans (score_error p c x e L n b u hu d) h1
    have hb : SixArm.score p c b u (weight d) (D p y x) n ≤ E l := by
        rw [TruncatedScores.score_swap p c b u hu x y n d]
        exact hf
    have ht := TreeR.le_of_lt hp
    have hf' := TreeR.add_le_add hj hl
    have hb' := TreeR.add_le_add (TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left ht
        (contract p c x e L)) hj) hl
    rw [half] at hf' hb'
    exact ⟨TreeR.le_trans (TruncatedScores.quantitative_visible p c b u hu x y d n _ _ ht hi0 hi _ hf)
        (TreeR.add_le_add_left _ hf'),
        TreeR.le_trans (TruncatedScores.quantitative_visible p c b u hu y x d n _ _ ht hi0 hi _ hb)
        (TreeR.add_le_add_left _ hb')⟩

def Deep (L : TreeN → TreeN) : Prop := ∀ m, ∃ d : TreeN, ∀ i, d ≤ₚ i → m ≤ₚ L i

private theorem join {x y z : F} {k : TreeN} (h : x ≤ y+E (s k)) (g : y ≤ z+E (s k)) :
        x ≤ z+E k := by
    have hh := TreeR.le_trans h (TreeR.add_le_add_right (E (s k)) g)
    rw [add_assoc,half] at hh
    exact hh

theorem joint_limits (p : N) (x : V p) (e : TreeN → A) (he : Exhausts e)
        (L : TreeN → TreeN) (hL : Deep L)
        (c : TreeN → SixArm.Site) (b : TreeN → TreeN) (u : TreeN → C)
        (hu : ∀ i, r173RotationUnit (u i)) (n : TreeN → TreeN) (d : Bool) (v : F) :
        ConvergesTo (fun i => SixArm.score p (c i) (b i) (u i) (weight d) x (n i)) v ↔
        ConvergesTo (fun i => SixArm.score p (c i) (b i) (u i) (weight d) (cut p (c i) x (e i) (L i)) (n i)) v := by
    constructor
    · intro h k
      obtain ⟨a,m,ha⟩ := joint_uniform p x (s k)
      obtain ⟨r,hr⟩ := he a
      obtain ⟨q,hq⟩ := hL m
      let j := TreeN.maxN r q
      obtain ⟨l,hl⟩ := h (s k)
      refine ⟨TreeN.maxN j l,?_⟩
      intro i hi
      have hj := TreeN.le_trans (TreeN.le_maxN_left j l) hi
      have h1 := ha (e i) (hr i (TreeN.le_trans (TreeN.le_maxN_left _ _) hj))
          (L i) (hq i (TreeN.le_trans (TreeN.le_maxN_right _ _) hj))
          (c i) (b i) (u i) (hu i) (n i) d
      have h2 := hl i (TreeN.le_trans (TreeN.le_maxN_right _ _) hi)
      exact ⟨join h1.1 h2.1,join h2.2 h1.2⟩
    · intro h k
      obtain ⟨a,m,ha⟩ := joint_uniform p x (s k)
      obtain ⟨r,hr⟩ := he a
      obtain ⟨q,hq⟩ := hL m
      let j := TreeN.maxN r q
      obtain ⟨l,hl⟩ := h (s k)
      refine ⟨TreeN.maxN j l,?_⟩
      intro i hi
      have hj := TreeN.le_trans (TreeN.le_maxN_left j l) hi
      have h1 := ha (e i) (hr i (TreeN.le_trans (TreeN.le_maxN_left _ _) hj))
          (L i) (hq i (TreeN.le_trans (TreeN.le_maxN_right _ _) hj))
          (c i) (b i) (u i) (hu i) (n i) d
      have h2 := hl i (TreeN.le_trans (TreeN.le_maxN_right _ _) hi)
      exact ⟨join h1.2 h2.1,join h2.2 h1.1⟩

theorem joint_majority (p : N) (x : V p) (e : TreeN → A) (he : Exhausts e)
        (L : TreeN → TreeN) (hL : Deep L)
        (c : TreeN → SixArm.Site) (b : TreeN → TreeN) (u : TreeN → C)
        (hu : ∀ i, r173RotationUnit (u i)) (n : TreeN → TreeN) (v : F)
        (hv : ConvergesTo (fun i => SixArm.score p (c i) (b i) (u i) plus x (n i)) v)
        (hgap : W p x < v+v) :
        ∃ j, ∀ i, j ≤ₚ i → Protected p (c i) (b i) (u i) (hu i) (cut p (c i) x (e i) (L i)) (n i) := by
    have hl := (joint_limits p x e he L hL c b u hu n false v).mp hv
    have h := TreeR.converges_add (TreeR.converges_add hl hl)
        (omegaRealConverges_constant (-(W p x)))
    have hp : 𝟘 < (v+v)+ -W p x := (TreeR.pos_iff _).2 hgap
    obtain ⟨j,hj⟩ := OmegaTerminalDecision.eventual_positive hp h
    refine ⟨j,?_⟩
    intro i hi
    let y := cut p (c i) x (e i) (L i)
    obtain ⟨t,ht,ht'⟩ := inlet_total_exists p (c i) y
    refine ⟨t,ht',ht,?_⟩
    let l := omegaLedger p (c i) (b i) (u i) (hu i) y t ht'
    apply l.stable_left
    apply (RealProtectedDecision.left_lock_iff_majority (l.balance (n i))).mpr
    have hs := (omega_ledger_reads p (c i) (b i) (u i) (hu i) y t ht' (n i)).1
    have hh := TreeR.add_lt_add_right (W p x) (hj i hi)
    let a := SixArm.score p (c i) (b i) (u i) plus y (n i)
    change 𝟘 + W p x < (a+a + -W p x) + W p x at hh
    rw [zero_add,add_assoc (a+a),neg_add_cancel,add_zero] at hh
    rw [hs]
    exact TreeR.lt_of_le_of_lt (TreeR.le_trans (account_bound p (c i) y t ht)
        (contract p (c i) x (e i) (L i))) hh

theorem joint_adjacent (p : N) (c : SixArm.Site) (e : TreeN → A) (he : Exhausts e)
        (L : TreeN → TreeN) (hL : Deep L)
        (n : TreeN → TreeN) (hn : LongWindow n) :
        ∃ j, ∀ b, j ≤ₚ b → Protected p c b (AdjacentBeat.comparison b)
          (SixArm.beat_unit b (s b)) (cut p c (SixArm.prepare p c U) (e b) (L b)) (n b) := by
    apply joint_majority p (SixArm.prepare p c U) e he L hL (fun _ => c) (fun b => b)
        AdjacentBeat.comparison (fun b => SixArm.beat_unit b (s b)) n
        ((𝟙+limitMoment.2)*c109Half) (AdjacentOmega.beat_scores p c n hn).1
    rw [← omegaHaarCompletion_pair_self,prepare_energy,← left_distrib,c109_half_double,mul_one]
    have h := TreeR.add_lt_add_right 𝟙 AdjacentOmega.positive_beat
    rw [zero_add,add_comm limitMoment.2] at h
    exact h

def difference (p : N) (c : SixArm.Site) (e : TreeN → A) (L n : TreeN → TreeN) (u : TreeN → C)
        (b : TreeN) : F :=
    let x := cut p c (SixArm.prepare p c U) (e b) (L b)
    SixArm.score p c b (u b) plus x (n b) + -SixArm.score p c b (u b) minus x (n b)

theorem joint_contrast (p : N) (c : SixArm.Site) (e : TreeN → A) (he : Exhausts e)
        (L : TreeN → TreeN) (hL : Deep L) (n : TreeN → TreeN) (hn : LongWindow n) :
        ConvergesTo (difference p c e L n rotor) 𝟘 ∧
        ConvergesTo (difference p c e L n AdjacentBeat.comparison) limitMoment.2 ∧
        (𝟘 : F) < limitMoment.2 := by
    let x := SixArm.prepare p c U
    have h (u : TreeN → C) (hu : ∀ b, r173RotationUnit (u b)) (v w : F)
            (hv : ConvergesTo (fun b => SixArm.score p c b (u b) plus x (n b)) v)
            (hw : ConvergesTo (fun b => SixArm.score p c b (u b) minus x (n b)) w) :
            ConvergesTo (difference p c e L n u) (v+ -w) :=
        TreeR.converges_add
            ((joint_limits p x e he L hL (fun _ => c) (fun b => b) u hu n false v).mp hv)
            (TreeR.converges_neg
                ((joint_limits p x e he L hL (fun _ => c) (fun b => b) u hu n true w).mp hw))
    obtain ⟨hl,hr⟩ := SixArm.long_halves p c (fun _ => U) (fun _ => r173Rotation_one_unit) n hn
    have h0 := h rotor rotor_unit _ _ hl hr
    rw [add_neg_cancel] at h0
    obtain ⟨ha,hb⟩ := AdjacentOmega.beat_scores p c n hn
    have h1 := h AdjacentBeat.comparison (fun b => SixArm.beat_unit b (s b)) _ _ ha hb
    have e1 (v : F) : (𝟙+v)*c109Half + -((𝟙+ -v)*c109Half) = v := by
        rw [← neg_mul,← right_distrib,neg_add,neg_neg,add_add_add_comm,
            add_neg_cancel,zero_add,right_distrib,← left_distrib,c109_half_double,mul_one]
    rw [e1] at h1
    exact ⟨h0,h1,AdjacentOmega.positive_beat⟩

end CNNA.JointReduction
