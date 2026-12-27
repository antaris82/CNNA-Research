import Phase3_0270.ReducedDecision
import Phase3_0212.CR19b74WordParity

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.RealProtectedDecision
open CNNA.ReducedDecision
namespace CNNA.EnclosingCut

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "A" => OmegaHaarAnchorIndex
local notation "U" => r173RotationOne
local infix:50 " ≤ₚ " => TreeN.PathLE

def home (c : SixArm.Site) : A := ⟨c.g.first.node,c.g.first.arity⟩

theorem mode (p : N) (c : SixArm.Site) (a : A) (ha : OmegaHaarAnchorLE (home c) a)
        (x : V p) (i : P3jrIndex c.g.first.arity) :
        let v := ffBufferMode p c.g.first.node c.g.first.arity i
        B p v (P p a x) = B p v x := by
    intro v
    have hu : P p (home c) v = v :=
        cl104_buffer_mode_cut_fixed p c.g.first.node c.g.first.arity i
    have hh := omegaHaarCompletion_reminimize_nested_up p _ _ ha v
    rw [hu] at hh
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,hh]

theorem complete_read (p : N) (c : SixArm.Site) (a : A) (ha : OmegaHaarAnchorLE (home c) a)
        (x : V p) : SixArm.read p c (P p a x) = SixArm.read p c x := by
    let m := mode p c a ha x
    let w := ffBufferWord c.g.first.arity
    have ho (j : TreeN) :
            (B p (ffLateralOut p c.g.first j) (P p a x),B p (ffLateralOut p c.g.second j) (P p a x)) =
            (B p (ffLateralOut p c.g.first j) x,B p (ffLateralOut p c.g.second j) x) :=
        Prod.ext (m (w c.g.first.out j)) (m (w c.g.secondOut j))
    have hb : SixArm.bank p c (P p a x) = SixArm.bank p c x :=
        Prod.ext (m (w c.k o)) (m (w c.l o))
    have ht : SixArm.tape p c (P p a x) = SixArm.tape p c x := funext (fun j => ho (s j))
    have hi : SixArm.inlet p c (P p a x) = SixArm.inlet p c x := by
        funext j
        cases j with
        | nil => exact ho o
        | cons d n =>
            cases d
            exact Prod.ext (m (w c.g.first.inlet n)) (m (w c.g.secondIn n))
    rw [SixArm.read,hb,ht,hi]
    rfl

theorem residual_invisible (p : N) (c : SixArm.Site) (a : A) (ha : OmegaHaarAnchorLE (home c) a)
        (b : TreeN) (u : C) (hu : r173RotationUnit u) (x : V p) (n : TreeN) :
        SixArm.read p c (SixArm.path p c b u (P p a x) n) =
            SixArm.read p c (SixArm.path p c b u x n) := by
    rw [SixArm.read_path p c b u hu,SixArm.read_path p c b u hu,complete_read p c a ha]

def repeated (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (e : TreeN → A)
        (x : V p) : TreeN → V p
    | [] => P p (e o) x
    | _::n => P p (e (s n)) (SixArm.step p c b u (repeated p c b u e x n))

theorem exact_repeated (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (e : TreeN → A) (he : ∀ j, OmegaHaarAnchorLE (home c) (e j)) (x : V p) (n : TreeN) :
        SixArm.read p c (repeated p c b u e x n) = SixArm.read p c (SixArm.path p c b u x n) := by
    induction n with
    | nil => exact complete_read p c (e o) (he o) x
    | cons j n ih =>
        cases j
        change SixArm.read p c (P p (e (s n)) (SixArm.step p c b u _)) =
            SixArm.read p c (SixArm.step p c b u _)
        rw [complete_read p c _ (he (s n)),SixArm.read_step p c b u hu,
            SixArm.read_step p c b u hu,ih]

theorem repeated_score (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (e : TreeN → A) (he : ∀ j, OmegaHaarAnchorLE (home c) (e j)) (x : V p)
        (n : TreeN) (f : C → F) :
        tally f n (SixArm.tape p c (repeated p c b u e x n)) = SixArm.score p c b u f x n :=
    congrArg (fun w : State => tally f n w.stored) (exact_repeated p c b u hu e he x n)

theorem eventual_exact (p : N) (c : SixArm.Site) (e : TreeN → A) (he : Exhausts e) :
        ∃ j, ∀ i, j ≤ₚ i → ∀ (b : TreeN) (u : C), r173RotationUnit u →
        ∀ (x : V p) (n : TreeN),
        SixArm.read p c (P p (e i) (SixArm.path p c b u (P p (e i) x) n)) =
            SixArm.read p c (SixArm.path p c b u x n) := by
    obtain ⟨j,hj⟩ := he (home c)
    refine ⟨j,?_⟩
    intro i hi b u hu x n
    rw [complete_read p c _ (hj i hi),residual_invisible p c _ (hj i hi) b u hu]

theorem symmetric_autonomous (p : N) (c : SixArm.Site) (b : TreeN)
        (e : TreeN → A) (he : ∀ j, OmegaHaarAnchorLE (home c) (e j)) (n : TreeN) :
        let y := repeated p c b U e (SixArm.prepare p c U) (s n)
        let l := tally plus (s n) (SixArm.tape p c y)
        let r := tally minus (s n) (SixArm.tape p c y)
        𝟘 < l ∧ l = r ∧ ∀ t : F, 𝟘 ≤ t → ¬ Locked l r t := by
    intro y l r
    have hl : l = book plus b U (prepare U) (s n) := by
        unfold l y
        rw [repeated_score p c b U r173Rotation_one_unit e he,
            SixArm.score_eq p c b U r173Rotation_one_unit,SixArm.read_prepare]
    have hr : r = book minus b U (prepare U) (s n) := by
        unfold r y
        rw [repeated_score p c b U r173Rotation_one_unit e he,
            SixArm.score_eq p c b U r173Rotation_one_unit,SixArm.read_prepare]
    have eq := hl.trans ((OmegaTerminalDecision.balanced_actual b (s n)).trans hr.symm)
    refine ⟨?_,eq,?_⟩
    · rw [hl]
      exact (OmegaTerminalDecision.nonzero_balanced_no_lock b n).1
    intro t ht
    rw [eq]
    have hh := TreeR.add_le_add_left r ht
    rw [add_zero] at hh
    exact fun h => h.elim (TreeR.not_lt_of_le hh) (TreeR.not_lt_of_le hh)

end CNNA.EnclosingCut
