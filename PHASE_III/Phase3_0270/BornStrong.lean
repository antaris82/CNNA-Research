import Phase3_0270.BornNest

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling
open CNNA.JointStep CNNA.SixArmBudget CNNA.ReducedScores
open CNNA.BornEffect CNNA.BornTail CNNA.SixArmDecision
open CNNA.BornNest
namespace CNNA.BornStrong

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

local notation "H" => OmegaHaarNamedEnergyCauchy p
local notation "J" => omegaHaarNamedEnergy_class p
local notation "L" => pull p c b u

def Realizes (f : V p → V p) : Prop := ∃ g : H → H, ∀ x, J (g x) = f (J x)

theorem compose {f g : V p → V p} (hf : Realizes p f) (hg : Realizes p g) :
        Realizes p (fun x => f (g x)) := by
    obtain ⟨l,hl⟩ := hf
    obtain ⟨m,hm⟩ := hg
    exact ⟨fun x => l (m x),fun x => (hl _).trans (congrArg f (hm x))⟩

theorem reflection (k : F) (v : V p) : Realizes p (ffOutletRankReflection p k v) := by
    obtain ⟨z,rfl⟩ := TreeR.exists_rep k
    refine Quotient.inductionOn v ?_
    intro y
    exact ⟨fun x => ffNamedDifference p x
        (omegaHaarNamedScale p (mulSeq z (ffNamedPairScalar p y x)) y),fun _ => rfl⟩

theorem forward (g : FFLateralSite) (k : Child (r248Arity g.arity)) :
        Realizes p (ewBridgeOutletStep p g k b) := by
    have hh : Realizes p (ffLateralLimit p g false) := ⟨ffNamedDirectionLimit p g false,fun _ => rfl⟩
    let m := ffFoilCellMixNormal p g.node g.arity k g.out o o
    let a := ffFoilAdjacentCoord b
    unfold ewBridgeOutletStep ewBridgeOutletCell ffFoilCellReflect
    exact compose p hh (compose p (reflection p omegaRealTwo (m a.2 (-a.1)))
        (reflection p omegaRealTwo (m 𝟘 𝟙)))

theorem backward (g : FFLateralSite) (k : Child (r248Arity g.arity)) :
        Realizes p (ewBridgeOutletInv p g k b) := by
    have hh : Realizes p (ffLateralLimit p g true) := ⟨ffNamedDirectionLimit p g true,fun _ => rfl⟩
    let m := ffFoilCellMixNormal p g.node g.arity k g.out o o
    let a := ffFoilAdjacentCoord b
    unfold ewBridgeOutletInv ffFoilCellReflect
    exact compose p (reflection p omegaRealTwo (m 𝟘 𝟙))
        (compose p (reflection p omegaRealTwo (m a.2 (-a.1))) hh)

def frame (v w : H) (z : PairName) : H :=
    omegaHaarNamedSum p (omegaHaarNamedScale p z.1 v) (omegaHaarNamedScale p z.2 w)

def rotate (v w : H) (q : PairName) (x : H) : H :=
    let z := (ffNamedPairScalar p x v,ffNamedPairScalar p x w)
    omegaHaarNamedSum p (ffNamedDifference p x (frame p v w z)) (frame p v w (mulName q z))

theorem rotation (v w : V p) : Realizes p (r174AmbientRotation p v w u) := by
    obtain ⟨q,rfl⟩ := pair_name_exists u
    refine Quotient.inductionOn v ?_
    intro a
    refine Quotient.inductionOn w ?_
    intro l
    exact ⟨rotate p a l q,fun _ => rfl⟩

theorem step : Realizes p (SixArm.step p c b u) := by
    unfold SixArm.step
    exact compose p (rotation p u (cl104U p c.g.first c.k) (cl104U p c.g.second c.l))
        (compose p (forward p b c.g.second c.l) (forward p b c.g.first c.k))

theorem back : Realizes p (SixArm.back p c b u) := by
    unfold SixArm.back
    exact compose p (backward p b c.g.first c.k) (compose p (backward p b c.g.second c.l)
        (rotation p (r173RotationInv u) (cl104U p c.g.first c.k) (cl104U p c.g.second c.l)))


def out (g : FFLateralSite) (j : TreeN) : H :=
    ffNamedBlock p g.node g.arity (ffBufferWord g.arity g.out (s j))

def packets (d : Bool) (j : TreeN) : H :=
    frame p (out p c.g.first j) (out p c.g.second j)
        (constSeq 𝟙,if d then negSeq (constSeq 𝟙) else constSeq 𝟙)

theorem packets_eq (d : Bool) (j : TreeN) : J (packets p c d j) = K j d := by
    cases d <;> rfl

def stored (d : Bool) (a : CSeq QStar) (z : H) (x : H) : TreeN → H
    | [] => z
    | _::n => omegaHaarNamedSum p
        (omegaHaarNamedScale p (mulSeq (ffNamedPairScalar p (packets p c d n) x) a)
            (packets p c d n)) (stored d a z x n)

theorem slots_lift (d : Bool) : ∃ v : H → TreeN → H, ∀ x n, J (v x n) = O d n (J x) := by
    obtain ⟨z,hz⟩ : ∃ y : H, J y = Z p := Quotient.exists_rep _
    obtain ⟨a,ha⟩ := TreeR.exists_rep c109Half
    refine ⟨stored p c d a z,?_⟩
    intro x n
    induction n with
    | nil => exact hz
    | cons h n ih =>
        cases h
        change A p (S p (B p (J (packets p c d n)) (J x) * mkR a) (J (packets p c d n)))
            (J (stored p c d a z x n)) = _
        rw [ih,ha,packets_eq,slots_succ]
        rfl

def walk (g : H → H) (x : H) : TreeN → H
    | [] => x
    | _::n => g (walk g x n)

theorem path_lift : ∃ v : H → TreeN → H, ∀ x n, J (v x n) = T (J x) n := by
    obtain ⟨g,hg⟩ := step p c b u
    refine ⟨walk p g,?_⟩
    intro x n
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        exact (hg _).trans (congrArg (SixArm.step p c b u) ih)

theorem pull_lift : ∃ v : TreeN → H → H, ∀ n x, J (v n x) = L n (J x) := by
    obtain ⟨g,hg⟩ := back p c b u
    let v := fun (n : TreeN) (x : H) => n.foldl (fun w _ => g w) x
    refine ⟨v,?_⟩
    intro n x
    induction n generalizing x with
    | nil => rfl
    | cons h n ih =>
        cases h
        exact (ih (g x)).trans (congrArg (L n) (hg x))

theorem lifted (d : Bool) : ∃ v : TreeN → H → H, ∀ n x, J (v n x) = P d n (J x) := by
    obtain ⟨f,hf⟩ := path_lift p c b u
    obtain ⟨g,hg⟩ := slots_lift p c d
    obtain ⟨l,hl⟩ := pull_lift p c b u
    refine ⟨fun n x => l n (g (f x n) n),?_⟩
    intro n x
    rw [hl,hg,hf]
    rfl

theorem terminal (hu : r173RotationUnit u) (d : Bool) (x : V p) :
        ∃ y, OmegaHaarCompletionConverges p (fun n => P d n x) y := by
    induction x using Quotient.ind with
    | _ X =>
        obtain ⟨v,hv⟩ := lifted p c b u d
        obtain ⟨μ,hμ⟩ := modulus p c b u hu d (J X)
        exact omegaHaarCompletion_complete_of_named p (fun n => P d n (J X)) μ
            (cauchy p c b u hu d (J X) μ hμ) (fun n => v n X) (fun n => hv n X)


theorem uniform (hu : r173RotationUnit u) (d : Bool) (x : H) (t : TreeN)
        (ht : W p (J x) ≤ natR t) :
        RCauchyMod (score (weight d) (J x)) (reserveMod p x b t) := by
    obtain ⟨I,hIC,hI⟩ := inlet_total_exists p c (J x)
    let l := omegaLedger p c b u hu (J x) I hI
    have hh := StreamSynthesis.least_bound p c _ _ (J x) rfl rfl I hIC
    rw [omegaHaarCompletion_pair_self] at hh
    have hbound := named_reserve_bound p c b u hu x I hI hIC t (TreeR.le_trans hh ht)
    obtain ⟨hL,hS⟩ := ledger_cauchy l (reserveMod p x b t) hbound
    cases d
    · have e : score (weight false) (J x) = l.left :=
        funext (fun n => ((omega_ledger_reads p c b u hu (J x) I hI n).1).symm)
      exact e.symm ▸ hL
    · have e : score (weight true) (J x) = l.right :=
        funext (fun n => ((omega_ledger_reads p c b u hu (J x) I hI n).2.1).symm)
      exact e.symm ▸ hS

theorem beyond (hu : r173RotationUnit u) (d : Bool) (x : H) (t : TreeN)
        (ht : W p (J x) ≤ natR t) (k l : TreeN) (hl : reserveMod p x b t k ≤ₚ l)
        (y : V p) (hy : OmegaHaarCompletionConverges p (fun m => P d m (J x)) y) :
        Q p (P d l (J x)) y ≤ E k := by
    have hc := (r73_haarCauchy_iff_sqDist p (fun m => P d m (J x)) (reserveMod p x b t)).1
        (cauchy p c b u hu d (J x) _ (uniform p c b u hu d x t ht))
    rw [p3g_sqdist_symm]
    exact p3c_limit_sqdist_bound p _ y hy l (reserveMod p x b t k) (E k)
        (fun m hm => hc k m l hm hl)

theorem diagonal (x : V p) (floor : TreeN → TreeN) :
        ∃ n : TreeN → TreeN, ∀ b, floor b ≤ₚ n b ∧ ∀ l, n b ≤ₚ l →
        ∀ (c : SixArm.Site) (u : C), r173RotationUnit u → ∀ (d : Bool) (y : V p),
        OmegaHaarCompletionConverges p (fun m => effect p c b u d m x) y →
        Q p (effect p c b u d l x) y ≤ E b := by
    induction x using Quotient.ind with
    | _ X =>
        obtain ⟨t,ht⟩ := TreeR.archimedean (W p (J X))
        refine ⟨fun b => TreeN.maxN (floor b) (reserveMod p X b t b),?_⟩
        intro b
        refine ⟨TreeN.le_maxN_left _ _,?_⟩
        intro l hl c u hu d y hy
        exact beyond p c b u hu d X t (TreeR.le_of_lt ht) b l (TreeN.le_of_maxN_le_right hl) y hy

end Word
end CNNA.BornStrong
