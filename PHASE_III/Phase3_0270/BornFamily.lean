import Phase3_0270.BornTerminal

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling
open CNNA.JointStep CNNA.SixArmBudget CNNA.ReducedScores
open CNNA.BornEffect CNNA.BornTail CNNA.SixArmDecision
open CNNA.BornNest CNNA.BornStrong
namespace CNNA.BornFamily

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
set_option maxHeartbeats 950000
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
local notation "oneN" => (constSeq (𝟙 : QStar))
local notation "twoN" => (addSeq oneN oneN)

def rootName (z : CSeq QStar) : CSeq QStar :=
    let k := r84C_k z
    mulSeq (constSeq (r84C_T k)) (r82C_sqrtSeq (mulSeq (constSeq (r84C_E k)) z))

theorem root_eq (z : CSeq QStar) : mkR (rootName z) = r84C_sqrtR (mkR z) := rfl

def adjacent (b : TreeN) : PairName :=
    let a := constSeq (ffGapAdjacent b)
    let w := rootName (constSeq (TField.inv (ffAngleEnergyQ (ffGapAdjacent b))))
    (addSeq (mulSeq twoN a) (negSeq oneN),
        mulSeq twoN (mulSeq w (mulSeq (addSeq oneN (negSeq a)) a)))

theorem adjacent_eq (b : TreeN) : val (adjacent b) = ffFoilAdjacentCoord b := rfl

def native (b : TreeN) : PairName := mulName (adjacent b) (adjacent b)

theorem native_eq (b : TreeN) : val (native b) = rotor b := rfl

def mode (g : FFLateralSite) (k : Child (r248Arity g.arity)) : H :=
    ffNamedBlock p g.node g.arity (ffBufferWord g.arity k o)

def reflect (g : FFLateralSite) (k : Child (r248Arity g.arity)) (q : PairName) (x : H) : H :=
    let v := frame p (mode p g k) (mode p g g.out) q
    ffNamedDifference p x (omegaHaarNamedScale p (mulSeq twoN (ffNamedPairScalar p v x)) v)

def forwardN (g : FFLateralSite) (k : Child (r248Arity g.arity)) (x : H) : H :=
    ffNamedDirectionLimit p g false (reflect p g k ((adjacent b).2,negSeq (adjacent b).1)
        (reflect p g k (constSeq 𝟘,oneN) x))

def backwardN (g : FFLateralSite) (k : Child (r248Arity g.arity)) (x : H) : H :=
    reflect p g k (constSeq 𝟘,oneN) (reflect p g k ((adjacent b).2,negSeq (adjacent b).1)
        (ffNamedDirectionLimit p g true x))

def stepN (q : PairName) (x : H) : H :=
    rotate p (mode p c.g.first c.k) (mode p c.g.second c.l) q
        (forwardN p b c.g.second c.l (forwardN p b c.g.first c.k x))

def backN (q : PairName) (x : H) : H :=
    backwardN p b c.g.first c.k (backwardN p b c.g.second c.l
        (rotate p (mode p c.g.first c.k) (mode p c.g.second c.l) (q.1,negSeq q.2) x))

theorem step_eq (q : PairName) (x : H) :
        J (stepN p c b q x) = SixArm.step p c b (val q) (J x) := rfl

theorem back_eq (q : PairName) (x : H) :
        J (backN p c b q x) = SixArm.back p c b (val q) (J x) := rfl

def pullN (q : PairName) (n : TreeN) (x : H) : H :=
    n.foldl (fun w _ => backN p c b q w) x

theorem walk_eq (q : PairName) (n : TreeN) (x : H) :
        J (walk p (stepN p c b q) x n) = SixArm.path p c b (val q) (J x) n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        exact (step_eq p c b q _).trans (congrArg (SixArm.step p c b (val q)) ih)

theorem pull_eq (q : PairName) (n : TreeN) (x : H) :
        J (pullN p c b q n x) = pull p c b (val q) n (J x) := by
    induction n generalizing x with
    | nil => rfl
    | cons h n ih =>
        cases h
        exact (ih (backN p c b q x)).trans (congrArg (pull p c b (val q) n) (back_eq p c b q x))


theorem lifts (d : Bool) : ∃ f : SixArm.Site → TreeN → PairName → TreeN → H → H,
        ∀ c b q n x, J (f c b q n x) = effect p c b (val q) d n (J x) := by
    obtain ⟨z,hz⟩ : ∃ y : H, J y = Z p := Quotient.exists_rep _
    obtain ⟨a,ha⟩ := TreeR.exists_rep c109Half
    have hs (c : SixArm.Site) (x : H) (n : TreeN) :
            J (stored p c d a z x n) = slots p c d n (J x) := by
        induction n with
        | nil => exact hz
        | cons h n ih =>
            cases h
            change A p (S p (B p (J (packets p c d n)) (J x) * mkR a) (J (packets p c d n)))
                (J (stored p c d a z x n)) = _
            rw [ih,ha,packets_eq,slots_succ]
            rfl
    refine ⟨fun c b q n x => pullN p c b q n
        (stored p c d a z (walk p (stepN p c b q) x n) n),?_⟩
    intro c b q n x
    rw [pull_eq,hs,walk_eq]
    rfl

theorem limit_family {ι : Type} (a : ι → TreeN → V p) (μ : ι → TreeN → TreeN)
        (hc : ∀ i, OmegaPinnedRealEnergyCauchy
            (fun n => omegaHaarNamedEnergyCompletion_pinned p (a i n)) (μ i))
        (f : ι → TreeN → H) (hf : ∀ i n, J (f i n) = a i n) :
        ∃ v : ι → H, ∀ i, OmegaHaarCompletionConverges p (a i) (J (v i)) := by
    have he (i : ι) : (fun n => omegaHaarNamedEnergyLimit p (f i n)) =
            fun n => omegaHaarNamedEnergyCompletion_pinned p (a i n) := by
        funext n
        exact congrArg (omegaHaarNamedEnergyCompletion_pinned p) (hf i n)
    have h (i : ι) : OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyLimit p (f i n)) (μ i) := by
        rw [he]
        exact hc i
    refine ⟨fun i => omegaHaarNamedDiagonal p (f i) (μ i) (h i),?_⟩
    intro i
    unfold OmegaHaarCompletionConverges
    rw [← he]
    exact omegaHaarNamedDiagonal_strong p (f i) (μ i) (h i)

theorem family {ι : Type} (sites : ι → SixArm.Site) (width : ι → TreeN) (q : ι → PairName)
        (hu : ∀ i, r173RotationUnit (val (q i))) (d : Bool) (x : V p) :
        ∃ v : ι → H, ∀ i,
        OmegaHaarCompletionConverges p
            (fun n => effect p (sites i) (width i) (val (q i)) d n x) (J (v i)) := by
    induction x using Quotient.ind with
    | _ X =>
        obtain ⟨t,ht⟩ := TreeR.archimedean (W p (J X))
        obtain ⟨f,hf⟩ := lifts p d
        exact limit_family p _ (fun i => reserveMod p X (width i) t)
            (fun i => cauchy p (sites i) (width i) _ (hu i) d (J X) _
                (uniform p (sites i) (width i) _ (hu i) d X t (TreeR.le_of_lt ht)))
            (fun i n => f (sites i) (width i) (q i) n X)
            (fun i n => hf (sites i) (width i) (q i) n X)

theorem simultaneous (sites : TreeN → SixArm.Site) (d : Bool) (x : V p) :
        ∃ v : TreeN → V p, ∀ b,
        OmegaHaarCompletionConverges p (fun n => effect p (sites b) b (rotor b) d n x) (v b) := by
    have hu (b : TreeN) : r173RotationUnit (val (native b)) := by
        rw [native_eq]
        exact rotor_unit b
    obtain ⟨v,hv⟩ := family p sites (fun b => b) native hu d x
    refine ⟨fun b => J (v b),?_⟩
    intro b
    rw [← native_eq]
    exact hv b


def named_prefix (x : H) (l : TreeN) : H :=
    let v := frame p (mode p c.g.first c.k) (mode p c.g.second c.l) (bankName p c x)
    StreamSynthesis.sumsName p c v (inputName p c x) l

theorem prefix_eq (x : H) (l : TreeN) :
        J (named_prefix p c x l) = preparePrefix p c
            (SixArm.bank p c (J x)) (SixArm.inlet p c (J x)) l := by
    induction l with
    | nil => rfl
    | cons h n ih =>
        cases h
        change A p (r169Frame p (J (StreamSynthesis.arrivingName p c.g.first n))
            (J (StreamSynthesis.arrivingName p c.g.second n)) (val (inputName p c x n)).1
            (val (inputName p c x n)).2) (J (named_prefix p c x n)) =
                preparePrefix p c (SixArm.bank p c (J x)) (SixArm.inlet p c (J x)) (s n)
        rw [StreamSynthesis.add_one,ih,input_name_eq,StreamSynthesis.arriving_name,
            StreamSynthesis.arriving_name]

theorem prefix_budget (x : H) (l : TreeN) : W p (J (named_prefix p c x l)) ≤ W p (J x) := by
    rw [prefix_eq,← omegaHaarCompletion_pair_self,prefix_prepare_energy,← omegaHaarCompletion_pair_self]
    exact ReadBudget.joint_budget p c (J x) l

theorem simultaneous_prefix (sites : TreeN → SixArm.Site) (d : Bool) (x : V p) (l : TreeN → TreeN) :
        ∃ v : TreeN → V p, ∀ b,
        OmegaHaarCompletionConverges p (fun n => effect p (sites b) b (rotor b) d n
            (preparePrefix p (sites b) (SixArm.bank p (sites b) x)
                (SixArm.inlet p (sites b) x) (l b))) (v b) := by
    induction x using Quotient.ind with
    | _ X =>
        obtain ⟨t,ht⟩ := TreeR.archimedean (W p (J X))
        obtain ⟨f,hf⟩ := lifts p d
        let Y := fun b => named_prefix p (sites b) X (l b)
        let a := fun b n => effect p (sites b) b (rotor b) d n (J (Y b))
        let μ := fun b => reserveMod p (Y b) b t
        have hc (b : TreeN) : OmegaPinnedRealEnergyCauchy
                (fun n => omegaHaarNamedEnergyCompletion_pinned p (a b n)) (μ b) :=
            cauchy p (sites b) b _ (rotor_unit b) d (J (Y b)) _
                (uniform p (sites b) b _ (rotor_unit b) d (Y b) t
                    (TreeR.le_trans (prefix_budget p (sites b) X (l b)) (TreeR.le_of_lt ht)))
        obtain ⟨v,hv⟩ := limit_family p a μ hc (fun b n => f (sites b) b (native b) n (Y b))
            (fun b n => hf (sites b) b (native b) n (Y b))
        refine ⟨fun b => J (v b),?_⟩
        intro b
        have hh := hv b
        unfold a Y at hh
        rw [prefix_eq] at hh
        exact hh

end Word
end CNNA.BornFamily
