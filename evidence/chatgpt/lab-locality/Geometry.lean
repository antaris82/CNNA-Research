import Lab

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.Geometry
local notation "W" => ffDRPProtectedRound
open CNNA.AutoPhase CNNA.Lab
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "T" => ffDRPTrain
local notation "R" => TreeR QStar
local notation "F" => omegaHaarCompletion_reflection
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (p : N)

def fixedOutside (q : OmegaHaarAnchorIndex) (f : H p → H p) :=
    ∀ x, P p q x = Z p → f x = x

def flip (q : OmegaHaarAnchorIndex) (x : H p) := S p (-𝟙) (F p q x)

theorem isometry (q : OmegaHaarAnchorIndex) (x y : H p) :
    B p (flip p q x) (flip p q y) = B p x y := by
    rw [flip,flip,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_reflection_pair,neg_mul,one_mul,neg_mul,one_mul,neg_neg]

theorem sameRegionalEnergy (q r : OmegaHaarAnchorIndex) (x : H p) :
    E p (P p r (flip p q x)) = E p (P p r (F p q x)) := by
    rw [flip,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_energy_scale,
        neg_mul_neg,one_mul,one_mul]

theorem supported (q : OmegaHaarAnchorIndex) : fixedOutside p q (flip p q) := by
    intro x h
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [flip,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_reflection,h,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_zero_right,zero_add,neg_mul,one_mul,neg_neg]

theorem separate (x : H p) (h : P p feed x = x) : P p drain x = Z p := by
    rw [← h]
    exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
        (r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node _ _ (by decide)))

theorem differs : letterA ≠ letterB := by
    intro h
    have e := single letterA (Or.inl rfl)
    cases e with
    | inl v => exact v.1 (congrArg Prod.fst h)
    | inr v => exact v.2 rfl

def process (fop : H p → H p) (w : H p) : H p :=
    let x := active p w
    let f := P p feed w
    let t := mouth p f
    let m := residue p x
    A p (A p (W p site TreeN.one (addCell p (clean p x) t))
        (fop (moveSeven p (D p f (T p rail o (code t []))))))
        (A p (ffDRPBank p rail o (code m [])) (moveSeven p (P p drain w)))

theorem localTick (fop : H p → H p) (hf : fixedOutside p drain fop)
    (x t y z m : R) (xs : List R) (v : R × R) (old : List (R × R))
    (n : Nat) (ys : List R) :
    process p fop (frame p x m (y::z::xs) v old (uniform t (n+1)) ys) =
    frame p z (leftOver x t y) xs (produced x t y) (v::old) (uniform t n) (code m ys) := by
    let r := body p x (y::z::xs) (bank v) old
    have h : bare p r := bodyBare p _ _ _ _
    obtain ⟨f,d,a⟩ := unpack p _ (cellQuiet p r h m) (uniform t (n+1)) ys
    unfold process frame
    dsimp only [r] at f d a ⊢
    rw [a,f,d,uniform,mouthExact,residueExact p _ (bodyBare p _ _ _ _),
        (exchange p _ (bodyBare p _ _ _ _).2 m t).2,takeSeven,hf _ (separate p _ (feedFixed p _ _)),putSeven,advance]
    rfl

theorem localResult (fop : H p → H p) (hf : fixedOutside p drain fop) (n : Nat) :
    let w := start p (n+3)
    let g := process p fop
    sample p (g (g w)) = letterA ∧ sample p (g (g (g w))) = letterA := by
    dsimp only [start,pulses,port]
    rw [localTick p fop hf,localTick p fop hf,localTick p fop hf,observed,observed,twoSigns.1]
    exact ⟨rfl,rfl⟩

theorem outputExcluded : ¬fixedOutside p drain (F p drain) := by
    intro h
    exact differs ((localResult p _ h 0).2.symm.trans (comparison p 0).2.1)

theorem inputTick (x t y z m : R) (xs : List R) (v : R × R) (old : List (R × R))
    (n : Nat) (ys : List R) :
    process p (flip p feed) (frame p x m (y::z::xs) v old (uniform t (n+1)) ys) =
    frame p z (leftOver x t y) xs (produced x t y) (v::old) (uniform (-t) n) (code m ys) := by
    let r := body p x (y::z::xs) (bank v) old
    have h : bare p r := bodyBare p _ _ _ _
    obtain ⟨f,d,a⟩ := unpack p _ (cellQuiet p r h m) (uniform t (n+1)) ys
    unfold process frame
    dsimp only [r] at f d a ⊢
    rw [a,f,d,uniform,mouthExact,residueExact p _ (bodyBare p _ _ _ _),
        (exchange p _ (bodyBare p _ _ _ _).2 m t).2,takeSeven,flip,unchanged,putSeven,advance]
    have e : S p (-𝟙) (T p rail o (uniform t n)) = T p rail o (uniform (-t) n) := by
        rw [← reverseFeed]
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_reflection,
            separate p _ (feedFixed p _ _),omegaHaarCompletion_scale_zeroVector,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
            zero_add,neg_mul,one_mul]
    rw [e]
    rfl

theorem inputResult (n : Nat) :
    let w := start p (n+3)
    let g := process p (flip p feed)
    sample p (g (g w)) = letterA ∧ sample p (g (g (g w))) = letterB := by
    dsimp only [start,pulses,port]
    rw [inputTick,inputTick,inputTick,observed,observed,twoSigns.1,twoSigns.2]
    exact ⟨rfl,rfl⟩

end CNNA.Geometry
