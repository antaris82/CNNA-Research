import Phase3_0254.CR53d36368OrbitShift
import Phase3_0254.CR53d36368PhasePackets

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.OrbitShift CNNA.LoopCharacters

open CNNA.PhasePackets

namespace CNNA.ScalarMirror

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "bar" => r173RotationInv
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "a" => cl104A b
local notation "r" => (a*a)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "T" => translate p c b t weak

inductive Acts (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool) :
    V p → V p → Prop where
    | zero : Acts p c b t weak (Z p) (Z p)
    | mode (i j : TreeN) (w : C) : Acts p c b t weak
        (translate p c b t weak i j w) (translate p c b t weak i j (bar w))
    | add {x y u v : V p} : Acts p c b t weak x y → Acts p c b t weak u v →
        Acts p c b t weak (A p x u) (A p y v)
    | scale (k : K) {x y : V p} : Acts p c b t weak x y →
        Acts p c b t weak (S p k x) (S p k y)

local notation "R" => Acts p c b t weak

theorem mode_pair (ht : (𝟙+r)*t=𝟙)
    (i j k l : TreeN) (u v : C) :
    B p (T i j (bar u)) (T k l (bar v)) = B p (T i j u) (T k l v) := by
    rw [wandering p c b t weak ht,wandering p c b t weak ht]
    simp only [r173RotationInv,neg_mul_neg]

theorem mode_sum (ht : (𝟙+r)*t=𝟙)
    (i j : TreeN) (w : C) {x y : V p} (h : R x y) :
    B p (T i j (bar w)) y = B p (T i j w) x := by
    induction h with
    | zero => rw [omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]
    | mode k l v => exact mode_pair p c b t weak ht i j k l w v
    | add _ _ h₁ h₂ =>
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,h₁,h₂]
    | scale _ _ ih =>
        rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,ih]

theorem sum_pair (ht : (𝟙+r)*t=𝟙)
    {x y u v : V p} (h : R x y) (g : R u v) : B p y v = B p x u := by
    induction h with
    | zero => rw [omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_left]
    | mode i j w => exact mode_sum p c b t weak ht i j w g
    | add _ _ h₁ h₂ =>
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,h₁,h₂]
    | scale _ _ ih =>
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,ih]

theorem single_valued (ht : (𝟙+r)*t=𝟙)
    {x y z : V p} (h : R x y) (g : R x z) : y = z := by
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    have hu {u v : V p} (hh : R x u) (gg : R x v) := sum_pair p c b t weak ht hh gg
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,hu h h,hu h g,hu g h,hu g g,
        add_neg_cancel]

theorem forward (ht : (𝟙+r)*t=𝟙) {x y : V p} (h : R x y) :
    R (F x) (F y) := by
    induction h with
    | zero => rw [MemoryLaw.linear_zero]; exact .zero
    | mode i j w =>
        rw [translation p c b t weak ht,translation p c b t weak ht]
        exact .mode _ _ _
    | add _ _ h₁ h₂ =>
        rw [MemoryLaw.linear_add,MemoryLaw.linear_add]
        exact .add h₁ h₂
    | scale k _ ih =>
        rw [MemoryLaw.linear_scale,MemoryLaw.linear_scale]
        exact .scale k ih

theorem backward (ht : (𝟙+r)*t=𝟙) {x y : V p} (h : R x y) :
    R (G x) (G y) := by
    induction h with
    | zero =>
        have hz := (MemoryLaw.reversible p c b t ht weak (Z p)).1
        rw [MemoryLaw.linear_zero] at hz
        rw [hz]
        exact .zero
    | mode i j w => exact .mode i (s j) w
    | add _ _ h₁ h₂ =>
        rw [backwards_add p c b t weak ht,backwards_add p c b t weak ht]
        exact .add h₁ h₂
    | scale k _ ih =>
        rw [backwards_scale p c b t weak ht,backwards_scale p c b t weak ht]
        exact .scale k ih

def coupled (x y : Space p) := R x.1 y.1 ∧ R x.2 y.2

inductive Scalar (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool) :
    (Space p → Space p) → Prop where
    | ident : Scalar p c b t weak (fun x => x)
    | add {f g} : Scalar p c b t weak f → Scalar p c b t weak g →
        Scalar p c b t weak (fun x => plus p (f x) (g x))
    | scale (z : C) {f} : Scalar p c b t weak f →
        Scalar p c b t weak (fun x => mulC p z (f x))
    | forth {f} : Scalar p c b t weak f →
        Scalar p c b t weak (fun x => step p c b t weak (f x))
    | back {f} : Scalar p c b t weak f →
        Scalar p c b t weak (fun x => (MemoryLaw.inverse p c b t weak (f x).1,
            MemoryLaw.inverse p c b t weak (f x).2))

local notation "H" => coupled p c b t weak
local notation "L" => Scalar p c b t weak

theorem commute (ht : (𝟙+r)*t=𝟙) {f : Space p → Space p} (hf : L f)
    {x y : Space p} (h : H x y) : H (f x) (f y) := by
    induction hf with
    | ident => exact h
    | add _ _ h₁ h₂ => exact ⟨.add h₁.1 h₂.1,.add h₁.2 h₂.2⟩
    | scale z _ ih =>
        exact ⟨.add (.scale z.1 ih.1) (.scale (-z.2) ih.2),.add (.scale z.2 ih.1) (.scale z.1 ih.2)⟩
    | forth _ ih => exact ⟨forward p c b t weak ht ih.1,forward p c b t weak ht ih.2⟩
    | back _ ih => exact ⟨backward p c b t weak ht ih.1,backward p c b t weak ht ih.2⟩

theorem reflected (z : C) (d : Bool) (n : TreeN) :
    phase z (circular (!d)) n = mirror (phase z (circular d) n) := by
    induction n with
    | nil =>
        cases d <;> simp only [phase,circular,mirror,r173RotationInv,Bool.not_false,Bool.not_true,
            Bool.false_eq_true,ite_true,ite_false,neg_neg,neg_zero]
    | cons h n ih =>
        rw [phase,phase,ih]
        simp only [times,mirror,r173RotationInv,neg_add,mul_neg,neg_neg]

local notation "E" => fun z d => packet p c z (circular d)

theorem twins (z : C) (d : Bool) (j n : TreeN) :
    H ((E) z d j n) ((E) z (!d) j n) := by
    induction n generalizing j with
    | nil => exact ⟨.zero,.zero⟩
    | cons h n ih =>
        dsimp only [packet]
        rw [reflected]
        exact ⟨.add (.mode j o _) (ih (s j)).1,.add (.mode j o _) (ih (s j)).2⟩

theorem equal_mass (ht : (𝟙+r)*t=𝟙) {f : Space p → Space p} (hf : L f)
    (z : C) (d : Bool) (j n : TreeN) :
    mass p (f ((E) z (!d) j n)) = mass p (f ((E) z d j n)) := by
    have h := commute p c b t weak ht hf (twins p c b t weak z d j n)
    unfold mass
    rw [sum_pair p c b t weak ht h.1 h.1,sum_pair p c b t weak ht h.2 h.2]

local notation "Cv" => OmegaHaarCompletionConverges
local notation "D" => r73HaarSqDist

theorem zero_limit (ht : (𝟙+r)*t=𝟙) {x y : TreeN → V p}
    (h : ∀ i, R (x i) (y i)) (hx : Cv p x (Z p)) : Cv p y (Z p) := by
    apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro k
    obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hx k
    refine ⟨i,fun m hm => ?_⟩
    have hh : D p (Z p) (y m) = D p (Z p) (x m) := by
        unfold r73HaarSqDist
        simp only [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_left,
            omegaHaarCompletion_pair_zero_right,sum_pair p c b t weak ht (h m) (h m)]
    rw [hh]
    exact hi m hm

def Strong (f : Space p → Space p) :=
    ∃ g : TreeN → Space p → Space p, (∀ i, L (g i)) ∧ ∀ x,
        Cv p (fun i => (g i x).1) (f x).1 ∧ Cv p (fun i => (g i x).2) (f x).2

theorem no_selection (ht : (𝟙+r)*t=𝟙) {f : Space p → Space p}
    (hf : Strong p c b t weak f) (z : C) (d : Bool) (j n : TreeN) :
    f ((E) z d j n) = (Z p,Z p) → f ((E) z (!d) j n) = (Z p,Z p) := by
    intro hz
    obtain ⟨g,hg,hc⟩ := hf
    have hx := hc ((E) z d j n)
    rw [hz] at hx
    have hy := hc ((E) z (!d) j n)
    have h i := commute p c b t weak ht (hg i) (twins p c b t weak z d j n)
    apply Prod.ext
    · exact omegaHaarCompletion_limit_unique p _ _ _ hy.1
        (zero_limit p c b t weak ht (fun i => (h i).1) hx.1)
    · exact omegaHaarCompletion_limit_unique p _ _ _ hy.2
        (zero_limit p c b t weak ht (fun i => (h i).2) hx.2)

end CNNA.ScalarMirror
