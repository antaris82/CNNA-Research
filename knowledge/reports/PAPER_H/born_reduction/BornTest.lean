import BornCriterion

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
open CNNA.JointReduction CNNA.EarlyInlet CNNA.ReducedDecision CNNA.NativeEuler
namespace CNNA.BornTest

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "W" => omegaHaarCompletion_energy
local notation "D" => r173RotationNorm
local notation "H" => c109Half
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 550000

structure Term where
    τ : Q
    coeff : F
    surv : F
    pos : 𝟘 < τ
    exp : ExpNeg (ofQ sixteenQ * ofQ τ) surv

def stair : List Term → Q → F
    | [],_ => 𝟘
    | a::r,t => (if t < a.τ then a.coeff else 𝟘) + stair r t

def integral (t w : F) : List Term → F
    | [] => 𝟘
    | a::r => (w+(𝟙 + -a.surv)*t*H)*a.coeff + integral t w r

def timeQ (b j : TreeN) : Q := natCast j * EulerCut.mesh b

theorem before (b j : TreeN) (τ : Q) : timeQ b j < τ ↔ j <ₚ EulerCut.cut τ b := by
    rw [EulerCut.before]
    exact ⟨fun h => ofQ_lt_ofQ h,fun h => lt_of_ofQ_lt h⟩

def samples (f : Q → F) (b : TreeN) (v : State) (d : Bool) : TreeN → F
    | [] => 𝟘
    | _::n => weight d (pulse b (rotor b) v n) * f (timeQ b n) + samples f b v d n

theorem samples_eq (f : F → F) (b : TreeN) (v : State) (d : Bool) (n : TreeN) :
        samples (fun q => f (ofQ q)) b v d n = sample f b (rotor b) v d n := by
    induction n with
    | nil => rfl
    | cons j n ih =>
        cases j
        rw [samples,sample,ih]
        rfl

theorem last_sample (f : Q → F) (b : TreeN) (v : State) (d : Bool) (n : TreeN) :
        samples f b v d (s n) = weight d (pulse b (rotor b) v n)*f (timeQ b n)+samples f b v d n := rfl

theorem front (a : Term) (r : List Term) (b : TreeN) (v : State) (d : Bool)
        (n : TreeN) (hn : n ≤ₚ EulerCut.cut a.τ b) :
        samples (stair (a::r)) b v d n =
            book (weight d) b (rotor b) v n * a.coeff + samples (stair r) b v d n := by
    induction n with
    | nil =>
        change (𝟘 : F) = 𝟘*a.coeff+𝟘
        rw [zero_mul,zero_add]
    | cons j n ih =>
        cases j
        have h := (before b n a.τ).mpr (TreeN.lt_of_succ_le hn)
        have h1 := ih (TreeN.le_trans (TreeN.le_succ n) hn)
        have hs : book (weight d) b (rotor b) v (s n) = weight d (pulse b (rotor b) v n) +
            book (weight d) b (rotor b) v n := rfl
        change samples (stair (a::r)) b v d (s n) =
            book (weight d) b (rotor b) v (s n) * a.coeff + samples (stair r) b v d (s n)
        rw [last_sample,stair,ite_eq_left h,h1,last_sample,hs,left_distrib,right_distrib,add_add_add_comm]

theorem split_stair (a : Term) (r : List Term) (b : TreeN) (v : State) (d : Bool)
        (n : TreeN) (hn : EulerCut.cut a.τ b ≤ₚ n) :
        samples (stair (a::r)) b v d n =
            book (weight d) b (rotor b) v (EulerCut.cut a.τ b) * a.coeff + samples (stair r) b v d n := by
    obtain ⟨j,hj⟩ := TreeN.exists_of_le hn
    rw [hj]
    clear hj hn n
    induction j with
    | nil =>
        change samples (stair (a::r)) b v d (EulerCut.cut a.τ b+o) =
            book (weight d) b (rotor b) v (EulerCut.cut a.τ b)*a.coeff +
            samples (stair r) b v d (EulerCut.cut a.τ b+o)
        rw [TreeN.add_zero]
        exact front a r b v d _ (TreeN.le_refl _)
    | cons l j ih =>
        cases l
        let k := EulerCut.cut a.τ b
        have h : ¬ timeQ b (k+j) < a.τ := by
            intro hh
            have hh' := (before b (k+j) a.τ).mp hh
            exact TreeN.lt_irrefl k (TreeN.lt_of_le_of_lt (TreeN.le_add_right k j) hh')
        change samples (stair (a::r)) b v d (k+s j) =
            book (weight d) b (rotor b) v k * a.coeff + samples (stair r) b v d (k+s j)
        change samples (stair (a::r)) b v d (k+j) = _ at ih
        rw [TreeN.add_succ,last_sample,stair,ite_eq_right h,zero_add,ih,last_sample,add_left_comm]

def Covers (n : TreeN → TreeN) : Prop :=
    ∀ τ : Q, 𝟘 < τ → ∃ m : TreeN, ∀ b, m ≤ₚ b → EulerCut.cut τ b ≤ₚ n b

theorem expanding : Covers (fun b => EulerCut.cut (natCast b) b) := by
    intro τ _
    exact ⟨archBound τ,fun b hb => EulerCut.cut_mono
        (TOField.le_trans (TOField.le_archBound τ) (TOField.natCast_le hb)) b⟩


theorem samples_empty (b : TreeN) (v : State) (d : Bool) (n : TreeN) :
        samples (stair []) b v d n = 𝟘 := by
    induction n with
    | nil => rfl
    | cons j n ih =>
        rw [samples,stair,mul_zero,zero_add,ih]

theorem samples_le (b : TreeN) (v : State) (d : Bool) (n : TreeN) (k : TreeN)
        (f g : Q → F) (h : ∀ q, 𝟘 ≤ q → f q ≤ g q + E k) :
        samples f b v d n ≤ samples g b v d n + book (weight d) b (rotor b) v n * E k := by
    induction n with
    | nil =>
        change (𝟘 : F) ≤ 𝟘 + 𝟘 * E k
        rw [zero_mul,zero_add]
        exact TreeR.le_refl _
    | cons j n ih =>
        cases j
        have h1 := TreeR.mul_le_mul_of_nonneg_left (positive_weight d (pulse b (rotor b) v n))
            (h (timeQ b n) (TOField.mul_nonneg (TOField.natCast_nonneg _)
                (TOField.le_of_lt (EulerCut.mesh_pos _))))
        have h2 := TreeR.add_le_add h1 ih
        rw [left_distrib,add_add_add_comm,← right_distrib] at h2
        exact h2

variable (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex)
    (L : TreeN → TreeN) (c : TreeN → SixArm.Site) (d : Bool) (n : TreeN → TreeN)

def stream (b : TreeN) : State :=
    SixArm.read p (c b) (cut p (c b) x (e b) (L b))

def observed (f : Q → F) (b : TreeN) : F :=
    samples f b (stream p x e L c b) d (n b)

theorem stair_limit (he : Exhausts e) (hL : Deep L) (hn : Covers n) (t w : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w) (r : List Term) :
        ConvergesTo (observed p x e L c d n (stair r)) (integral t w r) := by
    induction r with
    | nil =>
        have h : observed p x e L c d n (stair []) = (fun _ => 𝟘) :=
            funext (fun b => samples_empty _ _ _ _)
        rw [h,integral]
        exact omegaRealConverges_constant _
    | cons a r ih =>
        have h1 := BornCriterion.cumulative p x e he L hL c d t w ht hw a.τ a.pos a.surv a.exp
        have h2 := TreeR.converges_add
            (TreeR.converges_mul h1 (omegaRealConverges_constant a.coeff)) ih
        obtain ⟨m,hm⟩ := hn a.τ a.pos
        intro k
        obtain ⟨j,hj⟩ := h2 k
        refine ⟨TreeN.maxN m j,?_⟩
        intro b hb
        have hu := hj b (TreeN.le_of_maxN_le_right hb)
        have h3 : observed p x e L c d n (stair (a::r)) b =
                BornClock.observation p x e L c d (EulerCut.cut a.τ) b * a.coeff +
                observed p x e L c d n (stair r) b := by
            unfold observed BornClock.observation
            rw [split_stair a r _ _ _ _ (hm b (TreeN.le_of_maxN_le_left hb)),
                SixArm.score_eq p (c b) b _ (rotor_unit b)]
            rfl
        rw [h3]
        exact hu

theorem uniform_bound (k : TreeN) (f g : Q → F) (h : ∀ q, 𝟘 ≤ q → f q ≤ g q + E k) (b : TreeN) :
        observed p x e L c d n f b ≤ observed p x e L c d n g b + W p x * E k := by
    have h1 := TreeR.le_trans
        (score_bound p (c b) b _ (rotor_unit b) (cut p (c b) x (e b) (L b)) (n b) d)
        (JointReduction.contract _ _ _ _ _)
    rw [SixArm.score_eq p (c b) b _ (rotor_unit b)] at h1
    have hp : 𝟘 ≤ E k := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (eps_nonneg _)
    have h2 := TreeR.mul_le_mul_of_nonneg_left hp h1
    rw [mul_comm,mul_comm (E k)] at h2
    exact TreeR.le_trans (samples_le b _ d (n b) k f g h) (TreeR.add_le_add_left _ h2)


def Stieltjes (t w : F) (f : F → F) (z : F) : Prop :=
    ∀ k, ∃ r : List Term,
        (∀ q : Q, 𝟘 ≤ q → Near k (f (ofQ q)) (stair r q)) ∧ Near k (integral t w r) z

private theorem combine {x y z : F} {k : TreeN} (h : x ≤ y+E (s k)) (g : y ≤ z+E (s k)) :
        x ≤ z+E k := by
    have hh := TreeR.le_trans h (TreeR.add_le_add_right _ g)
    rw [add_assoc,half] at hh
    exact hh

theorem test_limit (he : Exhausts e) (hL : Deep L) (hn : Covers n) (t w : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w)
        (f : F → F) (z : F) (hf : Stieltjes t w f z) :
        ConvergesTo (fun b => sample f b (rotor b) (stream p x e L c b) d (n b)) z := by
    intro k
    obtain ⟨j,hj⟩ := dyadic (W p x) (s k)
    let l := TreeN.maxN j (s (s k))
    obtain ⟨r,hr,hz⟩ := hf l
    have he1 : E l ≤ E j := ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_left _ _))
    have he2 : E l ≤ E (s (s k)) := ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_right _ _))
    have h1 := TreeR.le_trans hz.1 (TreeR.add_le_add_left _ he2)
    have h2 := TreeR.le_trans hz.2 (TreeR.add_le_add_left _ he2)
    have h3 := TreeR.le_trans
        (TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p x) he1) hj
    obtain ⟨m,hm⟩ := stair_limit p x e L c d n he hL hn t w ht hw r (s (s k))
    refine ⟨m,?_⟩
    intro b hb
    have ha := hm b hb
    let g := fun q => f (ofQ q)
    have h4 := uniform_bound p x e L c d n l g (stair r) (fun q hq => (hr q hq).1) b
    have h5 := uniform_bound p x e L c d n l (stair r) g (fun q hq => (hr q hq).2) b
    have h6 := TreeR.le_trans h4 (TreeR.add_le_add_left _ h3)
    have h7 := TreeR.le_trans h5 (TreeR.add_le_add_left _ h3)
    dsimp only
    rw [← samples_eq]
    exact ⟨combine h6 (combine ha.1 h1),combine (combine h2 ha.2) h7⟩

theorem value_unique (he : Exhausts e) (hL : Deep L) (t w : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w)
        (f : F → F) (z y : F) (hz : Stieltjes t w f z) (hy : Stieltjes t w f y) :
        z = y :=
    TreeR.limit_unique
        (test_limit p x e L c d _ he hL expanding t w ht hw f z hz)
        (test_limit p x e L c d _ he hL expanding t w ht hw f y hy)

end CNNA.BornTest
