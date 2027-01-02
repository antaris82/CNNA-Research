import Wave
import Phase3_0171.GenesisJointGateLaws
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.Wave.RegisterCheck
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference

/-! Layers of Ω serve as register values, places inside a layer as positions of one excitation. -/
variable (p : N) (z : TreeZ) (b : TreeN)
def height : TreeN → TreeZ
    | [] => z
    | _::n => height n + TreeZ.oneZ
def region (j : TreeN) : OmegaHaarAnchorIndex := ⟨OmegaNode.spine (height z j),b⟩
def e (j n : TreeN) : H p := p3jdDefectVector p (height z j) b n
theorem inner (j n : TreeN) : P p (region z b j) (e p z b j n) = e p z b j n :=
    p3jd_parent_fixes p (height z j) b n
theorem dark (j n : TreeN) : P p (region z b (s j)) (e p z b j n) = omegaHaarCompletion_zero p :=
    p3jd_forward_child_dark p (height z j) b n
theorem outward (j : TreeN) {x : H p} (h : P p (region z b (s j)) x = x) : P p (region z b j) x = x := by
    rw [← h]
    exact omegaHaarCompletion_reminimize_nested_up p _ _
      (p3gp_anchor_le (OmegaNode.spine (height z j)) b o (TreeN.zero_lt_succ _)) x
def above (j : TreeN) : TreeN → TreeN
    | [] => s j
    | _::m => s (above j m)
theorem reach (j m : TreeN) {x : H p} (h : P p (region z b (above j m)) x = x) :
    P p (region z b (s j)) x = x := by
    induction m with
    | nil => exact h
    | cons i m ih => exact ih (outward p z b _ h)
theorem cross (j m n l : TreeN) : B p (e p z b j n) (e p z b (above j m) l) = 𝟘 := by
    rw [← reach p z b j m (inner p z b (above j m) l),← omegaHaarCompletion_reminimize_selfAdjoint,
      dark,omegaHaarCompletion_pair_zero_left]

/-- Two binary records: idle, A only, B only, both. -/
inductive Mark where
    | idle | onlyA | onlyB | both
    deriving DecidableEq
open Mark
def rank : Mark → TreeN
    | idle => o
    | onlyA => s o
    | onlyB => s (s o)
    | both => s (s (s o))
def w (r : Mark) (n : TreeN) : H p := e p z b (rank r) n
theorem unit (r : Mark) (n : TreeN) : B p (w p z b r n) (w p z b r n) = 𝟙 := p3jd_defect_unit p _ b n
theorem places (r : Mark) {n m : TreeN} (h : n ≠ m) : B p (w p z b r n) (w p z b r m) = 𝟘 :=
    p3jd_defect_orthogonal p _ b n m h
theorem marks {r q : Mark} (h : r ≠ q) (n m : TreeN) : B p (w p z b r n) (w p z b q m) = 𝟘 := by
    have up (j l n m : TreeN) : B p (e p z b (above j l) m) (e p z b j n) = 𝟘 :=
      (omegaHaarCompletion_pair_comm p _ _).trans (cross p z b j l n m)
    unfold w
    cases r <;> cases q
    · exact absurd rfl h
    · exact cross p z b o o n m
    · exact cross p z b o (s o) n m
    · exact cross p z b o (s (s o)) n m
    · exact up o o m n
    · exact absurd rfl h
    · exact cross p z b (s o) o n m
    · exact cross p z b (s o) (s o) n m
    · exact up o (s o) m n
    · exact up (s o) o m n
    · exact absurd rfl h
    · exact cross p z b (s (s o)) o n m
    · exact up o (s (s o)) m n
    · exact up (s o) (s o) m n
    · exact up (s (s o)) o m n
    · exact absurd rfl h

/-- One fixed linear reflection: exchange two register values at one position. -/
def flip (r q : Mark) (n : TreeN) (x : H p) := ffJointSwap p (D p (w p z b r n) (w p z b q n)) x
theorem flipPair {r q : Mark} (h : r ≠ q) (n : TreeN) (x y : H p) :
    B p (flip p z b r q n x) (flip p z b r q n y) = B p x y := by
    apply ff_joint_swap_pair
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_left,unit,unit,marks p z b h,marks p z b (Ne.symm h),
      neg_zero,add_zero,zero_add,neg_neg]
theorem flipSelf (r q : Mark) (n : TreeN) (x y : H p) :
    B p x (flip p z b r q n y) = B p (flip p z b r q n x) y := ff_joint_swap_selfAdjoint p _ x y
theorem flipOn {r q : Mark} (h : r ≠ q) (n : TreeN) :
    flip p z b r q n (w p z b r n) = w p z b q n :=
    ff_joint_swap_left p _ _ (unit p z b r n) (marks p z b (Ne.symm h) n n)
theorem flipBack {r q : Mark} (h : r ≠ q) (n : TreeN) :
    flip p z b r q n (w p z b q n) = w p z b r n := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [← flipOn p z b h n,flipSelf,flipPair p z b h]
theorem flipPass {r q u : Mark} {n m : TreeN} (e : u ≠ r ∨ m ≠ n) (f : u ≠ q ∨ m ≠ n) :
    flip p z b r q n (w p z b u m) = w p z b u m := by
    have g {v : Mark} (i : u ≠ v ∨ m ≠ n) : B p (w p z b v n) (w p z b u m) = 𝟘 := by
        by_cases j : u = v
        · subst v
          exact places p z b u (Ne.symm (i.resolve_left (fun k => k rfl)))
        · exact marks p z b (Ne.symm j) n m
    exact ff_joint_swap_pass p _ _ _ (g e) (g f)

/-! Each record responds to the position of the excitation, whatever the other record says. -/
def writeA (i : TreeN) (x : H p) := flip p z b idle onlyA i (flip p z b onlyB both i x)
def writeB (j : TreeN) (x : H p) := flip p z b idle onlyB j (flip p z b onlyA both j x)
def write (i j : TreeN) (x : H p) := writeB p z b j (writeA p z b i x)
theorem writePair (i j : TreeN) (x y : H p) :
    B p (write p z b i j x) (write p z b i j y) = B p x y := by
    unfold write writeB writeA
    rw [flipPair p z b (by decide),flipPair p z b (by decide),flipPair p z b (by decide),
      flipPair p z b (by decide)]
def Ready (x : H p) := ∀ r n, r ≠ idle → B p (w p z b r n) x = 𝟘

theorem pull (i j : TreeN) (x y : H p) : B p y (write p z b i j x) =
    B p (flip p z b onlyB both i (flip p z b idle onlyA i
      (flip p z b onlyA both j (flip p z b idle onlyB j y)))) x := by
    unfold write writeB writeA
    rw [flipSelf,flipSelf,flipSelf,flipSelf]
/-- No state of the excitation, at any positions, leaves a double record. -/
theorem neverBoth {i j : TreeN} (h : i ≠ j) {x : H p} (c : Ready p z b x) (n : TreeN) :
    B p (w p z b both n) (write p z b i j x) = 𝟘 := by
    rw [pull,flipPass p z b (r := idle) (q := onlyB) (.inl (by decide)) (.inl (by decide))]
    by_cases u : n = j
    · subst n
      rw [flipBack p z b (by decide),flipPass p z b (.inr (Ne.symm h)) (.inr (Ne.symm h)),
        flipPass p z b (.inl (by decide)) (.inl (by decide))]
      exact c _ _ (by decide)
    rw [flipPass p z b (.inr u) (.inr u),
      flipPass p z b (r := idle) (q := onlyA) (.inl (by decide)) (.inl (by decide))]
    by_cases v : n = i
    · subst n
      rw [flipBack p z b (by decide)]
      exact c _ _ (by decide)
    · rw [flipPass p z b (.inr v) (.inr v)]
      exact c _ _ (by decide)
/-- The record A carries exactly the incident amplitude at its own position, and likewise B. -/
theorem readA {i j : TreeN} (h : i ≠ j) (x : H p) :
    B p (w p z b onlyA i) (write p z b i j x) = B p (w p z b idle i) x := by
    rw [pull,flipPass p z b (r := idle) (q := onlyB) (.inl (by decide)) (.inl (by decide)),
      flipPass p z b (.inr h) (.inr h),flipBack p z b (by decide),
      flipPass p z b (.inl (by decide)) (.inl (by decide))]
theorem readB {i j : TreeN} (h : i ≠ j) (x : H p) :
    B p (w p z b onlyB j) (write p z b i j x) = B p (w p z b idle j) x := by
    rw [pull,flipBack p z b (by decide),flipPass p z b (.inl (by decide)) (.inl (by decide)),
      flipPass p z b (.inr (Ne.symm h)) (.inr (Ne.symm h)),
      flipPass p z b (.inl (by decide)) (.inl (by decide))]
/-- The double record exists and is reached when an excitation visits both positions. -/
theorem revisit {i j : TreeN} (h : i ≠ j) :
    write p z b i j (w p z b idle i) = w p z b onlyA i ∧
    write p z b i j (w p z b onlyA j) = w p z b both j := by
    unfold write writeB writeA
    constructor
    · rw [flipPass p z b (.inl (by decide)) (.inl (by decide)),flipOn p z b (by decide),
        flipPass p z b (.inr h) (.inr h),flipPass p z b (.inr h) (.inr h)]
    · rw [flipPass p z b (.inl (by decide)) (.inl (by decide)),
        flipPass p z b (.inr (Ne.symm h)) (.inr (Ne.symm h)),flipOn p z b (by decide),
        flipPass p z b (.inl (by decide)) (.inl (by decide))]
/-- Linear evolution: what neither arm alone can do, their superposition cannot do. -/
theorem arms {T Q : H p → H p} (t : ∀ x y, T (omegaHaarCompletion_add p x y) = omegaHaarCompletion_add p (T x) (T y))
      (q : ∀ x y, Q (omegaHaarCompletion_add p x y) = omegaHaarCompletion_add p (Q x) (Q y))
      {x y : H p} (n : TreeN) (a : Q (UnaryPath.iterate T n x) = omegaHaarCompletion_zero p)
      (c : Q (UnaryPath.iterate T n y) = omegaHaarCompletion_zero p) :
    Q (UnaryPath.iterate T n (omegaHaarCompletion_add p x y)) = omegaHaarCompletion_zero p := by
    have e : UnaryPath.iterate T n (omegaHaarCompletion_add p x y) =
        omegaHaarCompletion_add p (UnaryPath.iterate T n x) (UnaryPath.iterate T n y) := by
        clear a c
        induction n with
        | nil => rfl
        | cons i n ih =>
            cases i
            change T (UnaryPath.iterate T n _) = omegaHaarCompletion_add p (T _) (T _)
            rw [ih,t]
    rw [e,q,a,c,omegaHaarCompletion_add_zero]
end CNNA.Wave.RegisterCheck
