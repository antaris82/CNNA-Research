import Phase3_0264.ContactTreeN
import Phase3_0173.GenesisLateralCaptureLaws

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit denominator recip recip_spec)
namespace CNNA.Powered
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "M" => r173RotationMul
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit

inductive Arm where
    | light | heat | vac | line | atom | cell
    deriving DecidableEq
open Arm
abbrev Channel := Bool × Arm
def width : TreeN := s (s (s (s (s (s (s (s (s (s (o))))))))))
def pin : Channel → Child (r248Arity width)
    | (false, light) => ⟨o, TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)))))))))))⟩
    | (false, heat) => ⟨s (o), TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))))))))))⟩
    | (false, vac) => ⟨s (s (o)), TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)))))))))⟩
    | (false, line) => ⟨s (s (s (o))), TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))))))))⟩
    | (false, atom) => ⟨s (s (s (s (o)))), TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)))))))⟩
    | (false, cell) => ⟨s (s (s (s (s (o))))), TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))))))⟩
    | (true, light) => ⟨s (s (s (s (s (s (o)))))), TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)))))⟩
    | (true, heat) => ⟨s (s (s (s (s (s (s (o))))))), TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))))⟩
    | (true, vac) => ⟨s (s (s (s (s (s (s (s (o)))))))), TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)))⟩
    | (true, line) => ⟨s (s (s (s (s (s (s (s (s (o))))))))), TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))⟩
    | (true, atom) => ⟨s (s (s (s (s (s (s (s (s (s (o)))))))))), TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)⟩
    | (true, cell) => ⟨s (s (s (s (s (s (s (s (s (s (s (o))))))))))), TreeN.lt_succ_self _⟩
theorem distinct {i j : Channel} (h : i ≠ j) : pin i ≠ pin j := by
    rintro e
    have q := congrArg Child.idx e
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> first | exact h rfl | cases q

def pipe (i j : Channel) (h : i ≠ j) : FFLateralSite :=
    ⟨TreeZ.zeroZ,s o,by decide,[],width,pin j,pin i,fun e => distinct h (Child.ext e.symm)⟩

variable (p : N)
def basis (i : Channel) (n : TreeN) :=
    ffBufferMode p (.side TreeZ.zeroZ (s o) (by decide) []) width (ffBufferWord width (pin i) n)
def val (i : Channel) (n : TreeN) (x : H p) := B p (basis p i n) x
theorem gram (i : Channel) : ffCycleGram p (basis p i) :=
    ff_buffer_arm_gram p (.side TreeZ.zeroZ (s o) (by decide) []) width (pin i)
theorem orth {i j : Channel} (h : i ≠ j) (m n : TreeN) :
    B p (basis p i m) (basis p j n) = 𝟘 :=
    ff_buffer_arms_orthogonal p (.side TreeZ.zeroZ (s o) (by decide) []) width
        (pin i) (pin j) (distinct h) m n

variable {i j : Channel}
def shift (h : i ≠ j) := L p (pipe i j h) false
theorem off (h : i ≠ j) {l : Channel} (f : l ≠ i) (g : l ≠ j) (n : TreeN) (x : H p) :
    val p l n (shift p h x) = val p l n x := by
    have r : shift p h (basis p l n) = basis p l n := by
        apply ff_lateral_limit_off_bank
        intro m
        exact ⟨orth p (Ne.symm g) m n,orth p (Ne.symm f) m n⟩
    unfold val
    conv => lhs; arg 2; rw [← r]
    exact ff_lateral_limit_pair p (pipe i j h) false _ _
theorem flow (h : i ≠ j) (x : H p) (n : TreeN) :
    val p i n (shift p h x) = val p i (s n) x ∧
    val p j o (shift p h x) = val p i o x ∧
    val p j (s n) (shift p h x) = val p j n x := by
    have f (v w : H p) (e : shift p h v = w) : B p w (shift p h x) = B p v x := by
        rw [← e]
        exact ff_lateral_limit_pair p (pipe i j h) false _ _
    have a := ff_lateral_limit_arrows p (pipe i j h) n
    exact ⟨f _ _ a.2.2.1,f _ _ a.1,f _ _ a.2.1⟩

def spin (i j : Channel) (t : F) :=
    r174AmbientRotation p (basis p i o) (basis p j o) (turn t)
theorem frame (h : i ≠ j) : r170OrthonormalFrame p (basis p i o) (basis p j o) :=
    ⟨(gram p i).1 _,(gram p j).1 _,orth p (Ne.symm h) _ _⟩
theorem readSpin (h : i ≠ j) (t : F) (x : H p) :
    (val p i o (spin p i j t x),val p j o (spin p i j t x)) =
    M (turn t) (val p i o x,val p j o x) := by
    unfold val
    rw [omegaHaarCompletion_pair_comm p (basis p i o),omegaHaarCompletion_pair_comm p (basis p j o),
        omegaHaarCompletion_pair_comm p (basis p i o) x,omegaHaarCompletion_pair_comm p (basis p j o) x]
    exact r174AmbientRotation_coord p _ _ _ (frame p h) _
theorem fixed (h : i ≠ j) (t : F) (l : Channel) (n : TreeN) (x : H p)
        (f : B p (basis p l n) (basis p i o) = 𝟘) (g : B p (basis p l n) (basis p j o) = 𝟘) :
    val p l n (spin p i j t x) = val p l n x := by
    have e := r174AmbientRotation_pair p _ _ (basis p l n) x (frame p h) _ (turn_unit t)
    rwa [r174AmbientRotation_fixed_of_orthogonal p _ _ _ _ f g] at e
theorem outside (h : i ≠ j) {l : Channel} (f : l ≠ i) (g : l ≠ j) (n : TreeN) (t : F) (x : H p) :
    val p l n (spin p i j t x) = val p l n x :=
    fixed p h t l n x (orth p f _ _) (orth p g _ _)
theorem older (h : i ≠ j) (l : Channel) (n : TreeN) (t : F) (x : H p) :
    val p l (s n) (spin p i j t x) = val p l (s n) x := by
    have f (k : Channel) : B p (basis p l (s n)) (basis p k o) = 𝟘 := by
        by_cases e : l = k
        · subst k
          exact (gram p l).2 _ _ (by intro a; cases a)
        exact orth p e _ _
    exact fixed p h t l (s n) x (f i) (f j)

theorem photo (a : Bool) : (a,light) ≠ (a,heat) := by intro e; cases e
theorem output (a : Bool) : (a,vac) ≠ (a,line) := by intro e; cases e
theorem tap (a : Bool) : (a,cell) ≠ (a,line) := by intro e; cases e
theorem capture (a : Bool) : (a,heat) ≠ (a,atom) := by intro e; cases e

def single (a : Bool) (x : H p) :=
    spin p (a,heat) (a,atom) 𝟙
        (spin p (a,cell) (a,line) (val p (a,atom) o x)
            (shift p (output a) (shift p (photo a) x)))
def step (x : H p) := single p true (single p false x)
def orbit (x : H p) (n : TreeN) := UnaryPath.iterate (step p) n x
theorem energyOne (a : Bool) (x : H p) :
    B p (single p a x) (single p a x) = B p x x := by
    unfold single spin shift
    rw [r174AmbientRotation_pair p _ _ _ _ (frame p (capture a)) _ (turn_unit _),
        r174AmbientRotation_pair p _ _ _ _ (frame p (tap a)) _ (turn_unit _),
        ff_lateral_limit_pair,ff_lateral_limit_pair]
theorem energy (x : H p) (n : TreeN) : B p (orbit p x n) (orbit p x n) = B p x x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p (step p (orbit p x n)) (step p (orbit p x n)) = _
        rw [step,energyOne,energyOne,ih]
theorem away {a b : Bool} (h : a ≠ b) (k : Arm) (n : TreeN) (x : H p) :
    val p (a,k) n (single p b x) = val p (a,k) n x := by
    have d (r : Arm) : (a,k) ≠ (b,r) := fun e => h (congrArg Prod.fst e)
    rw [single,outside p (capture b) (d _) (d _),outside p (tap b) (d _) (d _),
        off p (output b) (d _) (d _),off p (photo b) (d _) (d _)]
theorem injectOne (a : Bool) (x : H p) :
    (val p (a,heat) o (single p a x),val p (a,atom) o (single p a x)) =
    (-val p (a,atom) o x,val p (a,light) o x) := by
    rw [single,readSpin p (capture a),
        outside p (tap a) (by intro e; cases e) (by intro e; cases e),
        outside p (tap a) (by intro e; cases e) (by intro e; cases e),
        off p (output a) (by intro e; cases e) (by intro e; cases e),
        off p (output a) (by intro e; cases e) (by intro e; cases e),
        (flow p (photo a) x o).2.1,off p (photo a) (by intro e; cases e) (by intro e; cases e),
        turn_one]
    simp only [OmegaCellTreeN.quarter,r173RotationMul,zero_mul,one_mul,zero_add,add_zero]
theorem supplyOne (a : Bool) (x : H p) :
    (val p (a,cell) o (single p a x),val p (a,line) o (single p a x)) =
    M (turn (val p (a,atom) o x)) (val p (a,cell) o x,val p (a,vac) o x) := by
    rw [single,outside p (capture a) (by intro e; cases e) (by intro e; cases e),
        outside p (capture a) (by intro e; cases e) (by intro e; cases e),readSpin p (tap a),
        (flow p (output a) _ o).2.1,
        off p (output a) (by intro e; cases e) (by intro e; cases e),
        off p (photo a) (by intro e; cases e) (by intro e; cases e),
        off p (photo a) (by intro e; cases e) (by intro e; cases e)]
theorem incomingOne (a : Bool) (x : H p) (n : TreeN) :
    val p (a,light) n (single p a x) = val p (a,light) (s n) x ∧
    val p (a,vac) n (single p a x) = val p (a,vac) (s n) x := by
    constructor
    · rw [single,outside p (capture a) (by intro e; cases e) (by intro e; cases e),
          outside p (tap a) (by intro e; cases e) (by intro e; cases e),
          off p (output a) (by intro e; cases e) (by intro e; cases e),(flow p (photo a) _ n).1]
    · rw [single,outside p (capture a) (by intro e; cases e) (by intro e; cases e),
          outside p (tap a) (by intro e; cases e) (by intro e; cases e),
          (flow p (output a) _ n).1,off p (photo a) (by intro e; cases e) (by intro e; cases e)]
theorem outgoingOne (a : Bool) (x : H p) (n : TreeN) :
    val p (a,heat) (s n) (single p a x) = val p (a,heat) n x ∧
    val p (a,line) (s n) (single p a x) = val p (a,line) n x := by
    constructor
    · rw [single,older p (capture a),older p (tap a),
          off p (output a) (by intro e; cases e) (by intro e; cases e),(flow p (photo a) _ n).2.2]
    · rw [single,older p (capture a),older p (tap a),
          (flow p (output a) _ n).2.2,off p (photo a) (by intro e; cases e) (by intro e; cases e)]
theorem inject (a : Bool) (x : H p) :
    (val p (a,heat) o (step p x),val p (a,atom) o (step p x)) =
    (-val p (a,atom) o x,val p (a,light) o x) := by
    cases a
    · simp only [step,away p (a:=false) (b:=true) (by decide)]
      exact injectOne p false x
    · have h := injectOne p true (single p false x)
      simp only [away p (a:=true) (b:=false) (by decide)] at h
      exact h
theorem supply (a : Bool) (x : H p) :
    (val p (a,cell) o (step p x),val p (a,line) o (step p x)) =
    M (turn (val p (a,atom) o x)) (val p (a,cell) o x,val p (a,vac) o x) := by
    cases a
    · simp only [step,away p (a:=false) (b:=true) (by decide)]
      exact supplyOne p false x
    · have h := supplyOne p true (single p false x)
      simp only [away p (a:=true) (b:=false) (by decide)] at h
      exact h
theorem incoming (a : Bool) (x : H p) (n : TreeN) :
    val p (a,light) n (step p x) = val p (a,light) (s n) x ∧
    val p (a,vac) n (step p x) = val p (a,vac) (s n) x := by
    cases a
    · simp only [step,away p (a:=false) (b:=true) (by decide)]
      exact incomingOne p false x n
    · have h := incomingOne p true (single p false x) n
      simp only [away p (a:=true) (b:=false) (by decide)] at h
      exact h
theorem outgoing (a : Bool) (x : H p) (n : TreeN) :
    val p (a,heat) (s n) (step p x) = val p (a,heat) n x ∧
    val p (a,line) (s n) (step p x) = val p (a,line) n x := by
    cases a
    · simp only [step,away p (a:=false) (b:=true) (by decide)]
      exact outgoingOne p false x n
    · have h := outgoingOne p true (single p false x) n
      simp only [away p (a:=true) (b:=false) (by decide)] at h
      exact h

def inverse (m : F) : C := (recip m,m*recip m)
theorem leftInv (m : F) : M (inverse m) (𝟙,-m) = r173RotationOne := by
    have e := recip_spec m
    rw [denominator,right_distrib,one_mul] at e
    unfold inverse r173RotationMul
    dsimp only
    rw [mul_one,mul_neg,neg_neg,mul_one,mul_neg,mul_comm (recip m) m,add_neg_cancel,
        mul_comm (m*recip m) m,← mul_assoc,e]
    rfl
theorem numerator (m : F) : M (inverse m) (𝟙,m) = turn m := by
    unfold inverse r173RotationMul turn
    dsimp only
    rw [mul_one,mul_one,mul_comm (recip m) m,mul_comm (m*recip m) m,← mul_assoc,
        right_distrib,one_mul,neg_mul,right_distrib]
theorem midpoint (m : F) (z w : C) :
    M (𝟙,-m) w = M (𝟙,m) z ↔ w = M (turn m) z := by
    constructor
    · intro h
      have e := congrArg (M (inverse m)) h
      rw [← r173Rotation_mul_assoc,← r173Rotation_mul_assoc,leftInv,numerator,
          r173Rotation_mul_comm r173RotationOne,r173Rotation_mul_one] at e
      exact e
    · intro h
      have e : M (𝟙,-m) (inverse m) = r173RotationOne :=
          (r173Rotation_mul_comm _ _).trans (leftInv m)
      rw [h,← numerator,r173Rotation_mul_assoc,← r173Rotation_mul_assoc (𝟙,-m) (inverse m),
          e,r173Rotation_mul_comm r173RotationOne,r173Rotation_mul_one]
def Tangent (a b c d : F) : Prop :=
    ∀ x y : F, x*(a*x+b*y)+y*(c*x+d*y) = 𝟘
theorem skew {a b c d : F} (h : Tangent a b c d) :
    a = 𝟘 ∧ d = 𝟘 ∧ b = -c := by
    have e := h 𝟙 𝟘
    have f := h 𝟘 𝟙
    have g := h 𝟙 𝟙
    simp only [one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add] at e f g
    rw [e,f,zero_add,add_zero] at g
    exact ⟨e,f,add_eq_zero_iff_eq_neg g⟩
def sideMap (a b c d m : F) (z : C) : C :=
    (z.1+m*(a*z.1+b*z.2),z.2+m*(c*z.1+d*z.2))
theorem reduce {a b c d : F} (h : Tangent a b c d) (m : F) (z : C) :
    sideMap a b c d m z = M (𝟙,m*c) z := by
    obtain ⟨e,f,g⟩ := skew h
    simp only [sideMap,e,f,g,r173RotationMul,zero_mul,zero_add,add_zero,one_mul,
        neg_mul,mul_neg,mul_assoc]
    rw [add_comm z.2]
theorem uniqueLaw {a b c d : F} (h : Tangent a b c d) (m : F) (z w : C) :
    sideMap a b c d (-m) w = sideMap a b c d m z ↔ w = M (turn (m*c)) z := by
    rw [reduce h,reduce h,neg_mul,midpoint]
theorem rescale (m r : F) :
    denominator m * (M (turn m) (r,𝟘)).2 = (m+m)*r := by
    simp only [r173RotationMul,turn,mul_zero,add_zero]
    rw [← mul_assoc, mul_comm (m+m),← mul_assoc,recip_spec,one_mul]
theorem equalPower {t u r v : F} (h : t*t = u*u) (e : r*r = v*v) :
    (M (turn t) (r,𝟘)).2 * (M (turn t) (r,𝟘)).2 =
    (M (turn u) (v,𝟘)).2 * (M (turn u) (v,𝟘)).2 := by
    have f : recip t = recip u := by
        apply TreeR.inv_unique (recip_spec t)
        rw [denominator,h]
        exact recip_spec u
    have g : (t+t)*(t+t) = (u+u)*(u+u) := by
        simp only [right_distrib,left_distrib,h]
    simp only [r173RotationMul,turn,mul_zero,add_zero,f]
    rw [mul_mul_mul_comm _ r _ r,mul_mul_mul_comm _ v _ v,e,
        mul_mul_mul_comm (t+t) _ (t+t),mul_mul_mul_comm (u+u) _ (u+u),g]
theorem balance (a : Bool) (x : H p) :
    let r := val p (a,cell) o
    let y := val p (a,line) o (step p x)
    let v := val p (a,vac) o x
    r (step p x)*r (step p x)+y*y = r x*r x+v*v := by
    have e := congrArg r173RotationNorm (supply p a x)
    rw [r173Rotation_norm_mul,show r173RotationNorm _ = 𝟙 from
        turn_unit (val p (a,atom) o x),one_mul] at e
    exact e
def Prepared (a : Bool) (x : H p) (r t : F) : Prop :=
    val p (a,atom) o x = 𝟘 ∧ val p (a,cell) o x = r ∧ val p (a,light) o x = t ∧
    (∀ n, val p (a,light) (s n) x = 𝟘) ∧ (∀ n, val p (a,vac) n x = 𝟘)
variable {a : Bool} {x : H p} {r t : F}
theorem absorb (h : Prepared p a x r t) :
    val p (a,atom) o (step p x) = t ∧ val p (a,cell) o (step p x) = r ∧
    val p (a,line) o (step p x) = 𝟘 ∧ (∀ n, val p (a,light) n (step p x) = 𝟘) := by
    have f := supply p a x
    rw [h.1,turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one,h.2.1,h.2.2.2.2] at f
    exact ⟨(congrArg Prod.snd (inject p a x)).trans h.2.2.1,congrArg Prod.fst f,
        congrArg Prod.snd f,fun n => (incoming p a x n).1.trans (h.2.2.2.1 n)⟩
theorem fire (h : Prepared p a x r t) :
    let w := step p (step p x)
    (val p (a,heat) o w,val p (a,atom) o w) = (-t,𝟘) ∧
    (val p (a,cell) o w,val p (a,line) o w) = M (turn t) (r,𝟘) := by
    obtain ⟨m,c,_,l⟩ := absorb p h
    dsimp only
    rw [inject,supply,m,c,l,(incoming p a x o).2,h.2.2.2.2]
    exact ⟨rfl,rfl⟩
theorem debit (h : Prepared p a x r t) :
    let w := step p (step p x)
    val p (a,cell) o w * val p (a,cell) o w + val p (a,line) o w * val p (a,line) o w = r*r := by
    have e := balance p a (step p x)
    dsimp only at e
    rw [(absorb p h).2.1,(incoming p a x o).2,h.2.2.2.2,mul_zero,add_zero] at e
    exact e
theorem silent (h : Prepared p a x r 𝟘) :
    let w := step p (step p x)
    (val p (a,cell) o w,val p (a,line) o w) = (r,𝟘) := by
    dsimp only
    rw [(fire p h).2,turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one]
theorem unfunded (h : Prepared p a x 𝟘 t) :
    val p (a,line) o (step p (step p x)) = 𝟘 := by
    have e := congrArg Prod.snd (fire p h).2
    simpa only [r173RotationMul,mul_zero,add_zero] using e
theorem full (h : Prepared p a x r 𝟙) :
    let w := step p (step p x)
    (val p (a,cell) o w,val p (a,line) o w) = (𝟘,r) := by
    dsimp only
    rw [(fire p h).2,turn_one]
    simp only [OmegaCellTreeN.quarter,r173RotationMul,mul_zero,zero_mul,one_mul,neg_zero,add_zero]
theorem gain (h : Prepared p a x r 𝟙) (hr : 𝟙 < r*r) :
    let y := val p (a,line) o (step p (step p x))
    let l := val p (a,light) o x
    l*l < y*y := by
    have e : val p (a,line) o (step p (step p x)) = r := congrArg Prod.snd (full p h)
    dsimp only
    rw [e,h.2.2.1,one_mul]
    exact hr
theorem cleared (h : Prepared p a x r t) :
    Prepared p a (step p (step p x)) (val p (a,cell) o (step p (step p x))) 𝟘 := by
    have f (n : TreeN) : val p (a,light) n (step p (step p x)) = 𝟘 :=
        (incoming p a _ n).1.trans ((absorb p h).2.2.2 (s n))
    refine ⟨congrArg Prod.snd (fire p h).1,rfl,f o,fun n => f (s n),?_⟩
    intro n
    rw [(incoming p a _ n).2,(incoming p a _ (s n)).2,h.2.2.2.2]
theorem stay (h : Prepared p a x r 𝟘) : Prepared p a (step p x) r 𝟘 := by
    obtain ⟨m,c,_,l⟩ := absorb p h
    exact ⟨m,c,l o,fun n => l (s n),fun n => (incoming p a x n).2.trans (h.2.2.2.2 _)⟩
theorem noEcho (h : Prepared p a x r t) (n : TreeN) :
    let w := step p (step p x)
    let z := orbit p w n
    Prepared p a z (val p (a,cell) o w) 𝟘 ∧ val p (a,line) o (step p z) = 𝟘 := by
    have f : Prepared p a (orbit p (step p (step p x)) n)
            (val p (a,cell) o (step p (step p x))) 𝟘 := by
        induction n with
        | nil => exact cleared p h
        | cons i n ih => cases i; exact stay p ih
    exact ⟨f,(absorb p f).2.2.1⟩
theorem passage (a : Bool) (x : H p) (n : TreeN) :
    val p (a,line) n (orbit p x n) = val p (a,line) o x ∧
    val p (a,heat) n (orbit p x n) = val p (a,heat) o x := by
    induction n with
    | nil => exact ⟨rfl,rfl⟩
    | cons i n ih =>
        cases i
        have f := outgoing p a (orbit p x n) n
        exact ⟨f.2.trans ih.1,f.1.trans ih.2⟩
theorem delay (a : Bool) (x : H p) (d n : TreeN) :
    val p (a,light) d (orbit p x n) = val p (a,light) (d+n) x := by
    induction n generalizing d with
    | nil => change val p (a,light) d x = val p (a,light) (d+o) x; rw [TreeN.add_zero]
    | cons i n ih =>
        cases i
        change val p (a,light) d (step p (orbit p x n)) = val p (a,light) (d+s n) x
        rw [(incoming p a _ d).1,ih,TreeN.succ_add,TreeN.add_succ]

local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
def packet (a : Bool) (r t : F) :=
    A p (S p r (basis p (a,cell) o)) (S p t (basis p (a,light) o))
theorem separate {b : Bool} (h : a ≠ b) (k : Arm) (n : TreeN) (u v : F) :
    val p (a,k) n (packet p b u v) = 𝟘 := by
    have d (j : Arm) : (a,k) ≠ (b,j) := fun e => h (congrArg Prod.fst e)
    simp only [val,packet,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        orth p (d cell),orth p (d light),mul_zero,add_zero]
theorem localPrep (a : Bool) (r t : F) : Prepared p a (packet p a r t) r t := by
    have d {i j : Arm} (h : i ≠ j) : (a,i) ≠ (a,j) := fun e => h (congrArg Prod.snd e)
    have f (n : TreeN) := (gram p (a,light)).2 (s n) o (by intro e; cases e)
    simp only [Prepared,val,packet,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        orth p (d (show atom ≠ cell by decide)),orth p (d (show atom ≠ light by decide)),
        orth p (d (show cell ≠ light by decide)),orth p (d (show light ≠ cell by decide)),
        orth p (d (show vac ≠ cell by decide)),orth p (d (show vac ≠ light by decide)),
        (gram p (a,light)).1,(gram p (a,cell)).1,f,mul_one,mul_zero,zero_add,add_zero,
        and_self,implies_true]
def lab (u v x y : F) := A p (packet p false u x) (packet p true v y)
theorem both (u v x y : F) :
    Prepared p false (lab p u v x y) u x ∧ Prepared p true (lab p u v x y) v y := by
    have f (k : Arm) (n : TreeN) : val p (false,k) n (lab p u v x y) =
            val p (false,k) n (packet p false u x) := by
        unfold lab val
        have e := separate p (a:=false) (b:=true) (by decide) k n v y
        unfold val at e
        rw [omegaHaarCompletion_pair_add_right,e,add_zero]
    have g (k : Arm) (n : TreeN) : val p (true,k) n (lab p u v x y) =
            val p (true,k) n (packet p true v y) := by
        unfold lab val
        have e := separate p (a:=true) (b:=false) (by decide) k n u x
        unfold val at e
        rw [omegaHaarCompletion_pair_add_right,e,zero_add]
    simp only [Prepared,f,g]
    exact ⟨localPrep p false u x,localPrep p true v y⟩
theorem double (u v : F) :
    let z := step p (step p (lab p u v 𝟙 𝟙))
    val p (false,line) o z = u ∧ val p (true,line) o z = v :=
    ⟨congrArg Prod.snd (full p (both p u v 𝟙 𝟙).1),congrArg Prod.snd (full p (both p u v 𝟙 𝟙).2)⟩
theorem isolated (u v t : F) :
    val p (true,line) o (step p (step p (lab p u v t 𝟘))) = 𝟘 :=
    congrArg Prod.snd (silent p (both p u v t 𝟘).2)
theorem equalArms {u v l q : F} (hr : u*u = v*v) (ht : l*l = q*q) :
    let w := step p (step p (lab p u v l q))
    val p (false,line) o w * val p (false,line) o w =
        val p (true,line) o w * val p (true,line) o w := by
    obtain ⟨f,g⟩ := both p u v l q
    have e := congrArg Prod.snd (fire p f).2
    have d := congrArg Prod.snd (fire p g).2
    dsimp only at e d ⊢
    rw [e,d]
    exact equalPower ht hr
theorem external (x : H p) (a : Bool) (h : val p (a,atom) o x = 𝟘) :
    val p (a,line) o (step p x) = val p (a,vac) o x ∧
        val p (a,cell) o (step p x) = val p (a,cell) o x := by
    have f := supply p a x
    rw [h,turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one] at f
    exact ⟨congrArg Prod.snd f,congrArg Prod.fst f⟩
theorem effectiveLaw (h : Prepared p a x r t) :
    denominator t * val p (a,line) o (step p (step p x)) = (t+t)*r := by
    have e := congrArg Prod.snd (fire p h).2
    dsimp only at e
    rw [e,rescale]
def three : F := ofQ (((𝟙+𝟙)+𝟙) : QStar)
theorem exampleGain :
    let z := lab p three three 𝟙 𝟘
    let y := val p (false,line) o (step p (step p z))
    𝟙 < y*y ∧ val p (true,line) o (step p (step p z)) = 𝟘 := by
    have e : (𝟙 : F) < three * three := by
        unfold three
        rw [← ofQ_mul,← ofQ_one]
        exact ofQ_lt_ofQ (by decide +kernel)
    have h := gain p (both p three three 𝟙 𝟘).1 e
    dsimp only at h
    rw [(both p three three 𝟙 𝟘).1.2.2.1,one_mul] at h
    exact ⟨h,isolated p _ _ _⟩
theorem exhausted (a : Bool) (x : H p) (e : val p (a,cell) o x = 𝟘)
        (f : ∀ i, val p (a,vac) i x = 𝟘) (n : TreeN) :
    let z := orbit p x n
    val p (a,cell) o z = 𝟘 ∧ val p (a,line) o (step p z) = 𝟘 := by
    have q : val p (a,cell) o (orbit p x n) = 𝟘 ∧
            ∀ i, val p (a,vac) i (orbit p x n) = 𝟘 := by
        induction n with
        | nil => exact ⟨e,f⟩
        | cons i n ih =>
            cases i
            have u := supply p a (orbit p x n)
            rw [ih.1,ih.2] at u
            refine ⟨?_,fun j => (incoming p a (orbit p x n) j).2.trans (ih.2 _)⟩
            exact (congrArg Prod.fst u).trans (by
                simp only [r173RotationMul,mul_zero,neg_zero,add_zero])
    have u := supply p a (orbit p x n)
    rw [q.1,q.2] at u
    exact ⟨q.1,(congrArg Prod.snd u).trans (by simp only [r173RotationMul,mul_zero,add_zero])⟩
theorem exchange (x : H p) (a : Bool) {d e f : F} (h : Tangent d e 𝟙 f) :
    let z := (val p (a,cell) o x,val p (a,vac) o x)
    let w := (val p (a,cell) o (step p x),val p (a,line) o (step p x))
    let m := val p (a,atom) o x
    sideMap d e 𝟙 f (-m) w = sideMap d e 𝟙 f m z := by
    dsimp only
    rw [uniqueLaw h,mul_one,supply]
theorem generator (c : F) : Tangent 𝟘 (-c) c 𝟘 := by
    intro x y
    rw [zero_mul,zero_add,zero_mul,add_zero,neg_mul,mul_neg,mul_left_comm x c y,
        mul_left_comm y c x,mul_comm y x,add_comm,add_neg_cancel]
theorem matched (m l : F) :
    sideMap 𝟘 (-𝟙) 𝟙 𝟘 (-𝟙) (-m,l) =
        sideMap 𝟘 (-𝟙) 𝟙 𝟘 𝟙 (l,m) := by
    rw [uniqueLaw (generator 𝟙),one_mul,turn_one]
    simp only [OmegaCellTreeN.quarter,r173RotationMul,zero_mul,one_mul,zero_add,add_zero]
end CNNA.Powered
