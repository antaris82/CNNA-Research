import DrainCheck
import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic
open CNNA.Powered CNNA.Powered.Arm CNNA.Resonant
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ContactTreeN (turn turn_zero turn_unit denominator recip recip_spec)
namespace CNNA.Outlet
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => r173RotationMul
local notation "L" => ffLateralLimit
local notation "X" => (false,Arm.light)
local notation "Y" => (false,Arm.heat)
local notation "U" => (false,Arm.vac)
local notation "V" => (false,Arm.line)
variable (p : N)
local notation "P" => (true,Arm.light)
local notation "R" => (true,Arm.line)
local notation "D" => (true,Arm.vac)
local notation "q" => (r234Cos,r234Sin)
def contact (x : H p) := r174AmbientRotation p (basis p P o) (basis p R o) q (shift p (output true) x)
def back (x : H p) := L p (pipe _ _ (output true)) true
    (r174AmbientRotation p (basis p P o) (basis p R o) (r173RotationInv q) x)
def drive (x : H p) := val p R o x * val p R o x
def tick (x : H p) := Fresh.tapAt p (drive p (contact p x)) (contact p x)
def undo (x : H p) := back p (Fresh.untap p (drive p x) x)
def run (x : H p) (n : TreeN) := UnaryPath.iterate (tick p) n x
theorem remote (l : Arm) (n : TreeN) (t : F) (x : H p) :
    val p (true,l) n (Fresh.tapAt p t x) = val p (true,l) n x := by
    unfold Fresh.tapAt Fresh.feed
    rw [outside p Fresh.pair (by intro h; cases h) (by intro h; cases h),
        off p (output false) (by intro h; cases h) (by intro h; cases h),
        off p (photo false) (by intro h; cases h) (by intro h; cases h)]
theorem reversible (x : H p) : undo p (tick p x) = x ∧ tick p (undo p x) = x := by
    have e (y : H p) : back p (contact p y) = y := by
        unfold back contact shift
        rw [r174AmbientRotation_inverse p _ _ _ (frame p (Wave.port true)) q r234_rotation_unit]
        exact ff_lateral_limit_inverse p _ false _
    have f (y : H p) : contact p (back p y) = y := by
        unfold contact back shift
        have u := ff_lateral_limit_inverse p (pipe _ _ (output true)) true
            (r174AmbientRotation p (basis p P o) (basis p R o) (r173RotationInv q) y)
        change L p _ false _ = _ at u
        rw [u,r174AmbientRotation_comp p _ _ _ (frame p (Wave.port true)),
            r173Rotation_mul_inv q r234_rotation_unit,r174AmbientRotation_one]
    have g (t : F) (y : H p) : drive p (Fresh.tapAt p t y) = drive p y := by rw [drive,remote]; rfl
    have j := g (drive p x) (Fresh.untap p (drive p x) x)
    rw [(Fresh.invert p _ x).2] at j
    unfold undo tick
    rw [g,(Fresh.invert p _ _).1,e,f,← j,(Fresh.invert p _ _).2]
    exact ⟨rfl,rfl⟩
theorem balance (x : H p) : norm p (tick p x) = norm p x := by
    rw [tick,Fresh.balance]
    unfold norm contact shift
    rw [r174AmbientRotation_pair p _ _ _ _ (frame p (Wave.port true)) q r234_rotation_unit,
        ff_lateral_limit_pair]
theorem localRead (x : H p) :
    (val p P o (tick p x), val p R o (tick p x)) = M q (val p P o x,val p D o x) := by
    rw [tick,remote,remote]
    have h (y : H p) :
        (val p P o (r174AmbientRotation p (basis p P o) (basis p R o) q y),
         val p R o (r174AmbientRotation p (basis p P o) (basis p R o) q y)) =
         M q (val p P o y,val p R o y) := by
        unfold val
        rw [omegaHaarCompletion_pair_comm p (basis p P o),omegaHaarCompletion_pair_comm p (basis p R o),
            omegaHaarCompletion_pair_comm p (basis p P o) y,omegaHaarCompletion_pair_comm p (basis p R o) y]
        exact r174AmbientRotation_coord p _ _ _ (frame p (Wave.port true)) _
    rw [contact,h,off p (output true) (by decide) (by decide),(flow p (output true) x o).2.1]
theorem response (x : H p) :
    r230Plane p (val p P o (tick p x)) (val p R o (tick p x)) =
    r234T p (r230Plane p (val p P o x) (val p D o x)) := by
    have h := localRead p x
    rw [r234_T_plane,(Prod.mk.inj h).1,(Prod.mk.inj h).2]
theorem debit (x : H p) :
    val p P o (tick p x) * val p P o (tick p x) + drive p (tick p x) =
    val p P o x * val p P o x + val p D o x * val p D o x := by
    change r173RotationNorm (val p P o (tick p x), val p R o (tick p x)) = r173RotationNorm (val p P o x,val p D o x)
    rw [localRead,r173Rotation_norm_mul,show r173RotationNorm q = 𝟙 from r234_rotation_unit,one_mul]
theorem passive (l : Channel) (n : TreeN) (x : H p)
        (f : B p (basis p l n) (basis p P o) = 𝟘) (g : B p (basis p l n) (basis p R o) = 𝟘) :
    val p l n (contact p x) = val p l n (shift p (output true) x) := by
    have e := r174AmbientRotation_pair p _ _ (basis p l n) (shift p (output true) x)
        (frame p (Wave.port true)) q r234_rotation_unit
    rwa [r174AmbientRotation_fixed_of_orthogonal p _ _ _ _ f g] at e
theorem separate (l : Arm) (n : TreeN) (x : H p) :
    val p (false,l) n (contact p x) = val p (false,l) n x := by
    rw [passive p _ _ _ (orth p (by intro h; cases h) _ _) (orth p (by intro h; cases h) _ _),
        off p (output true) (by intro h; cases h) (by intro h; cases h)]
theorem outward (x : H p) (j : TreeN) :
    val p R (s j) (tick p x) = val p R j x ∧ val p V (s j) (tick p x) = val p V j x := by
    rw [tick,remote,passive p _ _ _ (orth p (by decide) _ _) ((gram p R).2 _ _ (by intro h; cases h)),
        (flow p (output true) x j).2.2,Fresh.old,separate]
    exact ⟨rfl,rfl⟩
theorem incoming (x : H p) (j : TreeN) :
    val p D j (tick p x) = val p D (s j) x ∧ val p X j (tick p x) = val p X (s j) x ∧
    val p U j (tick p x) = val p U (s j) x := by
    rw [tick,remote,passive p _ _ _ (orth p (by decide) _ _) (orth p (by decide) _ _),
        (flow p (output true) x j).1,(Fresh.fresh p _ _ j).1,(Fresh.fresh p _ _ j).2,separate,separate]
    exact ⟨rfl,rfl,rfl⟩
theorem advance (x : H p) (n : TreeN) : run p x (s n) = run p (tick p x) n := by
    induction n with
    | nil => rfl
    | cons i n ih => cases i; exact congrArg (tick p) ih
theorem supply (x : H p) (n : TreeN) :
    val p X o (run p x n) = val p X n x ∧ val p U o (run p x n) = val p U n x := by
    induction n generalizing x with
    | nil => exact ⟨rfl,rfl⟩
    | cons i n ih =>
        cases i
        change val p X o (run p x (s n)) = _ ∧ val p U o (run p x (s n)) = _
        rw [show run p x (s n) = _ from advance p x n,(ih _).1,(ih _).2]
        exact (incoming p x n).2
def Quiet (x : H p) := ∀ j, val p D j x = 𝟘
def power (z : F) (n : TreeN) := UnaryPath.iterate (fun w => z*w) n 𝟙
theorem remainder (x : H p) (h : Quiet p x) (n : TreeN) :
    Quiet p (run p x n) ∧ val p P o (run p x n) = power r234Cos n * val p P o x := by
    induction n with
    | nil => exact ⟨h,(one_mul _).symm⟩
    | cons i n ih =>
        cases i
        change Quiet p (tick p (run p x n)) ∧ val p P o (tick p (run p x n)) =
            r234Cos * power r234Cos n * val p P o x
        refine ⟨fun j => ((incoming p _ j).1).trans (ih.1 _),?_⟩
        rw [(Prod.mk.inj (localRead p _)).1,ih.1,ih.2]
        dsimp only [r173RotationMul]
        rw [mul_zero,neg_zero,add_zero,mul_assoc]
theorem emitted (x : H p) (h : Quiet p x) (n : TreeN) :
    val p R o (run p x (s n)) = r234Sin * (power r234Cos n * val p P o x) := by
    change val p R o (tick p (run p x n)) = _
    rw [(Prod.mk.inj (localRead p _)).2,(remainder p x h n).1,(remainder p x h n).2]
    dsimp only [r173RotationMul]
    rw [mul_zero,add_zero]
theorem retained : Resonant.four * Resonant.four * (r234Cos * r234Cos) = Resonant.nine := by
    unfold Resonant.nine Resonant.three Resonant.four omegaRealTwo
    rw [r234_cos_dyadic,← ofQ_one,← ofQ_add,← ofQ_add,← ofQ_mul,← ofQ_mul,← ofQ_mul,← ofQ_mul,← ofQ_mul]
    apply congrArg TreeR.ofQ
    exact TOField.le_antisymm (by decide +kernel) (by decide +kernel)
theorem fraction : Resonant.four * Resonant.four * (r234Sin * r234Sin) = Resonant.seven := by
    have e : Resonant.four * Resonant.four * (r234Cos * r234Cos + r234Sin * r234Sin) = Resonant.four * Resonant.four := by rw [r234_rotation_unit,mul_one]
    rw [left_distrib,retained,add_comm] at e
    exact add_right_cancel (e.trans Resonant.sixteen)
theorem law (x : H p) (h : Quiet p x) (n : TreeN) :
    Resonant.four * Resonant.four * drive p (run p x (s n)) =
    Resonant.seven * (power (r234Cos*r234Cos) n * (val p P o x * val p P o x)) := by
    have a : power r234Cos n * power r234Cos n = power (r234Cos*r234Cos) n := by
        induction n with
        | nil => exact one_mul _
        | cons i n ih =>
            cases i
            change (r234Cos * power r234Cos n) * (r234Cos * power r234Cos n) =
                (r234Cos*r234Cos) * power (r234Cos*r234Cos) n
            rw [mul_mul_mul_comm,ih]
    rw [drive,emitted p x h,mul_mul_mul_comm r234Sin,mul_mul_mul_comm (power _ _),a,← mul_assoc,fraction]
open Source (Live)
theorem recurring (x : H p) (h : Quiet p x) (g : Live (val p P o x)) (n : TreeN) :
    Live (val p R o (run p x (s n))) := by
    have c : Live r234Cos := by
        left
        rw [r234_cos_dyadic,← ofQ_zero]
        exact ofQ_lt_ofQ (by decide +kernel)
    have a : Live (power r234Cos n) := by
        induction n with
        | nil => exact Source.unity
        | cons i n ih => cases i; exact TreeR.apart_mul c ih
    rw [emitted p x h]
    exact TreeR.apart_mul (.inr r234_sin_pos) (TreeR.apart_mul a g)
theorem signal (x : H p) (n : TreeN) :
    (val p Y o (run p x (s n)), val p V o (run p x (s n))) =
        M (turn (drive p (run p x (s n)))) (val p X n x,val p U n x) := by
    change (val p Y o (tick p (run p x n)),val p V o (tick p (run p x n))) =
        M (turn (drive p (tick p (run p x n)))) _
    rw [tick,Fresh.read,separate,separate,(supply p x n).1,(supply p x n).2,drive,drive,remote]
theorem powered (x : H p) (h : Quiet p x) (g : Live (val p P o x)) (n : TreeN)
        (a : Live (val p X n x)) (b : val p U n x = 𝟘) : Live (val p V o (run p x (s n))) := by
    have e := signal p x n
    rw [b,Source.fromEmpty] at e
    rw [(Prod.mk.inj e).2]
    have r := recurring p x h g n
    exact TreeR.apart_mul (Source.transverse (TreeR.apart_mul r r)) a
theorem unpowered (x : H p) (n : TreeN) (a : val p X n x = 𝟘) (b : val p U n x = 𝟘) :
    val p V o (run p x (s n)) = 𝟘 := by
    have e := signal p x n
    rw [a,b,Source.fromEmpty,mul_zero,mul_zero] at e
    exact (Prod.mk.inj e).2
local notation "α₀" => omegaHaarWitnessBinaryIndex
local notation "β₀" => omegaHaarWitnessTernaryIndex
local notation "I" => omegaHaarCompletion_responseIterate
def closed (n : TreeN) := (I p (α₀ p) (β₀ p) n (mid p), I p (β₀ p) (α₀ p) n (mid p))
theorem evolution (n : TreeN) :
    closed p (s n) = Resonant.next p (α₀ p) (β₀ p) (closed p n) := by
    unfold closed
    rw [omegaHaarCompletion_responseIterate_succ,omegaHaarCompletion_responseIterate_succ]
    rfl
theorem noZero (n : TreeN) : matter p (closed p (s n)) ≠ Z p := by
    have u : r230Plane p 𝟙 𝟘 = mid p := by
        unfold r230Plane omegaHaarSpectralPlane
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
        rfl
    unfold matter closed
    intro h
    have e : I p (α₀ p) (β₀ p) (s n) (mid p) = I p (β₀ p) (α₀ p) (s n) (mid p) :=
        (omegaHaarCompletion_difference_zero_iff p _ _).mp h
    apply r235_response_witness_no_return p (n + s n)
    rw [u,← TreeN.succ_add,r235Iter,omegaHaarCompletion_responseIterate_add,e,
        omegaHaarCompletion_responseIterate_inverse]
open Wave (cut foreign unchanged)
open Occupation (idem adj mass)
def fixedStep (t : F) (x : H p) := Fresh.tapAt p t (contact p x)
theorem pairing (t : F) (x y : H p) : B p (fixedStep p t x) (fixedStep p t y) = B p x y := by
    unfold fixedStep Fresh.tapAt Fresh.feed spin contact shift
    rw [r174AmbientRotation_pair p _ _ _ _ (frame p Fresh.pair) _ (turn_unit _),
        ff_lateral_limit_pair,ff_lateral_limit_pair,
        r174AmbientRotation_pair p _ _ _ _ (frame p (Wave.port true)) q r234_rotation_unit,
        ff_lateral_limit_pair]
theorem rail (a : Bool) (t : F) {x : H p} (h : cut p a x = x) :
    fixedStep p t x = shift p (output a) x := by
    have r {y : H p} (b : Bool) (e : cut p b y = y) : shift p (photo false) y = y := by
        apply ff_lateral_limit_off_bank
        intro j
        exact ⟨foreign p e (j := Y) (by intro u; cases u) j,foreign p e (j := X) (by intro u; cases u) j⟩
    have w {y : H p} (b c : Bool) (g : b ≠ c) (e : cut p b y = y) : shift p (output c) y = y := by
        apply ff_lateral_limit_off_bank
        intro j
        exact ⟨foreign p e (j := (c,line)) (fun u => g (congrArg Prod.fst u)) j,foreign p e (j := (c,vac)) (by intro u; cases u) j⟩
    have z : cut p a (shift p (output a) x) = shift p (output a) x :=
        ff_lateral_limit_outgoing p _ x h
    have m : val p (a,line) o (shift p (output a) x) = 𝟘 :=
        (flow p (output a) x o).2.1.trans (foreign p h (by intro u; cases u) o)
    have f (y : H p) (e : val p P o y = 𝟘) (g : val p R o y = 𝟘) :
            r174AmbientRotation p (basis p P o) (basis p R o) q y = y := by
        apply r174AmbientRotation_fixed_of_orthogonal
        · rw [omegaHaarCompletion_pair_comm]; exact e
        · rw [omegaHaarCompletion_pair_comm]; exact g
    unfold fixedStep Fresh.tapAt Fresh.feed contact
    cases a
    · rw [w false true (by decide) h,f _ (foreign p h (by decide) _) (foreign p h (by decide) _),r false h]
      exact unchanged p (foreign p z (by decide) o) m _
    · rw [f _ (foreign p z (by decide) _) m,r true z,w true false (by decide) z]
      exact unchanged p (foreign p z (by decide) o) (foreign p z (by decide) o) _
theorem confined (a : Bool) (x : H p) (h : cut p a x = x) (n : TreeN) :
    cut p a (run p x n) = run p x n := by
    induction n with
    | nil => exact h
    | cons i n ih =>
        cases i
        change cut p a (fixedStep p (drive p (contact p (run p x n))) (run p x n)) =
            fixedStep p (drive p (contact p (run p x n))) (run p x n)
        rw [rail p a _ ih]
        exact ff_lateral_limit_outgoing p _ _ ih
theorem entry (a : Bool) (x : H p) :
    mass p a (tick p x) = mass p a x + val p (a,line) o (tick p x) * val p (a,line) o (tick p x) := by
    let t := drive p (contact p x)
    let g := pipe _ _ (output a)
    let v := L p g true (tick p x)
    have e : L p g false v = tick p x := ff_lateral_limit_inverse p g true _
    have c : cut p a v = cut p a x := by
        apply omegaHaarCompletion_pair_ext p
        intro u
        rw [← adj,← adj p a u x,← ff_lateral_limit_pair p g false (cut p a u) v,e]
        change B p (shift p (output a) (cut p a u)) _ = _
        rw [← rail p a t (idem p a u)]
        exact pairing p t _ x
    have m : B p (ffLateralIn p g o) v = val p (a,line) o (tick p x) := by
        rw [← ff_lateral_limit_pair p g false _ v,e,(ff_lateral_limit_arrows p g o).1]
        rfl
    have f := ff_lateral_limit_capture_energy p g v
    rw [e,m] at f
    unfold mass Traces.wt
    rw [← c,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    exact f
theorem previous {j n : TreeN} (h : j.PathLT (s n)) (e : j ≠ n) : j.PathLT n := by
    induction n generalizing j with
    | nil =>
        cases h with
        | zero_lt => exact False.elim (e rfl)
        | succ_lt _ _ g => exact False.elim (TreeN.not_lt_zero _ g)
    | cons i n ih =>
        cases i
        cases h with
        | zero_lt => exact .zero_lt _ _
        | succ_lt k _ g => cases k; exact .succ_lt _ _ (ih g (fun u => e (congrArg TreeN.succ u)))
def Ready (x : H p) (m : TreeN) := Quiet p x ∧ val p P o x = 𝟙 ∧ (∀ j, val p U j x = 𝟘) ∧
    ∀ j, (TreeN.PathLT j m → val p X j x = 𝟙) ∧ (¬TreeN.PathLT j m → val p X j x = 𝟘)
theorem train (m : TreeN) : ∃ x, Ready p x m := by
    induction m with
    | nil =>
        refine ⟨basis p P o,fun j => orth p (by decide) j o,(gram p P).1 o,
            fun j => orth p (by decide) j o,fun j => ⟨fun h => False.elim (TreeN.not_lt_zero j h),
            fun _ => orth p (by decide) j o⟩⟩
    | cons i m ih =>
        cases i
        obtain ⟨x,h,g,u,a⟩ := ih
        have f (l : Channel) (j : TreeN) (b : l ≠ X) :
                val p l j (A p x (basis p X m)) = val p l j x := by
            rw [val,omegaHaarCompletion_pair_add_right,orth p b,add_zero]; rfl
        refine ⟨A p x (basis p X m),fun j => (f D j (by decide)).trans (h j),
            (f P o (by decide)).trans g,fun j => (f U j (by decide)).trans (u j),?_⟩
        intro j
        rw [val,omegaHaarCompletion_pair_add_right]
        by_cases e : j = m
        · subst j
          rw [(gram p X).1,show B p _ x = 𝟘 from (a m).2 (TreeN.lt_irrefl _),zero_add]
          exact ⟨fun _ => rfl,fun z => False.elim (z (TreeN.lt_succ_self m))⟩
        rw [(gram p X).2 _ _ e,add_zero]
        exact ⟨fun b => (a j).1 (previous b e),fun b => (a j).2
            (fun v => b (TreeN.lt_trans v (TreeN.lt_succ_self m)))⟩
theorem finiteSignals (m : TreeN) : ∃ x, Ready p x m ∧ ∀ n,
        Live (val p R o (run p x (s n))) ∧
        (TreeN.PathLT n m → Live (val p V o (run p x (s n)))) ∧
        (¬TreeN.PathLT n m → val p V o (run p x (s n)) = 𝟘) := by
    obtain ⟨x,h⟩ := train p m
    have g : Live (val p P o x) := by rw [h.2.1]; exact Source.unity
    refine ⟨x,h,fun n => ⟨recurring p x h.1 g n,?_,?_⟩⟩
    · intro a
      apply powered p x h.1 g n _ (h.2.2.1 n)
      rw [(h.2.2.2 n).1 a]
      exact Source.unity
    · exact fun a => unpowered p x n ((h.2.2.2 n).2 a) (h.2.2.1 n)
theorem materialBudget (x : H p) (h : Quiet p x) (n : TreeN) :
    mass p true (run p x n) + val p P o (run p x n) * val p P o (run p x n) =
    mass p true x + val p P o x * val p P o x := by
    induction n with
    | nil => rfl
    | cons i n ih =>
        cases i
        let y := run p x n
        change mass p true (tick p y) + val p P o (tick p y) * val p P o (tick p y) = _
        have e := debit p y
        have z : val p D o y = 𝟘 := (remainder p x h n).1 o
        rw [z,mul_zero,add_zero,drive] at e
        rw [entry,add_assoc,add_comm (val p R o _ * _),e]
        exact ih
theorem electricalBudget (x : H p) (n : TreeN) :
    val p Y o (run p x (s n)) * val p Y o (run p x (s n)) + mass p false (run p x (s n)) =
    mass p false (run p x n) + (val p X n x * val p X n x + val p U n x * val p U n x) := by
    have e := congrArg r173RotationNorm (signal p x n)
    rw [r173Rotation_norm_mul,show r173RotationNorm (turn _) = 𝟙 from turn_unit _,one_mul] at e
    change _ + mass p false (tick p (run p x n)) = _
    rw [entry,add_left_comm]
    exact congrArg (fun z => mass p false (run p x n) + z) e
theorem phaseFlip (x : H p × H p) (u : H p) :
    Resonant.light p x.swap = Resonant.light p x ∧ B p u (matter p x.swap) = -(B p u (matter p x)) := by
    refine ⟨omegaHaarCompletion_add_comm p _ _,?_⟩
    dsimp only [matter,Prod.swap]
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        neg_add,neg_neg,add_comm]
theorem restore (a b : OmegaHaarAnchorIndex) (x : H p) :
    Resonant.next p a b (Resonant.next p a b (x,x)).swap = (x,x) := by
    dsimp only [Resonant.next,Prod.swap]
    rw [omegaHaarCompletion_responseStep_inverse,omegaHaarCompletion_responseStep_inverse]
theorem darkThenLive :
    let step := Resonant.next p (α₀ p) (β₀ p)
    let y := step (mid p,mid p)
    matter p y ≠ Z p ∧ matter p (step y.swap) = Z p ∧ step (step y.swap) = y := by
    dsimp only
    rw [restore]
    exact ⟨noZero p o,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,rfl⟩
theorem loaded (x : H p) (a : val p P o x = r234Cos) (b : val p D o x = -r234Sin) :
    val p P o (tick p x) = 𝟙 ∧ val p R o (tick p x) = 𝟘 := by
    have e := localRead p x
    rw [a,b] at e
    dsimp only [r173RotationMul] at e
    rw [mul_neg,neg_neg,r234_rotation_unit,mul_neg,mul_comm r234Sin r234Cos,add_neg_cancel] at e
    exact Prod.mk.inj e
end CNNA.Outlet
