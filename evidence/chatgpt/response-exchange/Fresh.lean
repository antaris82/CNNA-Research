import Resonant
open CNNA.Powered CNNA.Powered.Arm CNNA.Resonant
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ContactTreeN (turn turn_zero turn_unit denominator recip recip_spec)
namespace CNNA.Fresh
set_option maxHeartbeats 120000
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
theorem pair : Y ≠ V := by decide
def feed (x : H p) := shift p (output false) (shift p (photo false) x)
def unfeed (x : H p) := L p (pipe _ _ (photo false)) true (L p (pipe _ _ (output false)) true x)
theorem cancel (x : H p) : unfeed p (feed p x) = x ∧ feed p (unfeed p x) = x := by
    have e {i j : Channel} (g : i ≠ j) (u : H p) :
        shift p g (L p (pipe _ _ g) true u) = u := ff_lateral_limit_inverse p _ true _
    have f {i j : Channel} (g : i ≠ j) (u : H p) :
        L p (pipe _ _ g) true (shift p g u) = u := ff_lateral_limit_inverse p _ false _
    unfold unfeed feed
    rw [f,f,e,e]
    exact ⟨rfl,rfl⟩
def tapAt (t : F) (x : H p) := spin p Y V t (feed p x)
def untap (t : F) (x : H p) := unfeed p (Wave.back p Y V t x)
theorem invert (t : F) (x : H p) :
    untap p t (tapAt p t x) = x ∧ tapAt p t (untap p t x) = x := by
    have e : Wave.back p Y V t (spin p Y V t (feed p x)) = feed p x :=
        r174AmbientRotation_inverse p _ _ _ (frame p pair) _ (turn_unit _)
    rw [untap,tapAt,e,(cancel p x).1,tapAt,untap,(cancel p _).2,Wave.backwards p pair]
    exact ⟨rfl,rfl⟩
theorem read (t : F) (x : H p) :
    (val p Y o (tapAt p t x),val p V o (tapAt p t x)) = M (turn t) (val p X o x,val p U o x) := by
    rw [tapAt,readSpin p pair,feed,off p (output false) (by decide) (by decide),
        (flow p (photo false) x o).2.1,(flow p (output false) _ o).2.1,
        off p (photo false) (by decide) (by decide)]
theorem old (t : F) (x : H p) (j : TreeN) :
    val p V (s j) (tapAt p t x) = val p V j x := by
    rw [tapAt,older p pair,feed,(flow p (output false) _ j).2.2,off p (photo false) (by decide) (by decide)]
theorem fresh (t : F) (x : H p) (j : TreeN) :
    val p X j (tapAt p t x) = val p X (s j) x ∧ val p U j (tapAt p t x) = val p U (s j) x := by
    unfold tapAt feed
    rw [outside p pair (by decide) (by decide),off p (output false) (by decide) (by decide),
        (flow p (photo false) x j).1,outside p pair (by decide) (by decide),
        (flow p (output false) _ j).1,off p (photo false) (by decide) (by decide)]
    exact ⟨rfl,rfl⟩
theorem debit (t : F) (x : H p) :
    r173RotationNorm (val p Y o (tapAt p t x),val p V o (tapAt p t x)) =
    r173RotationNorm (val p X o x,val p U o x) := by
    rw [read,r173Rotation_norm_mul,show r173RotationNorm _ = 𝟙 from turn_unit t,one_mul]
theorem balance (t : F) (x : H p) : norm p (tapAt p t x) = norm p x := by
    unfold norm tapAt spin feed shift
    rw [r174AmbientRotation_pair p _ _ _ _ (frame p pair) _ (turn_unit _),
        ff_lateral_limit_pair,ff_lateral_limit_pair]
local notation "a₀" => omegaHaarWitnessBinaryIndex
local notation "b₀" => omegaHaarWitnessTernaryIndex
abbrev Lab := (H p × H p) × H p
def control (x : H p × H p) := norm p (matter p x)
def tick (x : Lab p) : Lab p :=
    let y := Resonant.next p (a₀ p) (b₀ p) x.1
    (y,tapAt p (control p y) x.2)
def back (x : Lab p) : Lab p :=
    (Resonant.next p (b₀ p) (a₀ p) x.1,untap p (control p x.1) x.2)
theorem undo (x : Lab p) : back p (tick p x) = x ∧ tick p (back p x) = x := by
    dsimp only [tick,back]
    rw [Resonant.inverse,Resonant.inverse,(invert p _ _).1,(invert p _ _).2]
    exact ⟨rfl,rfl⟩
def run (x : Lab p) (j : TreeN) := UnaryPath.iterate (tick p) j x
theorem retains (x : Lab p) (j : TreeN) :
    val p V j (run p x j).2 = val p V o x.2 := by
    induction j with
    | nil => rfl
    | cons i j ih =>
        cases i
        change val p V (s j) (tick p (run p x j)).2 = _
        dsimp only [tick]
        rw [old,ih]
def cells := A p (basis p X o) (basis p X (s o))
theorem charged : val p X o (cells p) = 𝟙 ∧ val p X (s o) (cells p) = 𝟙 ∧
        ∀ n, val p U n (cells p) = 𝟘 := by
    unfold cells val
    refine ⟨?_,?_,?_⟩
    · rw [omegaHaarCompletion_pair_add_right,(gram p X).1,(gram p X).2 _ _ (by decide),add_zero]
    · rw [omegaHaarCompletion_pair_add_right,(gram p X).1,(gram p X).2 _ _ (by decide),zero_add]
    intro n
    rw [omegaHaarCompletion_pair_add_right,orth p (by decide),orth p (by decide),add_zero]
theorem unitCell (t : F) (x : H p) (h : val p X o x = 𝟙) (g : val p U o x = 𝟘) :
    val p V o (tapAt p t x) = (turn t).2 := by
    have e := read p t x
    rw [h,g,Source.fromEmpty,mul_one,mul_one] at e
    exact (Prod.mk.inj e).2
theorem nonzero {x : H p} (h : x ≠ Z p) : (turn (norm p x)).2 ≠ 𝟘 := by
    have f : norm p x ≠ 𝟘 := by
        intro e
        apply h
        apply omegaHaarNamedEnergyCompletion_pinned_injective p
        exact ((omegaHaarCompletion_pair_self_zero p _).mp e).trans (omegaHaarCompletion_zero_pinned p).symm
    let r := norm p x
    have g : recip r ≠ 𝟘 := by
        intro e
        have u := recip_spec r
        rw [e,mul_zero] at u
        have v := Source.positive Source.unity
        rw [one_mul,← u] at v
        exact TreeR.lt_irrefl _ v
    intro e
    change (r+r)*recip r = 𝟘 at e
    rw [mul_comm] at e
    have j := TreeR.eq_zero_of_mul_eq_zero_of_ne g e
    have q := congrArg (fun z => half*z) j
    rw [mul_zero,left_distrib,← right_distrib,halfUnit,one_mul] at q
    exact f q
def init (x : H p) : Lab p := ((x,x),cells p)
theorem signal (x : H p) : val p V o (tick p (init p x)).2 = (turn (norm p (out p x))).2 := by
    dsimp only [tick,init,control,out]
    rw [unitCell p _ (cells p) (charged p).1 ((charged p).2.2 o)]
theorem dark (x : H p) (e : out p x = Z p) : val p V o (tick p (init p x)).2 = 𝟘 := by
    rw [signal,e,norm,omegaHaarCompletion_pair_zero_right,turn_zero]; rfl
theorem endpointsDark :
    val p V o (tick p (init p (low p))).2 = 𝟘 ∧ val p V o (tick p (init p (high p))).2 = 𝟘 :=
    ⟨dark p _ (endpoints p).1,dark p _ (endpoints p).2⟩
theorem second (x : H p) :
    val p V o (tick p (tick p (init p x))).2 = (turn (norm p (again p x))).2 := by
    dsimp only [tick,init,control,again]
    rw [unitCell p _ _ ((fresh p _ _ o).1.trans (charged p).2.1)
        ((fresh p _ _ o).2.trans ((charged p).2.2 (s o)))]
theorem keep (x : Lab p) : val p V (s o) (tick p x).2 = val p V o x.2 := by
    dsimp only [tick]
    rw [old]
theorem repeated :
    let x := init p (mid p)
    let y := tick p x
    let z := tick p y
    val p V o y.2 ≠ 𝟘 ∧ val p V (s o) z.2 = val p V o y.2 ∧ val p V o z.2 ≠ 𝟘 := by
    dsimp only
    rw [keep,second,signal]
    exact ⟨nonzero p (reaches p),rfl,nonzero p (twiceReached p)⟩
end CNNA.Fresh
