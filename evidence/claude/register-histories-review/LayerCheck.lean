import Traces
import Phase3_0212.CR19b74WordParity
open CNNA.Powered CNNA.Powered.Arm
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.Traces.LayerCheck
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => p3selTransport (-TreeZ.oneZ)
local notation "V" => p3selTransport TreeZ.oneZ
open CNNA.Wave CNNA.Wave.RegisterCheck CNNA.Wave.RegisterCheck.Mark
variable (p : N) (k : F) (d : Bool → F)

/-! The whole apparatus lives in one side region. Native translation carries that region to disjoint ones. -/
def home (j : TreeN) : OmegaHaarAnchorIndex :=
    ⟨.side (height TreeZ.zeroZ j) (s o) (by decide) [],width⟩
theorem carried (j : TreeN) (x : H p) : U p (P p (home j) x) = P p (home (s j)) (U p x) := by
    rw [p3sel_transport_covariant,neg_neg]
    rfl
theorem under (j : TreeN) : OmegaHaarAnchorLE (home j) (region TreeZ.zeroZ width j) :=
    ⟨TreeN.le_refl _,(omegaSelectedWordReach_step_iff _ _ _ _ .origin TreeN.one).mpr
      (TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _))⟩
theorem distant (j m : TreeN) (x : H p) : P p (home j) (P p (home (above j m)) x) = Z p := by
    have e : P p (region TreeZ.zeroZ width (s j)) (P p (home (above j m)) x) = P p (home (above j m)) x :=
      reach p TreeZ.zeroZ width j m (omegaHaarCompletion_reminimize_nested_up p _ _ (under _) x)
    rw [← e]
    exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
      (cnna111_sibling_anchors_disjoint (OmegaNode.spine (height TreeZ.zeroZ j)) width (s o) o (fun h => nomatch h))
theorem apart (j m : TreeN) {x y : H p} (hx : P p (home j) x = x)
      (hy : P p (home (above j m)) y = y) : B p x y = 𝟘 := by
    rw [← hx,← hy,omegaHaarCompletion_reminimize_selfAdjoint,distant,omegaHaarCompletion_pair_zero_right]

def Supported (x : H p) := P p (home o) x = x
def Outside (x : H p) := P p (home o) x = Z p
theorem modeInside (i : Channel) (n : TreeN) : Supported p (basis p i n) := by
    unfold Supported basis ffBufferMode p3jbBlock
    exact (omegaHaarCompletion_reminimize_rebase _ _ _ _).symm.trans (congrArg _ (r249_eval_fixed _ _ _ _))
theorem silent {y : H p} (h : Outside p y) (i : Channel) (n : TreeN) : val p i n y = 𝟘 := by
    have e : B p (basis p i n) y = B p (basis p i n) (P p (home o) y) := by
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,modeInside p i n]
    exact e.trans ((congrArg (B p (basis p i n)) h).trans (omegaHaarCompletion_pair_zero_right p _))
theorem untouched {y : H p} (h : Outside p y) : tick p k d y = y := by
    have m : mix p k y = y := unchanged p (silent p h _ o) (silent p h _ o) k
    have t (a : Bool) : station p d a y = y := by
        have u : shift p (output a) y = y :=
          ff_lateral_limit_off_bank p _ _ y (fun n => ⟨silent p h (a,line) n,silent p h (a,vac) n⟩)
        rw [station,u]
        exact unchanged p (silent p h _ o) (silent p h _ o) _
    rw [tick,m,t,t]
theorem even {a b : F} (h : a + -b = 𝟘) : a = b := by
    rw [← add_zero a,← add_neg_cancel b,add_comm b,← add_assoc,h,zero_add]
theorem supportTick {x : H p} (h : Supported p x) : Supported p (tick p k d x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    have f : Outside p (D p y (P p (home o) y)) := by
        unfold Outside
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have e : B p (D p y (P p (home o) y)) (tick p k d x) = 𝟘 := by
        rw [← untouched p k d f,iso,← h,← omegaHaarCompletion_reminimize_selfAdjoint,f,
          omegaHaarCompletion_pair_zero_left]
    rw [omegaHaarCompletion_pair_difference_left] at e
    rw [← omegaHaarCompletion_reminimize_selfAdjoint]
    exact (even e).symm
theorem supportWrite (a : Bool) {x y : H p} (h : Supported p x) : Supported p (changeAt p a x y) := by
    have e := modeInside p (a,line) o
    unfold Supported at *
    rw [changeAt,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,h,e]
theorem supportStep {x : Layers p} (h : ∀ r, Supported p (x r)) (r : Mark) : Supported p (step p k d x r) :=
    supportWrite p true (supportWrite p false (supportTick p k d (h r)))

/-! Carry record r by native translation, rank r places along the spine, and add inside one Ω vector. -/
def carry (j : TreeN) (x : H p) := UnaryPath.iterate (U p) j x
def lower : TreeN → H p → H p
    | [],x => x
    | _::j,x => lower j (V p x)
theorem lowerCarry (j : TreeN) (x : H p) : lower p j (carry p j x) = x := by
    induction j with
    | nil => rfl
    | cons i j ih =>
        cases i
        change lower p j (V p (U p (carry p j x))) = x
        rw [p3sel_transport_right_inverse,ih]
theorem carryPair (j : TreeN) (x y : H p) : B p (carry p j x) (carry p j y) = B p x y := by
    induction j with
    | nil => rfl
    | cons i j ih =>
        cases i
        change B p (U p (carry p j x)) (U p (carry p j y)) = _
        rw [p3sel_transport_pair,ih]
theorem carryZero (j : TreeN) : carry p j (Z p) = Z p := by
    induction j with
    | nil => rfl
    | cons i j ih =>
        cases i
        change U p (carry p j (Z p)) = _
        rw [ih,p3ar_transport_zero]
theorem placed (j : TreeN) {x : H p} (h : Supported p x) : P p (home j) (carry p j x) = carry p j x := by
    induction j with
    | nil => exact h
    | cons i j ih =>
        cases i
        change P p (home (s j)) (U p (carry p j x)) = U p (carry p j x)
        rw [← carried,ih]
theorem fetched (j : TreeN) (x : H p) : P p (home o) (lower p j x) = lower p j (P p (home j) x) := by
    induction j generalizing x with
    | nil => rfl
    | cons i j ih =>
        cases i
        change P p (home o) (lower p j (V p x)) = lower p j (V p (P p (home (s j)) x))
        have e := carried p j (V p x)
        have f : U p (V p x) = x := p3sel_transport_inverse TreeZ.oneZ p x
        rw [f] at e
        rw [ih,← e,p3sel_transport_right_inverse]
theorem raised (j : TreeN) (x : H p) : carry p j (lower p j x) = x := by
    induction j generalizing x with
    | nil => rfl
    | cons i j ih =>
        cases i
        change U p (carry p j (lower p j (V p x))) = x
        rw [ih]
        exact p3sel_transport_inverse TreeZ.oneZ p x

theorem strangers {r q : Mark} (h : r ≠ q) {x y : H p} (hx : Supported p x) (hy : Supported p y) :
    B p (carry p (rank r) x) (carry p (rank q) y) = 𝟘 := by
    have f (j m : TreeN) {x y : H p} (hx : Supported p x) (hy : Supported p y) :
        B p (carry p j x) (carry p (above j m) y) = 𝟘 := apart p j m (placed p _ hx) (placed p _ hy)
    have g (j m : TreeN) {x y : H p} (hx : Supported p x) (hy : Supported p y) :
        B p (carry p (above j m) x) (carry p j y) = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans (f j m hy hx)
    cases r <;> cases q
    · exact absurd rfl h
    · exact f o o hx hy
    · exact f o (s o) hx hy
    · exact f o (s (s o)) hx hy
    · exact g o o hx hy
    · exact absurd rfl h
    · exact f (s o) o hx hy
    · exact f (s o) (s o) hx hy
    · exact g o (s o) hx hy
    · exact g (s o) o hx hy
    · exact absurd rfl h
    · exact f (s (s o)) o hx hy
    · exact g o (s (s o)) hx hy
    · exact g (s o) (s o) hx hy
    · exact g (s (s o)) o hx hy
    · exact absurd rfl h
def combine (x : Layers p) : H p :=
    A p (A p (carry p (rank idle) (x idle)) (carry p (rank onlyA) (x onlyA)))
        (A p (carry p (rank onlyB) (x onlyB)) (carry p (rank Mark.both) (x Mark.both)))
theorem spread (x : Layers p) (u : H p) :
    B p u (combine p x) = total fun r => B p u (carry p (rank r) (x r)) := by
    unfold combine total
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
theorem alone {f : Mark → F} (q : Mark) (h : ∀ r, r ≠ q → f r = 𝟘) : total f = f q := by
    unfold total
    cases q
    · rw [h onlyA (by decide),h onlyB (by decide),h Mark.both (by decide),add_zero,add_zero,add_zero]
    · rw [h idle (by decide),h onlyB (by decide),h Mark.both (by decide),add_zero,add_zero,zero_add]
    · rw [h onlyA (by decide),h idle (by decide),h Mark.both (by decide),add_zero,add_zero,zero_add]
    · rw [h onlyA (by decide),h onlyB (by decide),h idle (by decide),add_zero,zero_add,zero_add]
/-- Record r is the regional projection of one Ω vector onto the r-th translated region. -/
theorem record {x : Layers p} (h : ∀ r, Supported p (x r)) (q : Mark) :
    P p (home (rank q)) (combine p x) = carry p (rank q) (x q) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,spread,alone q]
    · rw [omegaHaarCompletion_reminimize_selfAdjoint,placed p _ (h q)]
    intro r g
    have e : P p (home (rank q)) u = carry p (rank q) (lower p (rank q) (P p (home (rank q)) u)) := (raised p _ _).symm
    rw [e]
    refine strangers p (Ne.symm g) ?_ (h r)
    unfold Supported
    rw [fetched,omegaHaarCompletion_reminimize_idem]
def separate (y : H p) : Layers p := fun r => lower p (rank r) (P p (home (rank r)) y)
theorem separated (y : H p) (r : Mark) : Supported p (separate p y r) := by
    unfold Supported separate
    rw [fetched,omegaHaarCompletion_reminimize_idem]
theorem recovered {x : Layers p} (h : ∀ r, Supported p (x r)) : separate p (combine p x) = x := by
    funext r
    rw [separate,record p h,lowerCarry]
theorem gramLayers {x : Layers p} (h : ∀ r, Supported p (x r)) (y : H p) :
    B p y (combine p x) = total fun r => B p (separate p y r) (x r) := by
    rw [spread]
    refine congrArg total (funext fun r => ?_)
    rw [← placed p (rank r) (h r),← omegaHaarCompletion_reminimize_selfAdjoint]
    unfold separate
    conv => lhs; rw [← raised p (rank r) (P p (home (rank r)) y)]
    exact carryPair p _ _ _

/-- One autonomous map of Ω. Outside the four regions it does nothing. -/
def evolve (y : H p) : H p :=
    A p (combine p (step p k d (separate p y))) (D p y (combine p (separate p y)))
theorem evolveCombine {x : Layers p} (h : ∀ r, Supported p (x r)) :
    evolve p k d (combine p x) = combine p (step p k d x) := by
    rw [evolve,recovered p h,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,omegaHaarCompletion_add_zero]
theorem seedWhole (x : H p) : combine p (seed p x) = x := by
    change A p (A p x (carry p _ (Z p))) (A p (carry p _ (Z p)) (carry p _ (Z p))) = x
    rw [carryZero,carryZero,carryZero,omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero,
      omegaHaarCompletion_add_zero]
theorem supportOrbit {x : H p} (h : Supported p x) (n : TreeN) (r : Mark) : Supported p (orbit p k d x n r) := by
    induction n generalizing r with
    | nil => cases r <;> first | exact h | exact omegaHaarCompletion_reminimize_zero p _
    | cons i n ih => cases i; exact supportStep p k d ih r
theorem orbitWhole {x : H p} (h : Supported p x) (n : TreeN) :
    UnaryPath.iterate (evolve p k d) n x = combine p (orbit p k d x n) := by
    induction n with
    | nil => exact (seedWhole p x).symm
    | cons i n ih =>
        cases i
        change evolve p k d (UnaryPath.iterate (evolve p k d) n x) = _
        rw [ih,evolveCombine p k d (supportOrbit p k d h n)]
        rfl
/-- The region for the double record stays empty at every time. -/
theorem doubleEmpty {x : H p} (h : Supported p x) (n : TreeN) :
    P p (home (rank Mark.both)) (UnaryPath.iterate (evolve p k d) n x) = Z p := by
    rw [orbitWhole p k d h,record p (supportOrbit p k d h n),(allTimes p k d x n).2.2,carryZero]
/-- The regional response energy of record a is the accumulated squared amplitude at its mouth. -/
theorem regionalEnergy {x : H p} (h : Supported p x) (a : Bool) (n : TreeN) :
    wt p (P p (home (rank (flag a))) (UnaryPath.iterate (evolve p k d) n x)) =
      historySum (signal p k d x a) n := by
    rw [orbitWhole p k d h,record p (supportOrbit p k d h n),wt,carryPair]
    exact accumulated p k d x a n
theorem layerWeight (x : Layers p) : total (fun r => wt p (step p k d x r)) = total fun r => wt p (x r) := by
    unfold step
    rw [gateWeight,gateWeight]
    simp only [advance,wt,iso]
theorem wholeWeight {x : Layers p} (h : ∀ r, Supported p (x r)) :
    wt p (combine p x) = total fun r => wt p (x r) := by
    unfold wt
    rw [gramLayers p h,recovered p h]
theorem balance (y : H p) : wt p (evolve p k d y) = wt p y := by
    let u := combine p (separate p y)
    let v := combine p (step p k d (separate p y))
    let r := D p y u
    have cross {x : Layers p} (h : ∀ q, Supported p (x q)) : B p (combine p x) r = 𝟘 := by
        have e : B p (combine p x) y = B p (combine p x) u := by
            rw [omegaHaarCompletion_pair_comm p _ y,omegaHaarCompletion_pair_comm p _ u,
              gramLayers p h,gramLayers p h,recovered p (separated p y)]
        rw [omegaHaarCompletion_pair_difference_right,e,add_neg_cancel]
    have sum {c : H p} (h : B p c r = 𝟘) : wt p (A p c r) = wt p c + wt p r := by
        unfold wt
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
          h,omegaHaarCompletion_pair_comm p r c,h,add_zero,zero_add]
    have back : A p u r = y := by
        apply omegaHaarCompletion_pair_ext p
        intro w
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,add_comm,add_assoc,
          add_comm (-_),add_neg_cancel,add_zero]
    have e : wt p v = wt p u := by
        rw [wholeWeight p (supportStep p k d (separated p y)),layerWeight,wholeWeight p (separated p y)]
    change wt p (A p v r) = _
    rw [sum (cross (supportStep p k d (separated p y))),e,← sum (cross (separated p y)),back]
/-- All starting vectors of the laboratory lie in the apparatus region. -/
theorem labInside (u v x y : F) : Supported p (lab p u v x y) := by
    have e (a : Bool) (u x : F) : Supported p (packet p a u x) := by
        have f (i : Channel) := modeInside p i o
        unfold Supported at *
        rw [packet,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_reminimize_scale,f,f]
    unfold Supported at *
    rw [lab,omegaHaarCompletion_reminimize_add,e,e]
/-- The delayed experiment inside Ω: the double region is empty while both supplies pay. -/
theorem delayedInside :
    let x := lab p 𝟙 𝟙 𝟙 𝟘
    let t := partialB Source.two
    let y := device p 𝟙 t x
    Paid p x y true ∧ Paid p y (device p 𝟙 t y) false ∧
      ∀ n, P p (home (rank Mark.both)) (UnaryPath.iterate (evolve p 𝟙 t) n x) = Z p :=
    ⟨(twoDebits p).1,(twoDebits p).2.1,fun n => doubleEmpty p _ _ (labInside p _ _ _ _) n⟩
end CNNA.Traces.LayerCheck
