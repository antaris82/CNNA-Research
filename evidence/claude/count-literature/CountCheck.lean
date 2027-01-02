import LayerCheck
open CNNA.Powered CNNA.Powered.Arm
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.Traces.CountCheck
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
local notation "one" => TreeZ.oneZ
local notation "zer" => TreeZ.zeroZ
open CNNA.Wave CNNA.Wave.RegisterCheck CNNA.Wave.RegisterCheck.Mark LayerCheck
variable (p : N) (k : F) (d : Bool → F)

/-! A two-sided count. Passing either mouth moves the amplitude from count c to count c+1. -/
theorem byMouth (a : Bool) (x : H p) {y z : H p} (h : mouth p a y = mouth p a z) :
    changeAt p a x y = changeAt p a x z := by rw [changeAt,changeAt,h]
theorem restore (a : Bool) (x y : H p) {z : H p} (h : mouth p a z = mouth p a x) :
    changeAt p a (changeAt p a x y) z = x := by
    rw [byMouth p a _ (h.trans (hit p a y x).symm),twice]
theorem lessMore (c : TreeZ) : c + -one + one = c := by
    rw [add_assoc,add_comm (-one),add_neg_cancel,add_zero]
theorem moreLess (c : TreeZ) : c + one + -one = c := by rw [add_assoc,add_neg_cancel,add_zero]
abbrev Counts := TreeZ → H p
def push (a : Bool) (x : Counts p) : Counts p := fun c => changeAt p a (x c) (x (c + -one))
def pull (a : Bool) (x : Counts p) : Counts p := fun c => changeAt p a (x c) (x (c + one))
theorem pullPush (a : Bool) (x : Counts p) : pull p a (push p a x) = x := by
    funext c
    apply restore
    rw [push,hit,moreLess]
theorem pushPull (a : Bool) (x : Counts p) : push p a (pull p a x) = x := by
    funext c
    apply restore
    rw [pull,hit,lessMore]
def countStep (x : Counts p) : Counts p := push p true (push p false (fun c => tick p k d (x c)))
def countBack (x : Counts p) : Counts p :=
    fun c => reverseTick p k d (pull p false (pull p true x) c)
theorem countUndo (x : Counts p) : countBack p k d (countStep p k d x) = x := by
    funext c
    rw [countBack,countStep,pullPush,pullPush]
    exact (inverse p k d (x c)).1
theorem countRedo (x : Counts p) : countStep p k d (countBack p k d x) = x := by
    have e : (fun c => tick p k d (countBack p k d x c)) = pull p false (pull p true x) :=
        funext fun c => (inverse p k d _).2
    rw [countStep,e,pushPull,pushPull]

theorem tickAdd (x y : H p) : tick p k d (A p x y) = A p (tick p k d x) (tick p k d y) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    have e (v : H p) : B p u (tick p k d v) = B p (reverseTick p k d u) v := by
        have f := iso p k d (reverseTick p k d u) v
        rw [(inverse p k d u).2] at f
        exact f
    rw [omegaHaarCompletion_pair_add_right,e,e,e,omegaHaarCompletion_pair_add_right]
def start (x : H p) : Counts p := fun c => if c = zer then x else Z p
def counted (x : H p) (n : TreeN) := UnaryPath.iterate (countStep p k d) n (start p x)
/-- At every time: count 0 is the unmarked part, count 1 is A plus B, every other count is empty. -/
theorem countAgrees (x : H p) (n : TreeN) :
    counted p k d x n zer = orbit p k d x n idle ∧
    counted p k d x n one = A p (orbit p k d x n onlyA) (orbit p k d x n onlyB) ∧
    ∀ c, c ≠ zer → c ≠ one → counted p k d x n c = Z p := by
    have z (i : Bool) : mouth p i (Z p) = 𝟘 := omegaHaarCompletion_pair_zero_right p _
    induction n with
    | nil =>
        refine ⟨?_,?_,fun c h _ => ?_⟩
        · change (if zer = zer then x else Z p) = x
          exact ite_eq_left rfl
        · change (if one = zer then x else Z p) = A p (Z p) (Z p)
          rw [omegaHaarCompletion_add_zero]
          exact ite_eq_right (by decide)
        · change (if c = zer then x else Z p) = Z p
          exact ite_eq_right h
    | cons i n ih =>
        cases i
        obtain ⟨h0,h1,h2⟩ := ih
        have safe := allTimes p k d x n
        let y : Counts p := fun c => tick p k d (counted p k d x n c)
        let q := advance p k d (orbit p k d x n)
        have y0 : y zer = q idle := congrArg (tick p k d) h0
        have y1 : y one = A p (q onlyA) (q onlyB) := (congrArg (tick p k d) h1).trans (tickAdd p k d _ _)
        have y2 (c : TreeZ) (f : c ≠ zer) (g : c ≠ one) : y c = Z p :=
            (congrArg (tick p k d) (h2 c f g)).trans (vacuum p k d)
        have ma (i : Bool) : mouth p i (q onlyA) = 𝟘 := (confined p k d safe.1).2 i
        have mb (i : Bool) : mouth p i (q onlyB) = 𝟘 := (confined p k d safe.2.1).2 i
        have m (i : Bool) (c : TreeZ) (f : c ≠ zer) : mouth p i (y c) = 𝟘 := by
            by_cases g : c = one
            · rw [g,y1]
              change B p _ _ = _
              rw [omegaHaarCompletion_pair_add_right]
              change mouth p i (q onlyA) + mouth p i (q onlyB) = _
              rw [ma,mb,add_zero]
            · rw [y2 c f g,z]
        have t (c : TreeZ) : mouth p true (push p false y c) = mouth p true (y c) :=
            miss p false _ _ (j := (true,line)) (by decide) o
        change push p true (push p false y) zer = orbit p k d x (s n) idle ∧
          push p true (push p false y) one = A p (orbit p k d x (s n) onlyA) (orbit p k d x (s n) onlyB) ∧
          ∀ c, c ≠ zer → c ≠ one → push p true (push p false y) c = Z p
        refine ⟨?_,?_,?_⟩
        · have l : zer + -one ≠ zer := by decide
          have e : orbit p k d x (s n) idle =
              changeAt p true (changeAt p false (q idle) (q onlyA)) (changeAt p false (q onlyB) (q Mark.both)) := rfl
          have r : mouth p true (changeAt p false (q onlyB) (q Mark.both)) = 𝟘 :=
              (miss p false _ _ (j := (true,line)) (by decide) o).trans (mb true)
          rw [e,push,byMouth p true _ (((t _).trans (m true _ l)).trans r.symm),push,
            byMouth p false _ ((m false _ l).trans (ma false).symm),y0]
        · have l : one + -one = zer := by decide
          have ea := branch p k d x n false
          have eb := branch p k d x n true
          change orbit p k d x (s n) onlyA = changeAt p false (q onlyA) (q idle) at ea
          change orbit p k d x (s n) onlyB = changeAt p true (q onlyB) (q idle) at eb
          have g : push p true (push p false y) one =
              changeAt p true (changeAt p false (y one) (y zer)) (y zer) := by
              rw [push,l,byMouth p true _ (t zer)]
              exact congrArg (fun w => changeAt p true w (y zer)) (by rw [push,l])
          rw [g,ea,eb,y0,y1]
          apply omegaHaarCompletion_pair_ext p
          intro u
          have mt : mouth p true (changeAt p false (A p (q onlyA) (q onlyB)) (q idle)) = 𝟘 := by
              refine (miss p false _ _ (j := (true,line)) (by decide) o).trans ?_
              rw [← y1]; exact m true one (by decide)
          have mf : mouth p false (A p (q onlyA) (q onlyB)) = 𝟘 := by
              rw [← y1]; exact m false one (by decide)
          rw [evaluation,evaluation,mt,mf,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            evaluation,evaluation,ma,mb,add_assoc,add_assoc,add_assoc]
          refine congrArg _ ?_
          rw [← add_assoc,← add_assoc,add_comm (B p u (q onlyB))]
        · intro c f g
          have l : c + -one ≠ zer := by
              intro e
              apply g
              rw [← lessMore c,e]
              decide
          have a1 : push p false y c = Z p := by
              rw [push,y2 c f g]
              exact same p false ((m false _ l).trans (z false).symm)
          rw [push,a1]
          exact same p true (((t _).trans (m true _ l)).trans (z true).symm)
/-- A second count needs a second passage of the mouth: start one record later. -/
theorem countShift (x : Counts p) (c : TreeZ) :
    countStep p k d (fun j => x (j + -one)) c = countStep p k d x (c + -one) := rfl

/-- Every passage counts once, at either mouth and whatever was counted before. Two visits of one
mouth therefore give count two; the count alone does not say that two stations were involved. -/
theorem passage (i : Bool) (x : Counts p) (c : TreeZ) :
    mouth p i (countStep p k d x (c + one)) = mouth p i (tick p k d (x c)) := by
    cases i
    · have f : mouth p false (countStep p k d x (c + one)) =
          mouth p false (push p false (fun c => tick p k d (x c)) (c + one)) :=
          miss p true _ _ (j := (false,line)) (by decide) o
      rw [f,push,hit,moreLess]
    · rw [countStep,push,hit,moreLess]
      exact miss p false _ _ (j := (true,line)) (by decide) o

/-! The embedded map of LayerCheck has a two-sided inverse on all of Ω. -/
theorem supportReverse {x : H p} (h : Supported p x) : Supported p (reverseTick p k d x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    have f : Outside p (D p y (P p (home o) y)) := by
        unfold Outside
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have e : B p (D p y (P p (home o) y)) (reverseTick p k d x) = 𝟘 := by
        rw [← iso p k d,untouched p k d f,(inverse p k d x).2,← h,← omegaHaarCompletion_reminimize_selfAdjoint,f,
          omegaHaarCompletion_pair_zero_left]
    rw [omegaHaarCompletion_pair_difference_left] at e
    rw [← omegaHaarCompletion_reminimize_selfAdjoint]
    exact (even e).symm
theorem supportBack {x : Layers p} (h : ∀ r, Supported p (x r)) (r : Mark) : Supported p (backStep p k d x r) :=
    supportReverse p k d (supportWrite p false (supportWrite p true (h r)))
def along (T : Layers p → Layers p) (y : H p) : H p :=
    A p (combine p (T (separate p y))) (D p y (combine p (separate p y)))
theorem alongSeparate {T : Layers p → Layers p} (h : ∀ x : Layers p, (∀ r, Supported p (x r)) → ∀ r, Supported p (T x r))
      (y : H p) : separate p (along p T y) = T (separate p y) := by
    funext r
    have e := separated p y
    have f : P p (home (rank r)) (D p y (combine p (separate p y))) = Z p := by
        rw [omegaHaarCompletion_reminimize_difference,record p e]
        apply (omegaHaarCompletion_difference_zero_iff p _ _).mpr
        exact (raised p (rank r) _).symm
    unfold along
    rw [LayerCheck.separate,omegaHaarCompletion_reminimize_add,f,omegaHaarCompletion_add_zero,record p (h _ e),lowerCarry]
theorem alongInverse {T V : Layers p → Layers p}
      (h : ∀ x : Layers p, (∀ r, Supported p (x r)) → ∀ r, Supported p (T x r))
      (i : ∀ x, V (T x) = x) (y : H p) : along p V (along p T y) = y := by
    have e := alongSeparate p h y
    have f : along p V (along p T y) = A p (combine p (separate p y))
        (D p (along p T y) (combine p (T (separate p y)))) := by rw [along,e,i]
    rw [f]
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold along
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_difference_right]
    generalize B p w (combine p (separate p y)) = a
    generalize B p w (combine p (T (separate p y))) = b
    rw [add_comm b,add_assoc (B p w y + -a),add_neg_cancel,add_zero,add_comm,add_assoc,add_comm (-a),
      add_neg_cancel,add_zero]
def retreat := along p (backStep p k d)
theorem evolveInverse (y : H p) :
    retreat p k d (evolve p k d y) = y ∧ evolve p k d (retreat p k d y) = y :=
    ⟨alongInverse p (fun _ h => supportStep p k d h) (undoStep p k d) y,
     alongInverse p (fun _ h => supportBack p k d h) (redoStep p k d) y⟩
end CNNA.Traces.CountCheck
