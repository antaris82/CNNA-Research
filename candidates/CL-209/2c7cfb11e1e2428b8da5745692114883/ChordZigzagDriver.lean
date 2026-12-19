import ChordFiveCycle

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordZigzagDriver
open ParallelClockWord ChordFiveCycle ChordPartitionMemory
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Q" => QStar
local notation "C" => LocalStar.countL

def copies {X : Type} (x : X) : TreeN → List X
  | [] => []
  | _::n => x::copies x n

theorem copies_count {X : Type} (x : X) (n : TreeN) : C (copies x n) = n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      cases c
      change s (C (copies x n)) = s n
      rw [ih]

theorem copies_add {X : Type} (x : X) (m n : TreeN) :
    copies x (m+n) = copies x m ++ copies x n := by
  induction m with
  | nil => rfl
  | cons c m ih => change x::copies x (m+n) = x::(copies x m ++ copies x n); rw [ih]

theorem count_append {X : Type} (xs ys : List X) : C (xs++ys) = C xs + C ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change s (C (xs++ys)) = s (C xs+C ys); rw [ih]

def reverseBlock (b : Block) : Block :=
  ⟨b.outer,b.right,b.left,b.right_le,b.left_le⟩

theorem double_reverse (p : N) (b : Block) (x : H p) :
    double p (reverseBlock b) (double p b x) = x := by
  unfold double ParallelClockWord.single reverseBlock
  rw [omegaHaarCompletion_responseStep_inverse,omegaHaarCompletion_responseStep_inverse]

theorem run_append (p : N) (xs ys : List Block) (x : H p) :
    run p (xs++ys) x = run p xs (run p ys x) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [List.cons_append,run_cons,run_cons,ih]

theorem run_copies (p : N) (b : Block) (n : TreeN) (x : H p) :
    run p (copies b n) x = repeatOp (double p b) n x := by
  induction n with
  | nil => rfl
  | cons c n ih => rw [copies,run_cons,repeatOp,ih]

theorem repeat_slide (p : N) (f : H p → H p) (n : TreeN) (x : H p) :
    repeatOp f (s n) x = repeatOp f n (f x) := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      cases c
      change f (repeatOp f (s n) x) = f (repeatOp f n (f x))
      rw [ih]

theorem reverse_repeat_left (p : N) (b : Block) (n : TreeN) (x : H p) :
    repeatOp (double p (reverseBlock b)) n (repeatOp (double p b) n x) = x := by
  induction n generalizing x with
  | nil => rfl
  | cons c n ih =>
      cases c
      change repeatOp (double p (reverseBlock b)) (s n) (repeatOp (double p b) (s n) x) = x
      rw [repeat_slide p (double p b) n x]
      change double p (reverseBlock b)
        (repeatOp (double p (reverseBlock b)) n (repeatOp (double p b) n (double p b x))) = x
      rw [ih,double_reverse]

structure Move where
  forward : Bool
  rounds : TreeN

def twice : TreeN := twoCount
def shoulder : TreeN := s (arity*fourCount*twice+twice)
def reach : TreeN := s (shoulder*twice)

def plan : List Move :=
  copies ⟨true,twice⟩ shoulder ++ [⟨true,TreeN.one⟩] ++
    copies ⟨false,twice⟩ shoulder ++ [⟨false,TreeN.one⟩]

theorem plan_slots : C plan = cycleBlocks := rfl

def movingBlock (b : Block) (m : Move) : Block :=
  if m.forward then b else reverseBlock b

theorem moving_outer (b : Block) (m : Move) : (movingBlock b m).outer = b.outer := by
  cases m with
  | mk forward rounds => cases forward <;> rfl

def driver (b : Block) : List Move → List Block
  | [] => []
  | m::ms => driver b ms ++ copies (movingBlock b m) m.rounds

theorem driver_append (b : Block) (xs ys : List Move) :
    driver b (xs++ys) = driver b ys ++ driver b xs := by
  induction xs with
  | nil => rw [List.nil_append,driver,List.append_nil]
  | cons m xs ih => rw [List.cons_append,driver,driver,ih,List.append_assoc]

theorem driver_uniform (b : Block) (m : Move) (n : TreeN) :
    driver b (copies m n) = copies (movingBlock b m) (n*m.rounds) := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      cases c
      change driver b (copies m n) ++ copies (movingBlock b m) m.rounds = _
      rw [ih,← copies_add]
      change copies (movingBlock b m) (n*m.rounds + m.rounds) =
        copies (movingBlock b m) (s n*m.rounds)
      rw [TreeN.succ_mul,TreeN.add_comm (n*m.rounds)]

theorem driver_plan (b : Block) :
    driver b plan = copies (reverseBlock b) reach ++ copies b reach := by
  unfold plan reach
  rw [driver_append,driver_append,driver_append,driver_uniform,driver_uniform]
  change ([reverseBlock b] ++ copies (reverseBlock b) (shoulder*twice)) ++
    ([b] ++ copies b (shoulder*twice)) =
    copies (reverseBlock b) (s (shoulder*twice)) ++ copies b (s (shoulder*twice))
  rfl

theorem driver_return (p : N) (b : Block) (x : H p) : run p (driver b plan) x = x := by
  rw [driver_plan,run_append,run_copies,run_copies,reverse_repeat_left]

theorem driver_cost (b : Block) :
    C (primitiveCuts (driver b plan)) = (reach+reach)*fourCuts := by
  rw [exact_primitive_cut_count,driver_plan,count_append,copies_count,copies_count]

def schedule (b d : Block) (t : Q) : List Move → List Block
  | [] => []
  | m::ms => schedule b d (t+𝟙) ms ++
      (copies d (increment reference t 𝟙) ++ copies (movingBlock b m) m.rounds)

theorem run_copies_off (p : N) (b c : Block) (h : apart b c) (n : TreeN) (x : H p)
    (hx : inBlock p c x) : run p (copies b n) x = x := by
  induction n with
  | nil => rfl
  | cons d n ih => rw [copies,run_cons,ih,double_off p b c h x hx]

theorem run_copies_keeps (p : N) (b : Block) (n : TreeN) (x : H p)
    (hx : inBlock p b x) : inBlock p b (run p (copies b n) x) := by
  induction n with
  | nil => exact hx
  | cons c n ih => rw [copies,run_cons]; exact double_keeps p b _ ih

theorem schedule_driver (p : N) (b d : Block) (hd : apart d b) (t : Q) (ms : List Move)
    (x : H p) (hx : inBlock p b x) : run p (schedule b d t ms) x = run p (driver b ms) x := by
  induction ms generalizing t x with
  | nil => rfl
  | cons m ms ih =>
      have hkeep : inBlock p b (run p (copies (movingBlock b m) m.rounds) x) := by
        have h₀ : inBlock p (movingBlock b m) x := by
          unfold inBlock at hx ⊢
          rwa [moving_outer]
        have h₁ := run_copies_keeps p (movingBlock b m) m.rounds x h₀
        unfold inBlock at h₁ ⊢
        rwa [moving_outer] at h₁
      rw [schedule,driver,run_append,run_append,run_append,run_copies_off p d b hd _ _ hkeep]
      exact ih (t+𝟙) _ hkeep

theorem schedule_data (p : N) (b d : Block) (hd : apart b d) (t : Q)
    (ht : 𝟘 ≤ t) (ms : List Move) (x : H p) (hx : inBlock p d x) :
    run p (schedule b d t ms) x =
      run p (copies d (increment reference t (natCast (C ms)))) x := by
  induction ms generalizing t x with
  | nil =>
      change x = run p (copies d (increment reference t 𝟘)) x
      rw [increment_zero]
      rfl
  | cons m ms ih =>
      have hm : apart (movingBlock b m) d := by
        unfold apart at hd ⊢
        rwa [moving_outer]
      rw [schedule,run_append,run_append,run_copies_off p _ d hm _ _ hx,
        ih (t+𝟙) (add_nonnegative ht TOField.zero_le_one) _ (run_copies_keeps p d _ x hx),
        ← run_append,← copies_add,TreeN.add_comm,
        increment_compose reference t 𝟙 (natCast (C ms)) ht TOField.zero_le_one
          (TOField.natCast_nonneg _)]
      change _ = run p (copies d (increment reference t (natCast (TreeN.one+C ms)))) x
      rw [TOField.natCast_add,TOField.natCast_one]

theorem schedule_round_count (b d : Block) (ms : List Move) (t : Q) (ht : 𝟘 ≤ t) :
    C (schedule b d t ms) = C (driver b ms) + increment reference t (natCast (C ms)) := by
  induction ms generalizing t with
  | nil =>
      change o = o+increment reference t 𝟘
      rw [increment_zero]
      rfl
  | cons m ms ih =>
      rw [schedule,driver,count_append,count_append,count_append,
        ih (t+𝟙) (add_nonnegative ht TOField.zero_le_one)]
      change C (driver b ms) + increment reference (t+𝟙) (natCast (C ms)) +
          (C (copies d (increment reference t 𝟙))+C (copies (movingBlock b m) m.rounds)) =
        C (driver b ms)+C (copies (movingBlock b m) m.rounds) +
          increment reference t (natCast (TreeN.one+C ms))
      rw [copies_count,TOField.natCast_add,TOField.natCast_one,
        ← increment_compose reference t 𝟙 (natCast (C ms)) ht TOField.zero_le_one
          (TOField.natCast_nonneg _)]
      simp only [TreeN.add_assoc,TreeN.add_comm,TreeN.add_left_comm]

theorem signed_cycle_cost (b d : Block) (t : Q) (ht : 𝟘 ≤ t) :
    C (primitiveCuts (schedule b d t plan)) = ((reach+reach)+cycleRounds)*fourCuts := by
  rw [exact_primitive_cut_count,schedule_round_count b d plan t ht,driver_plan,
    count_append,copies_count,copies_count,plan_slots,cycle_increment_at_any_offset t ht]


theorem actual_signed_cycle (p : N) (b d : Block) (h : apart b d) (t : Q) (ht : 𝟘 ≤ t)
    (x y : H p) (hx : inBlock p b x) (hy : inBlock p d y) :
    p3psWord p (primitiveCuts (schedule b d t plan)) x = x ∧
    p3psWord p (primitiveCuts (schedule b d t plan)) y = repeatOp (double p d) cycleRounds y := by
  constructor
  · rw [primitive_cuts_evaluate,schedule_driver p b d (apart_symm h) t plan x hx,driver_return]
  · rw [primitive_cuts_evaluate,schedule_data p b d h t ht plan y hy,plan_slots,
      cycle_increment_at_any_offset t ht,run_copies]

end LocalStar.Rootless.ChordZigzagDriver
