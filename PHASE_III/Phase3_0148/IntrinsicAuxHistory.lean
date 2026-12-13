import TreeAnalysis.RationalOrder
import TreeAnalysis.RealQuotient
import TreeNumbers.PathOrder

namespace IntrinsicAuxHistory

open CSR CRing TField

variable {A : Type} [CRing A]

def tick (extra : TreeN) : Bool × TreeN → Bool × TreeN
  | (b, []) => (!b, extra)
  | (b, _::r) => (b,r)

def run (extra : TreeN) : TreeN → Bool × TreeN → Bool × TreeN
  | [], s => s
  | _::n, s => run extra n (tick extra s)

def phase (extra t : TreeN) : Bool := (run extra t (false,extra)).1

def complement (s : Bool × TreeN) : Bool × TreeN := (!s.1,s.2)

theorem tick_complement (k : TreeN) (s : Bool × TreeN) :
    tick k (complement s) = complement (tick k s) := by
  obtain ⟨b,r⟩ := s
  cases r <;> rfl

theorem run_complement (k n : TreeN) (s : Bool × TreeN) :
    run k n (complement s) = complement (run k n s) := by
  induction n generalizing s with
  | nil => rfl
  | cons u n ih =>
    change run k n (tick k (complement s)) = complement (run k n (tick k s))
    rw [tick_complement,ih]

theorem run_add (k a b : TreeN) (s : Bool × TreeN) :
    run k (a+b) s = run k b (run k a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons u a ih =>
    cases u
    change run k (a+b) (tick k s) = run k b (run k a (tick k s))
    exact ih _

theorem run_down (k n : TreeN) (b : Bool) : run k n (b,n) = (b,TreeN.zero) := by
  induction n with
  | nil => rfl
  | cons u n ih => exact ih

theorem run_turn (k : TreeN) (b : Bool) :
    run k (TreeN.succ k) (b,k) = (!b,k) := by
  have he : k+TreeN.one = TreeN.succ k := by
    change k + TreeN.succ TreeN.zero = _
    rw [TreeN.add_succ,TreeN.add_zero]
  rw [← he,run_add,run_down]
  rfl

theorem phase_period (k t : TreeN) :
    phase k (t+TreeN.succ k) = !(phase k t) := by
  unfold phase
  rw [TreeN.add_comm,run_add,run_turn]
  change (run k t (complement (false,k))).1 = _
  rw [run_complement]
  rfl

def signed (b : Bool) (x : A) : A := if b then -x else x

def auxInput (k : TreeN) (e : TreeN → A) (t : TreeN) : A := signed (phase k t) (e t)

def delay (e : TreeN → A) : TreeN → TreeN → A
  | [], t => e t
  | _::_, [] => 𝟘
  | _::k, _::t => delay e k t

theorem delay_after (e : TreeN → A) (K t : TreeN) :
    delay e K (t+K) = e t := by
  induction K with
  | nil =>
    change e (t + TreeN.zero) = e t
    rw [TreeN.add_zero]
  | cons u K ih =>
    rw [UnaryPath.cons_eq_extend u,TreeN.add_succ]
    exact ih

theorem delay_before (e : TreeN → A) (K t : TreeN) (h : TreeN.PathLT t K) :
    delay e K t = 𝟘 := by
  induction h with
  | zero_lt j => rfl
  | succ_lt a b h ih => exact ih

theorem delay_auxInput (k : TreeN) (e : TreeN → A) (t : TreeN) :
    delay (auxInput k e) (TreeN.succ k) t =
      signed (!(phase k t)) (delay e (TreeN.succ k) t) := by
  rcases TreeN.le_or_lt (TreeN.succ k) t with h | h
  · obtain ⟨j,hj⟩ := TreeN.exists_of_le h
    rw [hj,TreeN.add_comm (TreeN.succ k) j,delay_after,delay_after,phase_period]
    unfold auxInput
    rw [Bool.not_not]
  · rw [delay_before _ _ _ h,delay_before _ _ _ h]
    cases phase k t <;> simp only [signed,Bool.not_false,Bool.not_true,ite_true,ite_false,
      Bool.false_eq_true,CRing.neg_zero]

def mainPair (half a b : A) : A × A := (half*(a+b),half*(a + -b))
def auxPair (half a b : A) : A × A := (half*(a + -b),half*(a+b))
def read (ab : A×A) : A×A := (ab.1*ab.1,ab.2*ab.2)

theorem signed_pair (f : Bool) (half a b : A) :
    auxPair half (signed f a) (signed (!f) b) =
      let q := mainPair half a b
      (signed f q.1,signed f q.2) := by
  cases f
  · simp only [signed,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,auxPair,mainPair,CRing.neg_neg]
  · simp only [signed,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,auxPair,mainPair]
    rw [← CRing.mul_neg, ← CRing.mul_neg, CRing.neg_add, CRing.neg_add, CRing.neg_neg]

theorem read_signed (f : Bool) (q : A×A) : read (signed f q.1,signed f q.2) = read q := by
  cases f <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,read,CRing.neg_mul_neg]

theorem entry_read (half : A) (k : TreeN) (e : TreeN → A) (t : TreeN) :
    read (auxPair half (auxInput k e t) (delay (auxInput k e) (TreeN.succ k) t)) =
      read (mainPair half (e t) (delay e (TreeN.succ k) t)) := by
  rw [delay_auxInput,auxInput,signed_pair]
  exact read_signed _ _

end IntrinsicAuxHistory

#print axioms IntrinsicAuxHistory.phase_period
#print axioms IntrinsicAuxHistory.delay_auxInput
#print axioms IntrinsicAuxHistory.entry_read
