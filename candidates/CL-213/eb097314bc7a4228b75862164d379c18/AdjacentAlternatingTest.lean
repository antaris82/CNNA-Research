import ActualAdjacentMesh

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NativePhaseMetric CNNA.PaperFNativeSampling CNNA.NativePhaseLimit
open LocalStar.Rootless.SuccessorClock CNNA.ActualAdjacentMesh

namespace CNNA.AdjacentAlternatingTest

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "t" => omegaRealTwo
local notation "four" => (t*t)
local notation "r" => (fun b => ofQ (c109T b))

def stage (i : TreeN) : Stage := ⟨i,⟨o,TreeN.zero_lt_succ _⟩⟩

def pairs (a b : Stage) : TreeN → List Stage
  | [] => []
  | _ :: n => a :: b :: pairs a b n

def alternating (i : TreeN) : List Stage := pairs (stage i) (stage (s i)) (r248Arity i)

theorem pairs_floor (a b : Stage) (i n : TreeN)
    (ha : TreeN.PathLE i a.arityIndex) (hb : TreeN.PathLE i b.arityIndex) :
    ∀ z ∈ pairs a b n, TreeN.PathLE i z.arityIndex := by
  induction n with
  | nil =>
    intro z hz
    exact False.elim (List.not_mem_nil hz)
  | cons d n ih =>
    cases d
    intro z hz
    change z ∈ a :: b :: pairs a b n at hz
    cases List.mem_cons.mp hz with
    | inl he =>
      rw [he]
      exact ha
    | inr ht =>
      cases List.mem_cons.mp ht with
      | inl he =>
        rw [he]
        exact hb
      | inr htail => exact ih z htail

theorem alternating_floor (i : TreeN) : ∀ a ∈ alternating i, TreeN.PathLE i a.arityIndex :=
  pairs_floor _ _ i _ (TreeN.le_refl _) (TreeN.le_succ _)

theorem harmonic_pairs (a b : Stage) (n : TreeN) :
    harmonic (pairs a b n) = count n*(r a.arityIndex+r b.arityIndex) := by
  induction n with
  | nil =>
    change (𝟘 : F) = count o*(r a.arityIndex+r b.arityIndex)
    rw [count_zero,zero_mul]
  | cons d n ih =>
    cases d
    change r a.arityIndex+(r b.arityIndex+harmonic (pairs a b n)) =
      count (s n)*(r a.arityIndex+r b.arityIndex)
    rw [ih,count_succ,right_distrib,one_mul,add_assoc]

theorem harmonic_alternating_exact (i : TreeN) : harmonic (alternating i) = t + -r (s i) := by
  unfold alternating
  rw [harmonic_pairs]
  change ofQ (r249P i)*(ofQ (c109T i)+ofQ (c109T (s i))) = _
  rw [← ofQ_add,← ofQ_mul,left_distrib,c109_Pt]
  have hP : r249P i * c109T (s i) = 𝟙 + -c109T (s i) := by
    have h := c109_Pt (s i)
    change (𝟙+r249P i)*c109T (s i) = 𝟙 at h
    rw [right_distrib,one_mul] at h
    have he := congrArg (fun z : QStar => z + -c109T (s i)) h
    rw [add_assoc,add_comm (r249P i*c109T (s i)) (-c109T (s i)),← add_assoc,add_neg_cancel,zero_add] at he
    exact he
  rw [hP,← add_assoc,ofQ_add,ofQ_add,ofQ_one,ofQ_neg]
  rfl

theorem inverse_succ_zero : ConvergesTo (fun i => r (s i)) (𝟘 : F) := by
  intro k
  obtain ⟨j,hj⟩ := native_inverse_arity_converges k
  exact ⟨j,fun i hi => hj (s i) (TreeN.le_trans hi (TreeN.le_succ _))⟩

theorem alternating_harmonic_limit : ConvergesTo (fun i => harmonic (alternating i)) (t : F) := by
  have he := TreeR.converges_add (omegaRealConverges_constant (t : F)) (TreeR.converges_neg inverse_succ_zero)
  rw [neg_zero,add_zero] at he
  have h : (fun i => harmonic (alternating i)) = (fun i => t + -r (s i)) := by
    funext i
    exact harmonic_alternating_exact i
  rw [h]
  exact he

theorem alternating_read_limit (p : OmegaNode o) :
    ∃ l, PhaseLimit (four*t) l ∧ ConvergesTo (fun i =>
      (SuccessorClock.read p (stage i) (SuccessorClock.run p (stage i) (stage i)
        (alternating i) (SuccessorClock.chart p (stage i) U))).1) l :=
  actual_harmonic_read_limit p stage stage alternating t alternating_floor alternating_harmonic_limit

end CNNA.AdjacentAlternatingTest
