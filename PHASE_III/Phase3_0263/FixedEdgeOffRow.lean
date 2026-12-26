import Phase3_0263.FixedEdgePhaseLimit
import Phase3_0231.CL229OtherPower

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.FixedEdgeOffRow
open EdgeReturn StarCompression StarStride OtherPower FixedEdgeEntryLimit

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "E" => OmegaOrientedEdge o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "D" => r73HaarSqDist
local notation "U" => r163EdgeUnit
local notation "L" => TreeN.PathLE

def twiceIndex : TreeN → TreeN
  | .nil => o
  | .cons ⟨⟩ n => s (s (twiceIndex n))

def action (p : N) (q w r : TreeN → TreeN) (n : TreeN) (x : H p) :=
  UnaryPath.iterate (block p (q n) (w n)) (r n) x

theorem iterate_even (p : N) (q w n : TreeN) (x : H p) :
    UnaryPath.iterate (block p q w) n x = orbit p q w (twiceIndex n) x := by
  induction n with
  | nil => rfl
  | cons h n ih =>
    cases h
    change turn p q w (turn p q w (UnaryPath.iterate (block p q w) n x)) =
      turn p q w (turn p q w (orbit p q w (twiceIndex n) x))
    rw [ih]

theorem isometry (p : N) (q w r : TreeN → TreeN) (n : TreeN) (x y : H p) :
    B p (action p q w r n x) (action p q w r n y) = B p x y := by
  unfold action
  rw [iterate_even,iterate_even,StarTail.orbit_pair]

theorem small_off_row (p : N) (q w r : TreeN → TreeN) (e : E)
    (hq : Growing q) (hw : ∀ n, L (q n) (w n)) (he : p ≠ e.1) (k : TreeN) :
    ∃ n₀, ∀ n, L n₀ n → D p (action p q w r n (U p e)) (U p e) ≤ ofQ (eps (K := QStar) k) := by
  obtain ⟨m,hm⟩ := OtherPower.uniform p e.1 e.2 k
  obtain ⟨n₀,hn₀⟩ := hq m
  refine ⟨n₀,fun n hn => ?_⟩
  have hh := hm p (q n) (w n) (twiceIndex (r n)) he (hn₀ n hn) (hw n)
  rw [power,omegaHaarCompletion_rebase_id,omegaHaarCompletion_rebase_id] at hh
  unfold action
  rw [iterate_even]
  exact hh

private theorem root_of_square_le (x b : F) (hb : 𝟘 < b) (h : x*x ≤ b*b) : x ≤ b := by
  apply TreeR.le_of_not_lt
  intro hx
  have hh := TreeR.mul_lt_mul_of_pos_left hb hx
  have ht := TreeR.mul_lt_mul_of_pos_left (TreeR.lt_trans hb hx) hx
  rw [mul_comm x b] at ht
  exact TreeR.not_lt_of_le h (TreeR.lt_trans hh ht)

theorem read_bound (p : N) (x y z : H p) (hz : B p z z = 𝟙) (k : TreeN)
    (hxy : D p x y ≤ ofQ (eps (K := QStar) (k+k))) :
    TreeR.RClose (B p x z) (B p y z) (eps k) := by
  let a := B p x z + -B p y z
  have h := r61C_haarPair_cauchySchwarz p (omegaHaarCompletion_difference p x y) z
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_self,hz,mul_one] at h
  have hs : a*a ≤ ofQ (eps (K := QStar) k)*ofQ (eps (K := QStar) k) := by
    rw [← ofQ_mul,← eps_add]
    exact TreeR.le_trans h hxy
  have he := TreeR.zero_lt_ofQ_eps (K := QStar) k
  have hp := root_of_square_le a _ he hs
  have hn := root_of_square_le (-a) _ he (by rw [neg_mul,mul_neg,neg_neg]; exact hs)
  have hc : TreeR.RClose a 𝟘 (eps k) := (TreeR.rclose_zero_iff _ _).2 ⟨hp,by
    have hh := TreeR.add_le_add_right a hn
    rw [neg_add_cancel,add_comm] at hh
    exact (TreeR.nonneg_iff _).1 hh⟩
  exact (TreeR.rclose_sub_iff _ _ _).2 hc

theorem entry_off_input (p : N) (q w r : TreeN → TreeN) (e f : E)
    (hq : Growing q) (hw : ∀ n, L (q n) (w n)) (he : p ≠ e.1) :
    TreeR.ConvergesTo (fun n => B p (action p q w r n (U p e)) (U p f)) (B p (U p e) (U p f)) := by
  intro k
  obtain ⟨n₀,hn₀⟩ := small_off_row p q w r e hq hw he (k+k)
  exact ⟨n₀,fun n hn => read_bound p _ _ _ (r163EdgeUnit_pair_self p f) k (hn₀ n hn)⟩

theorem entry_off_test (p : N) (q w r : TreeN → TreeN) (e f : E)
    (hq : Growing q) (hw : ∀ n, L (q n) (w n)) (hf : p ≠ f.1) :
    TreeR.ConvergesTo (fun n => B p (action p q w r n (U p e)) (U p f)) (B p (U p e) (U p f)) := by
  intro k
  obtain ⟨n₀,hn₀⟩ := small_off_row p q w r f hq hw hf (k+k)
  refine ⟨n₀,fun n hn => ?_⟩
  have hu : B p (action p q w r n (U p e)) (action p q w r n (U p e)) = 𝟙 :=
    (isometry p q w r n _ _).trans (r163EdgeUnit_pair_self p e)
  have hh := read_bound p _ _ _ hu k (hn₀ n hn)
  have h : TreeR.RClose (B p (U p f) (action p q w r n (U p e)))
      (B p (action p q w r n (U p f)) (action p q w r n (U p e))) (eps k) :=
    ⟨hh.2,hh.1⟩
  rw [omegaHaarCompletion_pair_comm p _ (action p q w r n (U p e)),
    omegaHaarCompletion_pair_comm p (action p q w r n (U p f)),isometry] at h
  exact h

end LocalStar.Rootless.FixedEdgeOffRow
