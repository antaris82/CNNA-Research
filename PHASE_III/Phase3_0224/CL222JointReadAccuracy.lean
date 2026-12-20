import Phase3_0224.CL222SharedTicks
import ConsolidatedR73.HilbertBridges
import Rootless_Global.G566HaarCommutatorEnergyBound

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.JointReadAccuracy
open JoinedStar SharedTicks

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "G" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero
local notation "dist" => r73HaarSqDist

def leftTarget (p : N) (i : I) := E0 p (first p (probe p i))
def rightTarget (p : N) (i : I) := D1 p i (second p i (probe p i))

private theorem first_shared (p : N) (i : I) :
    D1 p i (first p (probe p i)) = first p (probe p i) := shared_first p i

theorem left_value (p : N) (i : I) : leftTarget p i = A p (G p (y p i)) (z p i) := by
    unfold leftTarget
    rw [shared_fixed p i _ (first_shared p i)]
    exact probe_first p i

theorem right_value (p : N) (i : I) : rightTarget p i = A p (y p i) (z p i) := by
    unfold rightTarget
    rw [second_static, d1_probe]
    rfl

private theorem left_shared (p : N) (i : I) : D1 p i (leftTarget p i) = leftTarget p i := by
    unfold leftTarget
    rw [shared_fixed p i _ (first_shared p i)]
    exact first_shared p i

private theorem minus_neg_add (p : N) (a b c : H p) :
    D p a (A p (G p b) c) = A p (D p a c) b := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_neg_right, neg_add, neg_neg,
        omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_difference_right,
        add_comm (B p w b) (-B p w c), ← add_assoc]

private theorem minus_add (p : N) (a b c : H p) :
    D p a (A p b c) = D p (D p a c) b := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_add_right,
        neg_add, omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
        add_comm (-B p w b) (-B p w c), ← add_assoc]

private theorem double_cancel_le {x y : F} (h : x+x ≤ y+y) : x ≤ y := by
    apply TreeR.le_of_not_lt
    intro hy
    have hg := TreeR.add_lt_add_right y hy
    have hh := TreeR.add_lt_add_right x hy
    rw [add_comm y x] at hh
    exact TreeR.not_lt_of_le h (TreeR.lt_trans hg hh)

def fits (p : N) (i : I) (a : H p) (e : F) : Prop :=
    dist p (E0 p a) (leftTarget p i) ≤ e ∧ dist p (D1 p i a) (rightTarget p i) ≤ e

theorem lower_bound (p : N) (i : I) (a : H p) (e : F) (h : fits p i a e) : 𝟙 ≤ e := by
    let d := D p (D1 p i a) (z p i)
    have hc := r73_sqDist_reminimize_le p (r249Base (v p i) TreeN.one) (E0 p a) (leftTarget p i)
    change dist p (D1 p i (E0 p a)) (D1 p i (leftTarget p i)) ≤
        dist p (E0 p a) (leftTarget p i) at hc
    rw [shared_read, left_shared] at hc
    have hL := TreeR.le_trans hc h.1
    have hR := h.2
    rw [left_value, r73HaarSqDist, minus_neg_add] at hL
    rw [right_value, r73HaarSqDist, minus_add] at hR
    have hp := omegaHaarCompletion_parallelogram p d (y p i)
    have hu := y_unit p i
    rw [omegaHaarCompletion_pair_self] at hu
    rw [hu] at hp
    have hn := omegaHaarCompletion_energy_nonneg p d
    have hb := TreeR.add_le_add_right ((𝟙 : F)+𝟙) (TreeR.add_le_add hn hn)
    rw [zero_add, zero_add] at hb
    have hsum : E p (D p d (y p i)) + E p (A p d (y p i)) ≤ e+e :=
        TreeR.add_le_add hR hL
    rw [hp] at hsum
    exact double_cancel_le (TreeR.le_trans hb hsum)

theorem attained (p : N) (i : I) :
    dist p (E0 p (z p i)) (leftTarget p i) = 𝟙 ∧
        dist p (D1 p i (z p i)) (rightTarget p i) = 𝟙 := by
    have hz : D1 p i (z p i) = z p i := d1_mode p i old
    have he := shared_fixed p i _ hz
    have hd := (omegaHaarCompletion_difference_zero_iff p (z p i) (z p i)).mpr rfl
    have hu := y_unit p i
    rw [omegaHaarCompletion_pair_self] at hu
    constructor
    · rw [he, left_value, r73HaarSqDist, minus_neg_add, hd, omegaHaarCompletion_zero_add, hu]
    · rw [hz, right_value, r73HaarSqDist, minus_add, hd]
      have hg : D p (Z p) (y p i) = G p (y p i) := by
          apply omegaHaarCompletion_pair_ext p
          intro w
          rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_zero_right,
              zero_add, omegaHaarCompletion_pair_neg_right]
      rw [hg, ← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_neg_left,
          omegaHaarCompletion_pair_neg_right, neg_neg, y_unit]

theorem sharp (p : N) (i : I) (e : F) : (∃ a, fits p i a e) ↔ 𝟙 ≤ e := by
    constructor
    · rintro ⟨a, h⟩
      exact lower_bound p i a e h
    · intro he
      obtain ⟨hL,hR⟩ := attained p i
      refine ⟨z p i, ?_⟩
      unfold fits
      rw [hL, hR]
      exact ⟨he,he⟩

def fitsAt (p : N) (i : I) (r t : TreeN) (a : H p) (e : F) : Prop :=
    dist p (E0 p a) (E0 p (run (first p) (probe p i) r)) ≤ e ∧
    dist p (D1 p i a) (D1 p i (run (second p i) (probe p i) t)) ≤ e

theorem odd_sharp (p : N) (i : I) (j t : TreeN) (e : F) :
    (∃ a, fitsAt p i (s (TreeN.two*j)) t a e) ↔ 𝟙 ≤ e := by
    have hl : run (first p) (probe p i) (s (TreeN.two*j)) = first p (probe p i) :=
        congrArg (first p) (even (first p) (first_square p) (probe p i) j)
    have hr : D1 p i (run (second p i) (probe p i) t) = rightTarget p i :=
        (later p i (probe p i) t).1.trans (second_static p i (probe p i)).symm
    rw [show (∃ a, fitsAt p i (s (TreeN.two*j)) t a e) ↔ (∃ a, fits p i a e) by
        apply exists_congr
        intro a
        unfold fitsAt fits leftTarget
        rw [hl, hr]]
    exact sharp p i e

private theorem sqdist_same (p : N) (a : H p) : dist p a a = 𝟘 := by
    unfold r73HaarSqDist
    rw [(omegaHaarCompletion_difference_zero_iff p a a).mpr rfl]
    exact (omegaHaarCompletion_energy_zero_iff p _).mpr (omegaHaarCompletion_zero_pinned p)

theorem tolerance_iff (p : N) (i : I) (r t : TreeN) (e : F) :
    (∃ a, fitsAt p i r t a e) ↔
      ((∃ j, r = TreeN.two*j) ∧ 𝟘 ≤ e) ∨ ((∃ j, r = s (TreeN.two*j)) ∧ 𝟙 ≤ e) := by
    constructor
    · rintro ⟨a, ha⟩
      rcases split r with hr | ⟨j,rfl⟩
      · exact Or.inl ⟨hr, TreeR.le_trans (r73_sqDist_nonneg p _ _) ha.1⟩
      · exact Or.inr ⟨⟨j,rfl⟩, (odd_sharp p i j t e).mp ⟨a,ha⟩⟩
    · rintro (⟨⟨j,rfl⟩,he⟩ | ⟨⟨j,rfl⟩,he⟩)
      · refine ⟨probe p i, ?_⟩
        unfold fitsAt
        rw [even (first p) (first_square p), (later p i (probe p i) t).1, sqdist_same, sqdist_same]
        exact ⟨he,he⟩
      · exact (odd_sharp p i j t e).mpr he

theorem product_moves (p : N) (i : I) :
    first p (second p i (y p i)) ≠ y p i := by
    intro h
    change triple (W0 p) (triple (W1 p i) (y p i)) = y p i at h
    rw [y_second, y_first] at h
    have hx := congrArg (B p (y p i)) h
    rw [omegaHaarCompletion_pair_neg_right, y_unit] at hx
    have ht := congrArg (fun x : F => x + 𝟙) hx
    rw [neg_add_cancel] at ht
    have hh := r166Half_double (𝟙 : F)
    rw [← ht, mul_zero] at hh
    exact zero_ne_one hh

end LocalStar.Rootless.JointReadAccuracy
