import Phase3_0225.CL223MeanResponse

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.MeanProjection
open MeanResponse

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add p
local notation "D" => omegaHaarCompletion_difference p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "Z" => omegaHaarCompletion_zero p
local notation "r" => (ofQ omegaHalfQ)

def M (T S : H → H) (x : H) : H := mean p (T x) (S x)

structure Projects (T S : H → H) : Prop where
  product : ∀ x, M p T S x = mean p x (T (S x))
  idem : ∀ x, M p T S (M p T S x) = M p T S x
  self : ∀ x y, B x (M p T S y) = B (M p T S x) y
  fixed : ∀ x, M p T S x = x ↔ T x = x ∧ S x = x
  range_iff : ∀ y, (∃ x, M p T S x = y) ↔ T y = y ∧ S y = y

private theorem mean_read (x y z : H) : B z (mean p x y) = r*(B z x + B z y) := by
  unfold mean weighted
  rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, left_distrib]

private theorem mean_same (x : H) : mean p x x = x := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [mean_read, left_distrib, ← right_distrib, half_sum, one_mul]

private theorem rearrange (a b c d : F) (h : a + -b = c + -d) : d+a = c+b := by
  have he := congrArg (fun z => z + (b+d)) h
  change (a + -b) + (b+d) = (c + -d) + (b+d) at he
  rw [add_assoc a, ← add_assoc (-b), neg_add_cancel, zero_add, add_comm b d,
    add_assoc c, ← add_assoc (-d), neg_add_cancel, zero_add, add_comm a d] at he
  exact he

theorem projection_read (T S : H → H)
    (hT : ∀ x, T (T x) = x) (hS : ∀ x, S (S x) = x)
    (ht : ∀ x y, B x (T y) = B (T x) y)
    (hs : ∀ x y, B x (S y) = B (S x) y)
    (hd : ∀ x, D (T (S x)) (S x) = D (T x) x) :
    Projects p T S := by
  have hr (z x : H) : B z x + B z (T (S x)) = B z (T x) + B z (S x) := by
    have hu := congrArg (B z) (hd x)
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right] at hu
    exact rearrange _ _ _ _ hu
  have hl (z x : H) : B z x + B z (S (T x)) = B z (T x) + B z (S x) := by
    have hu := hr x z
    rw [omegaHaarCompletion_pair_comm p x z, ht, hs (T x) z, ht x z, hs x z,
      omegaHaarCompletion_pair_comm p (S (T x)) z, omegaHaarCompletion_pair_comm p (T x) z,
      omegaHaarCompletion_pair_comm p (S x) z] at hu
    exact hu
  have hp (x : H) : M p T S x = mean p x (T (S x)) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold M
    rw [mean_read, mean_read, hr]
  have hf (x : H) : T (M p T S x) = M p T S x ∧ S (M p T S x) = M p T S x := by
    constructor
    · apply omegaHaarCompletion_pair_ext p
      intro z
      unfold M
      rw [ht, mean_read, mean_read, ← ht, ← ht, hT, hr]
    · apply omegaHaarCompletion_pair_ext p
      intro z
      unfold M
      rw [hs, mean_read, mean_read, ← hs, ← hs, hS, add_comm (B z (S (T x))), hl]
  have he (x : H) : M p T S x = x ↔ T x = x ∧ S x = x := by
    constructor
    · intro hx
      have hh := hf x
      rw [hx] at hh
      exact hh
    · rintro ⟨hu,hv⟩
      unfold M
      rw [hu,hv,mean_same]
  refine ⟨hp, fun x => (he _).mpr (hf x), ?_,he,?_⟩
  · intro x y
    unfold M
    rw [mean_read, omegaHaarCompletion_pair_comm p (mean p (T x) (S x)), mean_read,
      ht x y, hs x y, omegaHaarCompletion_pair_comm p (T x), omegaHaarCompletion_pair_comm p (S x)]
  · intro y
    constructor
    · rintro ⟨x,hx⟩
      rw [← hx]
      exact hf x
    · intro hy
      exact ⟨y,(he y).mpr hy⟩

theorem projection (T S : H → H)
    (hT : ∀ x, T (T x) = x) (hS : ∀ x, S (S x) = x)
    (ht : ∀ x y, B x (T y) = B (T x) y)
    (hs : ∀ x y, B x (S y) = B (S x) y)
    (hd : ∀ x, T (D (S x) x) = D (S x) x) :
    Projects p T S := by
  apply projection_read p T S hT hS ht hs
  intro x
  apply omegaHaarCompletion_pair_ext p
  intro z
  have hu := congrArg (B z) (hd x)
  rw [ht, omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
    ← ht, ← ht] at hu
  have hv := rearrange _ _ _ _ hu
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right]
  apply add_right_cancel (c := B z (S x) + B z x)
  rw [add_assoc, ← add_assoc (-B z (S x)), neg_add_cancel, zero_add,
    add_comm (B z (S x)) (B z x), add_assoc (B z (T x)) (-B z x),
    ← add_assoc (-B z x), neg_add_cancel, zero_add,
    add_comm (B z (T (S x))), hv, add_comm (B z (S x))]

theorem orthogonal (T S : H → H) (h : Projects p T S) (x y : H)
    (ht : T y = y) (hs : S y = y) :
    B y (D x (M p T S x)) = 𝟘 := by
  rw [omegaHaarCompletion_pair_difference_right, h.self, (h.fixed y).mpr ⟨ht,hs⟩,
    add_neg_cancel]

theorem residual_budget (T S : H → H) (h : Projects p T S) (x : H) :
    E (M p T S x) + E (D x (M p T S x)) = E x := by
  let y := M p T S x
  have hh : T y = y ∧ S y = y := (h.fixed y).mp (h.idem x)
  have hz : B y (D x y) = 𝟘 := orthogonal p T S h x y hh.1 hh.2
  have hm : B x y = E y := by
    change B x (M p T S x) = _
    rw [h.self, ← h.idem x, ← h.self, omegaHaarCompletion_pair_self]
  change E y + E (D x y) = E x
  rw [← omegaHaarCompletion_pair_self p (D x y), omegaHaarCompletion_pair_difference_left,
    hz, neg_zero, add_zero, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_self, hm, add_comm, add_assoc, neg_add_cancel, add_zero]

theorem product_fixed (T S : H → H) (h : Projects p T S) (x : H) :
    T (S x) = x ↔ T x = x ∧ S x = x := by
  constructor
  · intro hx
    apply (h.fixed x).mp
    rw [h.product,hx,mean_same]
  · rintro ⟨ht,hs⟩
    rw [hs,ht]

end LocalStar.Rootless.MeanProjection
