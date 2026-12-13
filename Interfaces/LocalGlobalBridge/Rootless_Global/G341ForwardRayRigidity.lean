import Rootless_Global.G219InfiniteSiblingPinning
import TreeAnalysis.RealQuotient

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-! # G341 — Forward-ray rigidity of bounded-energy potentials

Every node of Omega has infinitely many children.  Under a global energy
bound only few child edges can carry a large drop, so from every node one
can *compute* a child whose value is close to the node's value.  Iterating
gives an explicit forward ray along which the potential stays close to its
starting value.  Consequently a bounded-energy rational potential that
tends to zero along every forward ray is identically zero.

The ray is a concrete recursive function: each step is a bounded search
with decidable rational comparisons.  No choice principle is used. -/

/-- First label in `L` whose child edge has cost at most `θ`
    (default `zero` if none). -/
def omegaPickSmallDrop (U : OmegaNode TreeN.zero → QStar)
    (w : OmegaNode TreeN.zero) (θ : QStar) : List TreeN → TreeN
  | [] => TreeN.zero
  | c :: cs =>
      if omegaEdgeCost TreeN.zero U (w, c) ≤ θ then c
      else omegaPickSmallDrop U w θ cs

/-- The search either succeeds or every listed child edge is expensive. -/
theorem omegaPickSmallDrop_spec (U : OmegaNode TreeN.zero → QStar)
    (w : OmegaNode TreeN.zero) (θ : QStar) :
    ∀ L : List TreeN,
      omegaEdgeCost TreeN.zero U (w, omegaPickSmallDrop U w θ L) ≤ θ ∨
      (∀ c, InL c L → θ ≤ omegaEdgeCost TreeN.zero U (w, c))
  | [] => Or.inr (fun _ h => h.elim)
  | c :: cs => by
      cases hdec : decLE (omegaEdgeCost TreeN.zero U (w, c)) θ with
      | isTrue h =>
          left
          unfold omegaPickSmallDrop
          simp only [h, ↓reduceIte]
      | isFalse h =>
          unfold omegaPickSmallDrop
          simp only [h, ↓reduceIte]
          cases omegaPickSmallDrop_spec U w θ cs with
          | inl hs => exact Or.inl hs
          | inr hall =>
              right
              intro d hd
              cases hd with
              | inl he =>
                  rw [he]
                  exact le_of_lt h
              | inr hr => exact hall d hr

/-- If all listed child edges cost at least `θ`, the energy bound limits
    their number. -/
theorem omegaExpensiveChildren_bound (U : OmegaNode TreeN.zero → QStar)
    (E : QStar) (hE : omegaEnergyBound TreeN.zero U E)
    (w : OmegaNode TreeN.zero) (θ : QStar) (L : List TreeN) (hL : NodupL L)
    (hall : ∀ c, InL c L → θ ≤ omegaEdgeCost TreeN.zero U (w, c)) :
    natCast (countL L) * θ ≤ E := by
  have h1 : sumL L (fun _ => θ) ≤
      sumL L (fun c => omegaEdgeCost TreeN.zero U (w, c)) :=
    sumL_le hall
  rw [omegaFiniteSumConstant] at h1
  have h2 := hE (omegaSiblingEdges w L) (omegaSiblingEdges_nodup w L hL)
  unfold omegaEnergyOn omegaSiblingEdges at h2
  rw [omegaSiblingSumMap] at h2
  exact le_trans h1 h2

/-- A computed child label: search among sufficiently many children. -/
def omegaNearChild (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (w : OmegaNode TreeN.zero) (θ : QStar) : TreeN :=
  omegaPickSmallDrop U w θ
    (omegaChildPrefix (TreeN.succ (archBound (E * inv θ))))

/-- **The search succeeds.**  The computed child edge costs at most `θ`. -/
theorem omegaNearChild_cost (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : omegaEnergyBound TreeN.zero U E)
    (w : OmegaNode TreeN.zero) (θ : QStar) (hθ : 𝟘 < θ) :
    omegaEdgeCost TreeN.zero U (w, omegaNearChild U E w θ) ≤ θ := by
  cases omegaPickSmallDrop_spec U w θ
      (omegaChildPrefix (TreeN.succ (archBound (E * inv θ)))) with
  | inl h => exact h
  | inr hall =>
      have hb := omegaExpensiveChildren_bound U E hE w θ _
        (omegaChildPrefix_nodup _) hall
      rw [omegaChildPrefix_count] at hb
      have hθne : θ ≠ 𝟘 := LocalStar.ne_zero_of_pos hθ
      have hk : E * inv θ ≤ natCast (archBound (E * inv θ)) := le_archBound _
      have h1 : E ≤ natCast (archBound (E * inv θ)) * θ := by
        have h := mul_le_mul_of_nonneg_right (le_of_lt hθ) hk
        rw [mul_assoc, LocalStar.inv_mul_self hθne, mul_one] at h
        exact h
      have h2 : natCast (archBound (E * inv θ)) * θ <
          natCast (TreeN.succ (archBound (E * inv θ))) * θ := by
        have hc : (natCast (TreeN.succ (archBound (E * inv θ))) : QStar) =
            𝟙 + natCast (archBound (E * inv θ)) :=
          natCast_cons UnitChild.only _
        rw [hc, right_distrib, one_mul, add_comm θ]
        exact lt_add_of_pos_right hθ
      exact absurd (lt_of_le_of_lt h1 h2) (not_lt_of_le hb)

/-- `x² ≤ δ²` with `δ ≥ 0` gives `|x| ≤ δ`. -/
theorem omegaQ_abs_le_of_sq_le {x δ : QStar} (hδ : 𝟘 ≤ δ)
    (h : x * x ≤ δ * δ) : abs x ≤ δ := by
  cases le_or_lt (abs x) δ with
  | inl hle => exact hle
  | inr hlt =>
      have ha : 𝟘 < abs x := lt_of_le_of_lt hδ hlt
      have h1 : δ * δ ≤ δ * abs x :=
        mul_le_mul_of_nonneg_left hδ (le_of_lt hlt)
      have hd : 𝟘 < abs x + -δ := by
        have h0 := add_lt_add_right (-δ) hlt
        rw [add_neg_cancel] at h0
        exact h0
      have hp := mul_pos hd ha
      rw [CRing.sub_mul] at hp
      have h2 : δ * abs x < abs x * abs x := by
        have h0 := add_lt_add_right (δ * abs x) hp
        rw [zero_add, add_assoc, neg_add_cancel, add_zero] at h0
        exact h0
      have h3 : abs x * abs x = x * x :=
        (abs_mul x x).symm.trans (abs_of_zero_le (LocalStar.mul_self_nonneg x))
      rw [h3] at h2
      exact absurd (lt_of_le_of_lt h1 h2) (not_lt_of_le h)

/-- **The explicit forward ray.**  At step `n` it moves to a computed child
    whose drop is at most `r·eps (n+1)`. -/
def omegaNearRay (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (v : OmegaNode TreeN.zero) (r : QStar) : TreeN → OmegaNode TreeN.zero
  | [] => v
  | _ :: n =>
      omegaStep TreeN.zero (omegaNearRay U E v r n)
        (omegaNearChild U E (omegaNearRay U E v r n)
          ((r * eps (TreeN.succ n)) * (r * eps (TreeN.succ n))))

theorem omegaNearRay_zero (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (v : OmegaNode TreeN.zero) (r : QStar) :
    omegaNearRay U E v r TreeN.zero = v := rfl

theorem omegaNearRay_succ (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (v : OmegaNode TreeN.zero) (r : QStar) (n : TreeN) :
    omegaNearRay U E v r (TreeN.succ n) =
      omegaStep TreeN.zero (omegaNearRay U E v r n)
        (omegaNearChild U E (omegaNearRay U E v r n)
          ((r * eps (TreeN.succ n)) * (r * eps (TreeN.succ n)))) := rfl

/-- One step changes the value by at most `r·eps (n+1)`. -/
theorem omegaNearRay_step_close (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : omegaEnergyBound TreeN.zero U E)
    (v : OmegaNode TreeN.zero) (r : QStar) (hr : 𝟘 < r) (n : TreeN) :
    abs (U (omegaNearRay U E v r n) +
        -U (omegaNearRay U E v r (TreeN.succ n))) ≤ r * eps (TreeN.succ n) := by
  have hδ : 𝟘 < r * eps (K := QStar) (TreeN.succ n) :=
    mul_pos hr (eps_pos (TreeN.succ n))
  apply omegaQ_abs_le_of_sq_le (le_of_lt hδ)
  exact omegaNearChild_cost U E hE (omegaNearRay U E v r n) _ (mul_pos hδ hδ)

/-- **Telescoping control.** -/
theorem omegaNearRay_close (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : omegaEnergyBound TreeN.zero U E)
    (v : OmegaNode TreeN.zero) (r : QStar) (hr : 𝟘 < r) :
    ∀ n : TreeN,
      abs (U (omegaNearRay U E v r n) + -U v) + r * eps n ≤ r
  | [] => by
      change abs (U v + -U v) + r * eps (K := QStar) TreeN.zero ≤ r
      rw [add_neg_cancel, abs_zero, zero_add, eps_zero, mul_one]
      exact le_refl r
  | _ :: n => by
      have ih := omegaNearRay_close U E hE v r hr n
      have hstep := omegaNearRay_step_close U E hE v r hr n
      rw [abs_sub_comm] at hstep
      have htri := abs_sub_le (U (omegaNearRay U E v r (TreeN.succ n)))
        (U (omegaNearRay U E v r n)) (U v)
      have h1 := add_le_add
        (le_trans htri (add_le_add hstep
          (le_refl (abs (U (omegaNearRay U E v r n) + -U v)))))
        (le_refl (r * eps (K := QStar) (TreeN.succ n)))
      have hR : r * eps (K := QStar) (TreeN.succ n) +
          abs (U (omegaNearRay U E v r n) + -U v) +
          r * eps (TreeN.succ n) =
          abs (U (omegaNearRay U E v r n) + -U v) + r * eps n := by
        rw [add_comm (r * eps (K := QStar) (TreeN.succ n))
          (abs (U (omegaNearRay U E v r n) + -U v)), add_assoc,
          ← left_distrib, eps_succ_add]
      rw [hR] at h1
      exact le_trans h1 ih

/-- Along the whole ray the value stays within `r` of the start value. -/
theorem omegaNearRay_within (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : omegaEnergyBound TreeN.zero U E)
    (v : OmegaNode TreeN.zero) (r : QStar) (hr : 𝟘 < r) (n : TreeN) :
    abs (U (omegaNearRay U E v r n) + -U v) ≤ r :=
  le_trans
    (le_add_of_nonneg_right
      (mul_nonneg (le_of_lt hr) (eps_nonneg (K := QStar) n)))
    (omegaNearRay_close U E hE v r hr n)

/-- The start value is not lost: `|U v| ≤ |U (ray n)| + r`. -/
theorem omegaNearRay_keeps_value (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : omegaEnergyBound TreeN.zero U E)
    (v : OmegaNode TreeN.zero) (r : QStar) (hr : 𝟘 < r) (n : TreeN) :
    abs (U v) ≤ abs (U (omegaNearRay U E v r n)) + r := by
  have h := abs_le_abs_add_abs_sub (U v) (U (omegaNearRay U E v r n))
  rw [abs_sub_comm] at h
  exact le_trans h
    (add_le_add_left _ (omegaNearRay_within U E hE v r hr n))

/-! ## Rigidity -/

/-- A forward ray: each node is a child of the previous one. -/
def OmegaChildStepRay (ρ : TreeN → OmegaNode TreeN.zero) : Prop :=
  ∀ n, ∃ c, ρ (TreeN.succ n) = omegaStep TreeN.zero (ρ n) c

/-- `U` tends to zero along `ρ`, with the dyadic precisions `eps k`. -/
def OmegaVanishesAlong (U : OmegaNode TreeN.zero → QStar)
    (ρ : TreeN → OmegaNode TreeN.zero) : Prop :=
  ∀ k, ∃ N, ∀ n, TreeN.PathLE N n → abs (U (ρ n)) ≤ eps k

theorem omegaNearRay_childStep (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (v : OmegaNode TreeN.zero) (r : QStar) :
    OmegaChildStepRay (omegaNearRay U E v r) :=
  fun n => ⟨_, omegaNearRay_succ U E v r n⟩

/-- **Forward-ray rigidity.**  A bounded-energy rational potential that
    tends to zero along every forward ray is identically zero. -/
theorem omegaForwardRayRigidity (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : omegaEnergyBound TreeN.zero U E)
    (h : ∀ ρ, OmegaChildStepRay ρ → OmegaVanishesAlong U ρ)
    (v : OmegaNode TreeN.zero) : U v = 𝟘 := by
  apply TreeR.eq_zero_of_abs_le_eps
  intro k
  have hr : (𝟘 : QStar) < eps (TreeN.succ k) := eps_pos _
  obtain ⟨N, hN⟩ := h (omegaNearRay U E v (eps (TreeN.succ k)))
    (omegaNearRay_childStep U E v _) (TreeN.succ k)
  have h1 := omegaNearRay_keeps_value U E hE v (eps (TreeN.succ k)) hr N
  have h2 := add_le_add_right (eps (K := QStar) (TreeN.succ k))
    (hN N (TreeN.le_refl N))
  rw [eps_succ_add] at h2
  exact le_trans h1 h2

/-- Injectivity of the forward-ray trace: two bounded-energy potentials
    whose difference vanishes along every forward ray are equal. -/
theorem omegaForwardRayTrace_injective
    (U W : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : omegaEnergyBound TreeN.zero (fun x => U x + -W x) E)
    (h : ∀ ρ, OmegaChildStepRay ρ →
      OmegaVanishesAlong (fun x => U x + -W x) ρ)
    (v : OmegaNode TreeN.zero) : U v = W v := by
  have h0 := omegaForwardRayRigidity (fun x => U x + -W x) E hE h v
  have h1 := congrArg (fun q : QStar => q + W v) h0
  change U v + -W v + W v = 𝟘 + W v at h1
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

end Rootless
end LocalStar
