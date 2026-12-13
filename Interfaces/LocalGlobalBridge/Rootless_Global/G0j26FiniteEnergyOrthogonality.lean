import Rootless_Global.G0j25NestedExteriorBackreaction

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace FTree

variable {b : TreeN}

theorem harm_orthogonal_variation (T : FTree b)
    {B : Word (Child b) → Bool} (hB : T.BNonempty B)
    (f U : Word (Child b) → QStar)
    (hU : ∀ x, InL x T.verts → B x = true → U x = f x) :
    ebilT T (T.harm B f) (fun x => U x + -T.harm B f x) = 𝟘 := by
  have hs := harm_spec T hB f
  rw [ebilT_comm, ← green]
  refine sumL_eq_zero fun x hx => ?_
  cases hb : B x with
  | true =>
      show (U x + -harm T B f x) * actT T (harm T B f) x = 𝟘
      rw [hU x hx hb, hs.1 x hx hb, add_neg_cancel, zero_mul]
  | false => exact (congrArg _ (hs.2 x hx hb)).trans (mul_zero _)

theorem harm_energy_gap_exact (T : FTree b)
    {B : Word (Child b) → Bool} (hB : T.BNonempty B)
    (f U : Word (Child b) → QStar)
    (hU : ∀ x, InL x T.verts → B x = true → U x = f x) :
    energyT T U = energyT T (T.harm B f) +
      energyT T (fun x => U x + -T.harm B f x) := by
  have hcross := harm_orthogonal_variation T hB f U hU
  have k : ∀ a u : QStar, a + (u + -a) = u := fun a u => by
    rw [add_left_comm, add_neg_cancel, add_zero]
  have e : energyT T U =
      energyT T (fun y => T.harm B f y + (U y + -T.harm B f y)) :=
    sumL_congr fun edge _ => by
      have hd : dE edge (fun y => T.harm B f y + (U y + -T.harm B f y)) =
          dE edge U := by
        show T.harm B f edge.child + (U edge.child + -T.harm B f edge.child) +
          -(T.harm B f edge.parent + (U edge.parent + -T.harm B f edge.parent)) =
          U edge.child + -U edge.parent
        rw [k, k]
      show dE edge U * dE edge U =
        dE edge (fun y => T.harm B f y + (U y + -T.harm B f y)) *
        dE edge (fun y => T.harm B f y + (U y + -T.harm B f y))
      rw [hd]
  rw [e, energyT_add, hcross, mul_zero, add_zero]

theorem harm_nested_trace (T : FTree b)
    {S B : Word (Child b) → Bool}
    (hB : T.BNonempty B)
    (hsub : ∀ x, InL x T.verts → S x = true → B x = true)
    (f g : Word (Child b) → QStar)
    (hagree : ∀ x, InL x T.verts → S x = true → f x = g x) :
    ∀ x, InL x T.verts → S x = true → T.harm B g x = f x := by
  intro x hx hs
  calc
    T.harm B g x = g x := (harm_spec T hB g).1 x hx (hsub x hx hs)
    _ = f x := (hagree x hx hs).symm

theorem harm_nested_orthogonal (T : FTree b)
    {S B : Word (Child b) → Bool}
    (hS : T.BNonempty S) (hB : T.BNonempty B)
    (hsub : ∀ x, InL x T.verts → S x = true → B x = true)
    (f g : Word (Child b) → QStar)
    (hagree : ∀ x, InL x T.verts → S x = true → f x = g x) :
    ebilT T (T.harm S f)
      (fun x => T.harm B g x + -T.harm S f x) = 𝟘 :=
  harm_orthogonal_variation T hS f (T.harm B g)
    (harm_nested_trace T hB hsub f g hagree)

theorem harm_nested_energy_gap_exact (T : FTree b)
    {S B : Word (Child b) → Bool}
    (hS : T.BNonempty S) (hB : T.BNonempty B)
    (hsub : ∀ x, InL x T.verts → S x = true → B x = true)
    (f g : Word (Child b) → QStar)
    (hagree : ∀ x, InL x T.verts → S x = true → f x = g x) :
    energyT T (T.harm B g) = energyT T (T.harm S f) +
      energyT T (fun x => T.harm B g x + -T.harm S f x) :=
  harm_energy_gap_exact T hS f (T.harm B g)
    (harm_nested_trace T hB hsub f g hagree)

theorem harm_nested_energy_mono (T : FTree b)
    {S B : Word (Child b) → Bool}
    (hS : T.BNonempty S) (hB : T.BNonempty B)
    (hsub : ∀ x, InL x T.verts → S x = true → B x = true)
    (f g : Word (Child b) → QStar)
    (hagree : ∀ x, InL x T.verts → S x = true → f x = g x) :
    energyT T (T.harm S f) ≤ energyT T (T.harm B g) := by
  rw [harm_nested_energy_gap_exact T hS hB hsub f g hagree]
  have h2 := add_le_add_left (energyT T (T.harm S f))
    (energyT_nonneg T (fun x => T.harm B g x + -T.harm S f x))
  rw [add_zero] at h2
  exact h2

end FTree
end LocalStar
