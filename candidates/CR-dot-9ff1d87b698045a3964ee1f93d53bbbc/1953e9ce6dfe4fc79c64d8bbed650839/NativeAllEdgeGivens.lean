import NativeEdgeSwap

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeAllEdgeGivens
open PrimitiveStrongClosure NativeEdgeSwap NativeMixQuadrants
local notation "N" => OmegaNode TreeN.zero
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "U" => r163EdgeUnit
local notation "B" => omegaHaarCompletion_pair
local notation "R" => r174AmbientRotation
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "G" => omegaHaarCompletion_neg

theorem swap_twice (a b e : Edge) : swap a b (swap a b e) = e := by
    by_cases ha : e=a
    · subst e; rw [swap_left,swap_right]
    · by_cases hb : e=b
      · subst e; rw [swap_right,swap_left]
      · rw [swap_other a b e ha hb,swap_other a b e ha hb]

theorem swap_involution (p : N) (a b : Edge) (T : H p → H p)
    (hi : ∀ x y, B p (T x) (T y)=B p x y) (ht : ∀ e : Edge, T (U p e) = U p (swap a b e)) :
    ∀ x, T (T x) = x := by
    intro x
    apply r164EdgeCoord_ext p
    intro e
    change B p (T (T x)) (U p e) = B p x (U p e)
    have hh := ht (swap a b e)
    rw [swap_twice] at hh
    have hh' : T (T (U p e)) = U p e := by rw [ht e,hh]
    calc
      _ = B p (T (T x)) (T (T (U p e))) := congrArg (B p (T (T x))) hh'.symm
      _ = B p (T x) (T (U p e)) := hi _ _
      _ = B p x (U p e) := hi _ _

theorem maps_diff (p : N) (T : H p → H p)
    (hi : ∀ x y, B p (T x) (T y)=B p x y) (x y : H p) :
    T (D p x y) = D p (T x) (T y) := by
    unfold omegaHaarCompletion_difference
    rw [EdgeLift.maps_add p T hi,← PrimitiveConjugateMark.scale_neg p y,EdgeLift.maps_scale p T hi,
      PrimitiveConjugateMark.scale_neg]

theorem maps_frame (p : N) (T : H p → H p) (hi : ∀ x y, B p (T x) (T y)=B p x y)
    (u v : H p) (a b : F) :
    T (r169Frame p u v a b) = r169Frame p (T u) (T v) a b := by
    unfold r169Frame
    rw [EdgeLift.maps_add p T hi,EdgeLift.maps_scale p T hi,EdgeLift.maps_scale p T hi]

theorem ambient_cov (p : N) (T : H p → H p) (hi : ∀ x y, B p (T x) (T y)=B p x y)
    (u v x : H p) (q : r173RotationCoord) :
    T (R p u v q x) = R p (T u) (T v) q (T x) := by
    unfold r174AmbientRotation r174PlaneComplement r174PlaneProjection r173RotationAction
    rw [EdgeLift.maps_add p T hi,maps_diff p T hi,maps_frame p T hi,maps_frame p T hi,
      hi,hi]

theorem first (p : N) (a b : Edge) (hne : a≠b) : FirstQuadrant p a b := by
    let c : Edge := (a.1,TreeN.succ a.2)
    have hs : TreeN.succ a.2 ≠ a.2 := by
      intro hh
      have hl := TreeN.lt_succ_self a.2
      rw [hh] at hl
      exact TreeN.lt_irrefl _ hl
    have hac : a≠c := fun hh => hs (congrArg Prod.snd hh).symm
    have hc : FirstQuadrant p a c := NativeMixQuadrants.sibling_first p a.1 (TreeN.succ a.2) a.2 hs
    by_cases hbc : b=c
    · rw [hbc]; exact hc
    · intro q y hq1 hq2 hy hu
      obtain ⟨T,ht,hi,hx⟩ := all_swaps p b c
      have ht1 := hx a
      rw [swap_other b c a hne hac] at ht1
      have ht2 := hx c
      rw [swap_right] at ht2
      have hinv := swap_involution p b c T hi hx
      have hp := compose p T (R p (U p a) (U p c) (ofQ q,y)) ht (hc q y hq1 hq2 hy hu)
      have hp' := compose p _ T hp ht
      have hh : (fun x => T (R p (U p a) (U p c) (ofQ q,y) (T x))) =
          R p (U p a) (U p b) (ofQ q,y) := by
        funext x
        rw [ambient_cov p T hi,ht1,ht2,hinv]
      change Approx p (fun x => T (R p (U p a) (U p c) (ofQ q,y) (T x))) at hp'
      rw [hh] at hp'
      exact hp'

theorem rational (p : N) (a b : Edge) (hne : a≠b) (q y : QStar) (hu : q*q+y*y=𝟙) :
    Approx p (R p (U p a) (U p b) (ofQ q,ofQ y)) :=
    NativeMixQuadrants.rational p a b hne (first p a b hne) q y hu

end LocalStar.Rootless.NativeAllEdgeGivens
