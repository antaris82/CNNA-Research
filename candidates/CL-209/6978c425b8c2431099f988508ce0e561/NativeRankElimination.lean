import NativeMixRealGivens
import ConsolidatedRun3.B05PositiveEnergyEdgeIff

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeRankElimination
open PrimitiveStrongClosure PolyId NativeMixFixedPlane NativeAllEdgeGivens
local notation "N" => OmegaNode TreeN.zero
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "U" => r163EdgeUnit
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "R" => r174AmbientRotation
local notation "C" => r173RotationCoord
local notation "sum" => r164EdgeSum
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def Isom (p : N) (T : H p → H p) := ∀ x y, B p (T x) (T y)=B p x y

structure Elimination (p : N) (e : Edge) (x : H p) where
    forward : H p → H p
    backward : H p → H p
    radius : F
    apart_radius : TreeR.RApart radius 𝟘
    approximation : Approx p forward
    pairing : Isom p forward
    left_inv : ∀ x, backward (forward x)=x
    right_inv : ∀ x, forward (backward x)=x
    output : forward x = S p radius (U p e)

theorem sq_pos (a : F) (ha : TreeR.RApart a 𝟘) : 𝟘 < a*a := by
    rcases TreeR.apart_mul ha ha with hn | hp
    · exact (TreeR.not_lt_of_le (omegaReal_square_nonneg a) hn).elim
    · exact hp

theorem positive_radius (a b : F) (ha : TreeR.RApart a 𝟘) :
    let r := r84C_sqrtR (a*a+b*b)
    r*r = a*a+b*b ∧ TreeR.RApart r 𝟘 := by
    have hh := TreeR.add_le_add_left (a*a) (omegaReal_square_nonneg b)
    rw [add_zero] at hh
    have hp := TreeR.lt_of_lt_of_le (sq_pos a ha) hh
    have hs := r84C_sqrtR_square (a*a+b*b) (TreeR.le_of_lt hp)
    refine ⟨hs,?_⟩
    exact TreeR.apart_of_apart_mul_left (Or.inr (by rw [hs]; exact hp))

def phase (a b i : F) : C := (a*i,-(b*i))

theorem phase_unit (a b r i : F) (hr : r*r = a*a+b*b) (hi : r*i=𝟙) :
    r173RotationUnit (phase a b i) := by
    change (a*i)*(a*i)+(-(b*i))*(-(b*i))=𝟙
    let X := PE.var o
    let Y := PE.var (s o)
    let I := PE.var (s (s o))
    have hh : polyCheck ((X*I)*(X*I)+(-(Y*I))*(-(Y*I))) ((X*X+Y*Y)*(I*I)) = true := by decide +kernel
    have hh' : (a*i)*(a*i)+(-(b*i))*(-(b*i)) = (a*a+b*b)*(i*i) := polyCheck_sound (ρ := lookup [a,b,i]) hh
    rw [hh',← hr]
    have hc : r*r*(i*i)=(r*i)*(r*i) := by
      rw [mul_assoc,mul_assoc,mul_left_comm r i]
    rw [hc,hi,mul_one]

theorem phase_action (a b r i : F) (hr : r*r=a*a+b*b) (hi : r*i=𝟙) :
    r173RotationMul (phase a b i) (a,b) = (r,𝟘) := by
    apply Prod.ext
    · change a*i*a + -((-(b*i))*b) = r
      let X := PE.var o
      let Y := PE.var (s o)
      let I := PE.var (s (s o))
      have hh : polyCheck (X*I*X + -((-(Y*I))*Y)) ((X*X+Y*Y)*I) = true := by decide +kernel
      have hh' : a*i*a + -((-(b*i))*b) = (a*a+b*b)*i := polyCheck_sound (ρ := lookup [a,b,i]) hh
      rw [hh',← hr,mul_assoc,hi,mul_one]
    · change -(b*i)*a+(a*i)*b=𝟘
      let X := PE.var o
      let Y := PE.var (s o)
      let I := PE.var (s (s o))
      have hh : polyCheck ((-(Y*I))*X+X*I*Y) PE.zero = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [a,b,i]) hh

theorem action_frame (p : N) (e f : Edge) (hne : e ≠ f) (q : C) (a b : F) :
    R p (U p e) (U p f) q (frame p (U p e) (U p f) (a,b)) =
      frame p (U p e) (U p f) (r173RotationMul q (a,b)) := by
    change R p (U p e) (U p f) q (r169Frame p (U p e) (U p f) a b) = _
    rw [r174AmbientRotation_onFrame p _ _ (edge_frame p e f hne),r173RotationAction_coordinates p _ _ _ (edge_frame p e f hne)]
    rfl

theorem rotate_eliminate (p : N) (e f : Edge) (hne : e≠f) (a b r i : F)
    (hr : r*r=a*a+b*b) (hi : r*i=𝟙) :
    R p (U p e) (U p f) (phase a b i) (frame p (U p e) (U p f) (a,b)) =
      S p r (U p e) := by
    rw [action_frame p e f hne,phase_action a b r i hr hi]
    unfold frame
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem sum_coord_out (p : N) (L : List Edge) (hL : NodupL L) (a : Edge → F) (e : Edge)
    (he : ¬ InL e L) : B p (sum p L a) (U p e)=𝟘 :=
    r164EdgeSum_coord_out p L hL a e he

theorem eliminate (p : N) (e : Edge) (L : List Edge) (hL : NodupL L)
    (he : ¬ InL e L) (a : F) (ha : TreeR.RApart a 𝟘) (coef : Edge → F) :
    Nonempty (Elimination p e (A p (S p a (U p e)) (sum p L coef))) := by
    induction L generalizing a with
    | nil =>
      refine ⟨⟨id,id,a,ha,identity p,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩⟩
      change A p (S p a (U p e)) (omegaHaarCompletion_zero p) = _
      rw [omegaHaarCompletion_add_zero]
    | cons f L ih =>
      have hnd : ¬ InL f L ∧ NodupL L := hL
      have hef : e≠f := fun h => he (Or.inl h)
      have hen : ¬ InL e L := fun h => he (Or.inr h)
      let r := r84C_sqrtR (a*a+coef f*coef f)
      obtain ⟨hr,har⟩ := positive_radius a (coef f) ha
      obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart har
      let q := phase a (coef f) i
      have hq : r173RotationUnit q := phase_unit a (coef f) r i hr hi
      let T := R p (U p e) (U p f) q
      let V := R p (U p e) (U p f) (r173RotationInv q)
      have ht : Approx p T := NativeMixRealGivens.real p e f hef q hq
      have hh : Isom p T := fun x y => r174AmbientRotation_pair p _ _ x y (edge_frame p e f hef) q hq
      have hl : ∀ x, V (T x)=x := fun x => r174AmbientRotation_inverse p _ _ x (edge_frame p e f hef) q hq
      have hR : ∀ x, T (V x)=x := fun x => by
        unfold T V
        rw [r174AmbientRotation_comp p _ _ x (edge_frame p e f hef),r173Rotation_mul_inv q hq,r174AmbientRotation_one]
      have hfixed : T (sum p L coef) = sum p L coef :=
        r174AmbientRotation_fixed_of_orthogonal p _ _ _ _ (sum_coord_out p L hnd.2 coef e hen)
          (sum_coord_out p L hnd.2 coef f hnd.1)
      have hs : T (A p (S p a (U p e)) (sum p (f::L) coef)) =
        A p (S p r (U p e)) (sum p L coef) := by
        change T (A p (S p a (U p e)) (A p (S p (coef f) (U p f)) (sum p L coef))) = _
        rw [← omegaHaarCompletion_add_assoc,EdgeLift.maps_add p T hh,hfixed]
        change A p (T (frame p (U p e) (U p f) (a,coef f))) (sum p L coef) = _
        unfold T q
        rw [rotate_eliminate p e f hef a (coef f) r i hr hi]
      obtain ⟨d⟩ := ih hnd.2 hen r har
      refine ⟨⟨fun x => d.forward (T x),fun x => V (d.backward x),d.radius,d.apart_radius,
        compose p T d.forward ht d.approximation,fun x y => (d.pairing _ _).trans (hh x y),
        fun x => ?_,fun x => ?_,?_⟩⟩
      · change V (d.backward (d.forward (T x))) = x
        rw [d.left_inv,hl]
      · change d.forward (T (V (d.backward x))) = x
        rw [hR,d.right_inv]
      · change d.forward (T (A p (S p a (U p e)) (sum p (f::L) coef))) = _
        rw [hs]
        exact d.output

end LocalStar.Rootless.NativeRankElimination
