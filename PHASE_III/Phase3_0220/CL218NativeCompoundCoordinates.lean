import Phase3_0220.CL218NativeCompoundCouplings
import Phase3_0220.CL218NativeCompoundMatrix
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): accepted candidate file candidates/CL-218/4d64e23acefe43698f096e6daa81f780/NativeCompoundCoordinates.lean, body verbatim; integrated as native module Phase3_0220.CL218NativeCompoundCoordinates; import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeCompoundCoordinates
open CollectiveSpectrum NativeCompoundMatrix NativeFirstPlane NativeCompoundFrame
open NativeCompoundClosure NativeCompoundCouplings

set_option maxHeartbeats 600000

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_responseStep

local instance : Std.Associative (fun x y : F => x+y) := ⟨add_assoc⟩
local instance : Std.Commutative (fun x y : F => x+y) := ⟨add_comm⟩
local instance : Std.Associative (fun x y : F => x*y) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun x y : F => x*y) := ⟨mul_comm⟩

def write2 (p : N) (u v : H p) (a b : F) : H p := A p (S p a u) (S p b v)

def write4 (p : N) (u v y z : H p) (c : Col F) : H p :=
  A p (write2 p u v c.r c.x) (write2 p y z c.b c.y)

theorem write2_generic (p : N) (u v : H p) (L : H p → H p)
    (ha : ∀ a b, L (A p a b) = A p (L a) (L b))
    (hs : ∀ a b, L (S p a b) = S p a (L b))
    (a b c d j k : F) (h₁ : L u = write2 p u v a b) (h₂ : L v = write2 p u v c d) :
    L (write2 p u v j k) = write2 p u v (a*j+c*k) (b*j+d*k) := by
  unfold write2 at *
  rw [ha,hs,hs,h₁,h₂]
  apply omegaHaarCompletion_pair_ext p
  intro z
  repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right]
  have h (x y : F) :
      j*(a*x+b*y)+k*(c*x+d*y) = (a*j+c*k)*x+(b*j+d*k)*y := by
    rw [left_distrib j,left_distrib k,right_distrib,right_distrib]
    ac_rfl
  exact h _ _

theorem write2_action (p : N) (u v : H p) (L : H p → H p)
    (ha : ∀ a b, L (A p a b) = A p (L a) (L b))
    (hs : ∀ a b, L (S p a b) = S p a (L b))
    (l : F)
    (h₁ : L u = write2 p u v ((omegaRealTwo*omegaRealTwo)*l + -omegaRealTwo+𝟙) (-omegaRealTwo))
    (h₂ : L v = write2 p u v (omegaRealTwo*l) (𝟙 + -omegaRealTwo))
    (j k : F) :
    L (write2 p u v j k) =
      write2 p u v (plane l 𝟙 j k).1 (plane l 𝟙 j k).2 :=
  write2_generic p u v L ha hs _ _ _ _ j k h₁ h₂

theorem write2_square_action (p : N) (u v : H p) (L : H p → H p)
    (ha : ∀ a b, L (A p a b) = A p (L a) (L b))
    (hs : ∀ a b, L (S p a b) = S p a (L b))
    (l : F)
    (h₁ : L u = write2 p u v ((omegaRealTwo*omegaRealTwo)*l + -omegaRealTwo+𝟙) (-omegaRealTwo))
    (h₂ : L v = write2 p u v (omegaRealTwo*l) (𝟙 + -omegaRealTwo))
    (j k : F) :
    L (L (write2 p u v j k)) =
      write2 p u v (planeSquare l 𝟙 j k).1 (planeSquare l 𝟙 j k).2 := by
  rw [write2_action p u v L ha hs l h₁ h₂,write2_action p u v L ha hs l h₁ h₂]
  rfl

theorem split_first (p : N) (u v y z : H p) (rho m : F) (c : Col F) :
    write4 p u v y z c =
    A p (write2 p u v c.r (c.x+rho*(c.b+m*c.y)))
      (write2 p (D p y (S p rho v)) (D p z (S p (m*rho) v)) c.b c.y) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  unfold write4 write2
  repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right] |
    rw [omegaHaarCompletion_pair_difference_right]
  have hh (j k l n U V Y Z : F) :
      (j*U+k*V)+(l*Y+n*Z) =
      (j*U+(k+rho*(l+m*n))*V)+(l*(Y+ -(rho*V))+n*(Z+ -((m*rho)*V))) := by
    repeat first | rw [left_distrib] | rw [right_distrib] | rw [mul_neg]
    let f := rho*(l*V)
    let g := rho*(m*(n*V))
    calc
      _ = (j*U+k*V)+(l*Y+n*Z)+(f+-f)+(g+-g) := by rw [add_neg_cancel,add_neg_cancel,add_zero,add_zero]
      _ = _ := by
        dsimp only [f,g]
        ac_nf
        have h : j*U+(k*V+(l*Y+n*Z)) = k*V+(l*Y+(n*Z+j*U)) := by
          calc
            _ = (k*V+(l*Y+n*Z))+j*U := add_comm _ _
            _ = _ := by rw [add_assoc,add_assoc]
        rw [h]
  exact hh _ _ _ _ _ _ _ _

theorem split_second (p : N) (u v y z : H p) (c : Col F) :
    write4 p u v y z c =
    A p (write2 p (D p u y) (D p v y) c.r c.x)
      (write2 p y z (c.b+(c.r+c.x)) c.y) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  unfold write4 write2
  repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right] |
    rw [omegaHaarCompletion_pair_difference_right]
  repeat rw [left_distrib]
  repeat rw [right_distrib]
  repeat rw [mul_neg]
  let a := B p t y
  let c₁ := c.r*B p t u
  let c₂ := c.x*B p t v
  let c₃ := c.b*a
  let c₄ := c.y*B p t z
  let f := c.r*a
  let g := c.x*a
  calc
    _ = (c₁+c₂)+(c₃+c₄)+(f+-f)+(g+-g) := by rw [add_neg_cancel,add_neg_cancel,add_zero,add_zero]
    _ = _ := by dsimp only [a,c₁,c₂,c₃,c₄,f,g]; ac_rfl

theorem same_pair_map_first (p : N) (u v y z : H p) (rho m l : F) (L : H p → H p)
    (ha : ∀ a b, L (A p a b) = A p (L a) (L b))
    (hs : ∀ a b, L (S p a b) = S p a (L b))
    (hu : L u = write2 p u v ((omegaRealTwo*omegaRealTwo)*l + -omegaRealTwo+𝟙) (-omegaRealTwo))
    (hv : L v = write2 p u v (omegaRealTwo*l) (𝟙 + -omegaRealTwo))
    (hy : L (L (D p y (S p rho v))) = D p y (S p rho v))
    (hz : L (L (D p z (S p (m*rho) v))) = D p z (S p (m*rho) v)) (c : Col F) :
    L (L (write4 p u v y z c)) = write4 p u v y z (first4 l m rho 𝟙 c) := by
  rw [split_first p u v y z rho m c, split_first p u v y z rho m (first4 l m rho 𝟙 c)]
  rw [ha,ha,write2_square_action p u v L ha hs l hu hv]
  unfold write2
  rw [ha,ha,hs,hs,hs,hs,hy,hz]
  unfold first4
  dsimp only
  rw [add_assoc,neg_add_cancel,add_zero]

theorem same_pair_map_second (p : N) (u v y z : H p) (m : F) (L : H p → H p)
    (ha : ∀ a b, L (A p a b) = A p (L a) (L b))
    (hs : ∀ a b, L (S p a b) = S p a (L b))
    (hu : L (L (D p u y)) = D p u y)
    (hv : L (L (D p v y)) = D p v y)
    (hy : L y = write2 p y z ((omegaRealTwo*omegaRealTwo)*m + -omegaRealTwo+𝟙) (-omegaRealTwo))
    (hz : L z = write2 p y z (omegaRealTwo*m) (𝟙 + -omegaRealTwo)) (c : Col F) :
    L (L (write4 p u v y z c)) = write4 p u v y z (second4 m 𝟙 c) := by
  rw [split_second p u v y z c, split_second p u v y z (second4 m 𝟙 c)]
  rw [ha,ha,write2_square_action p y z L ha hs m hy hz]
  unfold write2
  rw [ha,ha,hs,hs,hs,hs,hu,hv]
  unfold second4
  dsimp only
  rw [add_assoc,neg_add_cancel,add_zero]

theorem identity_mix (p : N) (v y z : H p) (rho m : F) :
    D p z (S p (m*rho) v) =
      D p (S p m (D p y (S p rho v))) (D p (S p m y) z) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  repeat first | rw [omegaHaarCompletion_pair_difference_right] | rw [omegaHaarCompletion_pair_scale_right]
  have h (x y z : F) :
      z + -((m*rho)*x) = m*(y+ -(rho*x)) + -(m*y+ -z) := by
    rw [left_distrib,mul_neg,neg_add,neg_neg,mul_assoc]
    calc
      _ = (z+ -(m*(rho*x)))+(m*y+ -(m*y)) := by rw [add_neg_cancel,add_zero]
      _ = _ := by ac_rfl
  exact h _ _ _

theorem middle_difference (p : N) (b d m : TreeN) (c : Child (r248Arity b)) (x y : H p) :
    middle p b d m c (D p x y) = D p (middle p b d m c x) (middle p b d m c y) := by
  rw [diff_as_add p x y,middle_add,middle_scale,← diff_as_add]

theorem diff_cancel (p : N) (x y : H p) : D p (A p x y) x = y := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    add_comm (B p t x),add_assoc,add_neg_cancel,add_zero]

theorem native_left_matrix (p : N) (b d m : TreeN) (hd : TreeN.PathLT b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) (ξ : Col F) :
    let a := r249Base p b
    let e := r249Deep p b d [c]
    let w := r249Eta p b [c]
    let r := p3bPathProjection p b d [c]
    let y := StarOverlap.visible p b d (TreeN.le_of_lt hd) c
    let z := middleProject p b d m c y
    let rho := ofQ (r249M b * inv (r249P b))
    let l := ofQ (r249Lambda b d (Word.depth [c]))
    let g := ofQ (StarCompression.gain d m)
    let U := W p a e
    U (U (write4 p w r y z ξ)) = write4 p w r y z (first4 l g rho 𝟙 ξ) := by
  let a := r249Base p b
  let e := r249Deep p b d [c]
  let w := r249Eta p b [c]
  let r := p3bPathProjection p b d [c]
  let y := StarOverlap.visible p b d (TreeN.le_of_lt hd) c
  let z := middleProject p b d m c y
  let rho := ofQ (r249M b * inv (r249P b))
  let l := ofQ (r249Lambda b d (Word.depth [c]))
  let g := ofQ (StarCompression.gain d m)
  let U := W p a e
  have ha := r249_eta_angleMode p b d (TreeN.le_of_lt hd) [c]
  have h := first_plane_actions p a e w l ha
  have hy : U (U (D p y (S p rho r))) = D p y (S p rho r) :=
    first_square_visible_remainder p b d m hd (TreeN.le_of_lt hm) c
  have ht : U (U (D p (S p g y) z)) = D p (S p g y) z :=
    middle_partner_first_square_fixed p b d m hd hm c
  have hz : U (U (D p z (S p (g*rho) r))) = D p z (S p (g*rho) r) := by
    rw [identity_mix p r y z rho g]
    unfold U at hy ht ⊢
    rw [step_difference,step_difference,step_scale,step_scale,hy,ht]
  exact same_pair_map_first p w r y z rho g l U (step_add p a e) (step_scale p a e) h.1 h.2 hy hz ξ

theorem native_right_matrix (p : N) (b d m : TreeN) (hd : TreeN.PathLE b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) (ξ : Col F) :
    let w := r249Eta p b [c]
    let r := p3bPathProjection p b d [c]
    let y := StarOverlap.visible p b d hd c
    let z := middleProject p b d m c y
    let g := ofQ (StarCompression.gain d m)
    let T := middle p b d m c
    T (T (write4 p w r y z ξ)) = write4 p w r y z (second4 g 𝟙 ξ) := by
  let w := r249Eta p b [c]
  let r := p3bPathProjection p b d [c]
  let y := StarOverlap.visible p b d hd c
  let z := middleProject p b d m c y
  let g := ofQ (StarCompression.gain d m)
  let T := middle p b d m c
  have h := middle_basis_actions p b d m hd (TreeN.le_of_lt hm) c
  have h₀ := right_old_columns p b d m hd hm c
  have hw : T (T (D p w y)) = D p w y := by
    unfold T
    rw [middle_difference,middle_difference,h₀.1,diff_cancel]
  have hr : T (T (D p r y)) = D p r y := by
    unfold T
    rw [middle_difference,middle_difference,h₀.2,diff_cancel]
  exact same_pair_map_second p w r y z g T (middle_add p b d m c) (middle_scale p b d m c) hw hr h.1 h.2 ξ

theorem native_compound_matrix (p : N) (b d m : TreeN) (hd : TreeN.PathLT b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) (ξ : Col F) :
    let a := r249Base p b
    let e := r249Deep p b d [c]
    let w := r249Eta p b [c]
    let r := p3bPathProjection p b d [c]
    let y := StarOverlap.visible p b d (TreeN.le_of_lt hd) c
    let z := middleProject p b d m c y
    let rho := ofQ (r249M b * inv (r249P b))
    let l := ofQ (r249Lambda b d (Word.depth [c]))
    let g := ofQ (StarCompression.gain d m)
    let U := W p a e
    let T := middle p b d m c
    T (T (U (U (write4 p w r y z ξ)))) = write4 p w r y z (compound l g rho 𝟙 ξ) := by
  dsimp only
  rw [native_left_matrix p b d m hd hm c ξ, native_right_matrix p b d m (TreeN.le_of_lt hd) hm c]
  rfl

end LocalStar.Rootless.NativeCompoundCoordinates
