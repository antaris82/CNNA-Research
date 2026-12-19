import Phase3_0220.CL218NativeCompoundGram
import Phase3_0220.CL218NativeCompoundDeterminant
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): accepted candidate file candidates/CL-218/4d64e23acefe43698f096e6daa81f780/NativeCompoundEndpoint.lean, body verbatim; integrated as native module Phase3_0220.CL218NativeCompoundEndpoint; import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeCompoundEndpoint
open CollectiveSpectrum NativeCompoundMatrix NativeCompoundCoordinates NativeCompoundDeterminant
open NativeCompoundClosure NativeCompoundCouplings NativeCompoundGram PolyId

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "W" => omegaHaarCompletion_responseStep

def originRead {K : Type} [Add K] [Mul K] (l m rho : K) (z : Col K) : K :=
  (z.r+z.x*l)+(z.b*(rho*l)+z.y*(m*(rho*l)))

def loss {K : Type} [Add K] [Mul K] [Neg K] (l m rho u z : K) : K :=
  u + -originRead l m rho (compound l m rho u ⟨u,z,z,z⟩)

def nativeLossFactor {K : Type} [Add K] [Mul K] [Neg K] (l u : K) : K :=
  let f := (u+u)+(u+u)
  (f+u)+ -((f*(f+u))*l)+(f*f)*l*l

def nativeDecay {K : Type} [Add K] [Mul K] [Neg K] (l u : K) : K :=
  let f := (u+u)+(u+u)
  (f+f)*l*(u+ -l)

theorem left_read_data {K : Type} [CRing K] (l : K) :
    (squaredMat l 𝟙).a + (squaredMat l 𝟙).c*l = 𝟙+ -decay l ∧
    (squaredMat l 𝟙).a + (squaredMat l 𝟙).c = lossFactor l := by
  let L := PE.var TreeN.zero
  constructor
  · have hc : polyCheck ((squaredMat L PE.one).a+(squaredMat L PE.one).c*L)
      (PE.one+ -nativeDecay L PE.one) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [l]) hc
  · have hc : polyCheck ((squaredMat L PE.one).a+(squaredMat L PE.one).c)
      (nativeLossFactor L PE.one) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [l]) hc

theorem right_read_data {K : Type} [CRing K] (m : K) :
    (squaredMat m 𝟙).a+ -𝟙+m*(squaredMat m 𝟙).c = -decay m := by
  let M := PE.var TreeN.zero
  have hc : polyCheck ((squaredMat M PE.one).a+ -PE.one+M*(squaredMat M PE.one).c)
    (-nativeDecay M PE.one) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [m]) hc

theorem block_origin_read {K : Type} [CRing K] (a b : Mat K) (l m rho : K) :
    originRead l m rho (block a b m rho ⟨𝟙,𝟘,𝟘,𝟘⟩) =
      (a.a+a.c*l)+((b.a+ -𝟙+m*b.c)*(a.a+a.c))*(rho*l) := by
  dsimp only [originRead,block,applyMat]
  simp only [mul_zero,add_zero,zero_add,mul_one,neg_zero]
  have h (x c q y m : K) :
      x*c*q + -(c*q) + y*c*(m*q) = (x+ -𝟙+m*y)*c*q := by
    let X := PE.var TreeN.zero
    let C := PE.var TreeN.one
    let Q := PE.var TreeN.two
    let Y := PE.var (TreeN.succ TreeN.two)
    let M := PE.var (TreeN.succ (TreeN.succ TreeN.two))
    have hc : polyCheck (X*C*Q + -(C*Q) + Y*C*(M*Q)) ((X+ -PE.one+M*Y)*C*Q) = true := by
      decide +kernel
    exact polyCheck_sound (ρ := lookup [x,c,q,y,m]) hc
  rw [right_distrib,neg_mul,h]

theorem loss_formula_native_coordinates {K : Type} [CRing K] (l m r : K) :
    loss l m r 𝟙 𝟘 = decay l + decay m*r*(l*lossFactor l) := by
  unfold loss
  rw [compound_block,block_origin_read,(left_read_data l).1,(left_read_data l).2,right_read_data]
  rw [neg_mul,neg_mul,neg_add,neg_add,neg_neg,neg_neg]
  have he : (𝟙 : K)+(-𝟙+decay l) = decay l := by rw [← add_assoc,add_neg_cancel,zero_add]
  rw [add_assoc (-𝟙),← add_assoc 𝟙,add_neg_cancel,zero_add,mul_mul_mul_comm,mul_comm (lossFactor l) l]


theorem origin_pair (p : N) (w r y z : H p) (l q m : F) (G : Gram p w r y z l q m)
    (ξ : Col F) : B p w (write4 p w r y z ξ) = (ξ.r+ξ.x*l)+(ξ.b*q+ξ.y*(m*q)) := by
  unfold write4 write2
  repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right]
  rw [G.ww,G.wr,G.wy,G.wz,mul_one]

theorem actual_matrix_and_polynomial (p : N) (b d m : TreeN) (hd : TreeN.PathLT b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) :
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
    Function.Injective (write4 p w r y z) ∧
    (∀ ξ, T (T (U (U (write4 p w r y z ξ)))) = write4 p w r y z (compound l g rho 𝟙 ξ)) ∧
    (∀ x, characteristicShift l g rho 𝟙 𝟘 x = reduced (decay l) (decay g) rho 𝟙 x) := by
  exact ⟨native_coordinates_injective p b d m hd hm c,native_compound_matrix p b d m hd hm c,
    NativeCompoundDeterminant.characteristic _ _ _⟩

theorem native_first_loss (p : N) (b d m : TreeN) (hd : TreeN.PathLT b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) :
    let a := r249Base p b
    let e := r249Deep p b d [c]
    let w := r249Eta p b [c]
    let rho := ofQ (r249M b * inv (r249P b))
    let l := ofQ (r249Lambda b d (Word.depth [c]))
    let g := ofQ (StarCompression.gain d m)
    let U := W p a e
    let T := middle p b d m c
    𝟙 + -B p w (T (T (U (U w)))) = decay l + decay g*rho*(l*lossFactor l) := by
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
  let i : Col F := ⟨𝟙,𝟘,𝟘,𝟘⟩
  have hw : w = write4 p w r y z i := by
    unfold write4 write2 i
    dsimp only
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,
      omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero,
      omegaHaarCompletion_add_zero]
  change 𝟙 + -B p w (T (T (U (U w)))) = _
  rw [show T (T (U (U w))) = write4 p w r y z (compound l g rho 𝟙 i) from
    (congrArg (fun x => T (T (U (U x)))) hw).trans (native_compound_matrix p b d m hd hm c i)]
  rw [origin_pair p w r y z l (rho*l) g (actual_gram p b d m hd hm c)]
  exact loss_formula_native_coordinates l g rho

end LocalStar.Rootless.NativeCompoundEndpoint
