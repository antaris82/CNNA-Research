import SuccessorRationalReduction
import TwoModuloFour

open CSR CRing TField TreeR
namespace LocalStar.Rootless.BinarySuccessorObstruction
open SuccessorSupport SuccessorRationalReduction SuccessorNonsquare PolyId FTree
local instance : DecidableEq QStar := LocalStar.decEqK

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "b₀" => TreeN.zero
local notation "b₁" => TreeN.one

private def five {K : Type} [Add K] (o : K) : K := SuccessorNonsquare.four o+o
private def seven {K : Type} [Add K] (o : K) : K := (SuccessorNonsquare.four o+two o)+o
private def eight {K : Type} [Add K] (o : K) : K := two (SuccessorNonsquare.four o)
private def three {K : Type} [Add K] (o : K) : K := two o+o

private def cube {K : Type} [Mul K] (x : K) : K := (x*x)*x

private def x₀ : QStar := cube (inv (two 𝟙))
private def u₁ : QStar := cube (inv (three 𝟙))
private def x₁ : QStar := five 𝟙 * u₁

private theorem cube_pair {K : Type} [CRing K] (r t : K) : cube r*cube t = cube (r*t) := by
  let R := PE.var TreeN.zero
  let T := PE.var TreeN.one
  exact polyCheck_sound (lookup [r,t]) (show polyCheck (cube R*cube T) (cube (R*T)) = true from by decide +kernel)

private theorem alternate {K : Type} [CRing K] (d m t : K) :
    (d*t+ -(m*t))*(m*t) = (m*(d+ -m))*(t*t) := by
  let D := PE.var TreeN.zero
  let M := PE.var TreeN.one
  let T := PE.var TreeN.two
  exact polyCheck_sound (lookup [d,m,t]) (show
    polyCheck ((D*T+ -(M*T))*(M*T)) ((M*(D+ -M))*(T*T)) = true from by decide +kernel)

private theorem raw_gap {K : Type} [CRing K] (k t : K) :
    (t*t)*(k*t) = k*cube t := by
  let V := PE.var TreeN.zero
  let T := PE.var TreeN.one
  exact polyCheck_sound (lookup [k,t]) (show polyCheck ((T*T)*(V*T)) (V*cube T) = true from by decide +kernel)

private theorem gap_raw (b : TreeN) :
    ffGapAdjacent b = natCast (TreeN.succ b)*cube (inv (r249P b)) := by
  unfold ffGapAdjacent
  rw [p3cy_adjacent_lambda_exact,raw_gap]

private theorem numerators {K : Type} [CRing K] :
    ((𝟙 : K)*(cube (two 𝟙)+ -𝟙) = seven 𝟙)
      ∧ (two (𝟙 : K)*(cube (three 𝟙)+ -two 𝟙) = two 𝟙*(five 𝟙*five 𝟙)) := by
  let O := PE.one
  exact ⟨polyCheck_sound (lookup []) (show
      polyCheck (O*(cube (two O)+ -O)) (seven O) = true from by decide +kernel),
    polyCheck_sound (lookup []) (show
      polyCheck (two O*(cube (three O)+ -two O)) (two O*(five O*five O)) = true from by decide +kernel)⟩

private theorem small_casts :
    (natCast (K := QStar) (TreeN.succ b₀) = 𝟙) ∧ (r249P b₀ = two 𝟙) ∧
      (natCast (K := QStar) (TreeN.succ b₁) = two 𝟙) ∧ (r249P b₁ = three 𝟙) := by
  simp only [r249P,r248Arity,two,three,add_assoc]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem small_nonzero : (two 𝟙 : QStar) ≠ 𝟘 ∧ (three 𝟙 : QStar) ≠ 𝟘 := by
  rw [← small_casts.2.1,← small_casts.2.2.2]
  exact ⟨TField.natCast_succ_ne_zero _,TField.natCast_succ_ne_zero _⟩

private theorem inv_cube_pair (r : QStar) (hr : r ≠ 𝟘) : cube r*cube (inv r) = 𝟙 := by
  rw [cube_pair,mul_inv_cancel' hr]
  unfold cube
  rw [one_mul,one_mul]

private theorem defect₀ : defect b₀ = seven 𝟙*(x₀*x₀) := by
  unfold defect ffAngleEnergyQ
  rw [gap_raw,small_casts.1,small_casts.2.1]
  change (𝟙 + -(𝟙*x₀))*(𝟙*x₀) = _
  calc
    _ = (cube (two 𝟙)*x₀ + -(𝟙*x₀))*(𝟙*x₀) := by
      rw [show cube (two 𝟙)*x₀ = 𝟙 from inv_cube_pair _ small_nonzero.1]
    _ = _ := by rw [alternate,numerators.1]

private theorem defect₁ : defect b₁ = two 𝟙*(x₁*x₁) := by
  unfold defect ffAngleEnergyQ
  rw [gap_raw,small_casts.2.2.1,small_casts.2.2.2]
  change (𝟙 + -(two 𝟙*u₁))*(two 𝟙*u₁) = _
  calc
    _ = (cube (three 𝟙)*u₁ + -(two 𝟙*u₁))*(two 𝟙*u₁) := by
      rw [show cube (three 𝟙)*u₁ = 𝟙 from inv_cube_pair _ small_nonzero.2]
    _ = (two 𝟙*(five 𝟙*five 𝟙))*(u₁*u₁) := by rw [alternate,numerators.2]
    _ = _ := by
      unfold x₁
      let V := PE.var TreeN.zero
      let O := PE.one
      exact polyCheck_sound (lookup [u₁]) (show
        polyCheck ((two O*(five O*five O))*(V*V)) (two O*((five O*V)*(five O*V))) = true from by decide +kernel)

private theorem prep {K : Type} [CRing K] (q t : K) :
    (two 𝟙*q*t)*(two 𝟙*q*t) = two 𝟙*((q*q)*(two 𝟙*(t*t))) := by
  let Q := PE.var TreeN.zero
  let V := PE.var TreeN.one
  let O := PE.one
  have hc : polyCheck ((two O*Q*V)*(two O*Q*V)) (two O*((Q*Q)*(two O*(V*V)))) = true := by
    decide +kernel
  exact polyCheck_sound (lookup [q,t]) hc

private theorem cross {K : Type} [CRing K] (a b : K) :
    two 𝟙*((a*a)*(seven 𝟙*(b*b))) =
      twoModFour 𝟙 (three 𝟙)*((a*b)*(a*b)) := by
  let V := PE.var TreeN.zero
  let W := PE.var TreeN.one
  let O := PE.one
  have hc : polyCheck (two O*((V*V)*(seven O*(W*W))))
    (twoModFour O (three O)*((V*W)*(V*W))) = true := by decide +kernel
  exact polyCheck_sound (lookup [a,b]) hc

private theorem cancel_scale {K : Type} [CRing K] (a b c : K) :
    (a*b)*(a*b) = (a*a)*(b*b) ∧ (c*(a*a))*(b*b) = c*((a*b)*(a*b)) := by
  let A := PE.var TreeN.zero
  let B := PE.var TreeN.one
  let C := PE.var TreeN.two
  exact ⟨polyCheck_sound (lookup [a,b,c]) (show polyCheck ((A*B)*(A*B)) ((A*A)*(B*B)) = true from by decide +kernel),
    polyCheck_sound (lookup [a,b,c]) (show polyCheck ((C*(A*A))*(B*B)) (C*((A*B)*(A*B))) = true from by decide +kernel)⟩

theorem concrete_square_test (q : QStar) :
    (q*q)*defect b₁ ≠
      (ffExtraScale b₁ (TreeN.succ b₁)*ffExtraScale b₁ (TreeN.succ b₁))*defect b₀ := by
  intro h
  let a := ffExtraScale b₁ (TreeN.succ b₁)
  let t := a*x₀
  let v := two 𝟙*q*x₁
  let k := twoModFour (𝟙 : QStar) (three 𝟙)
  have h₀ : x₀ ≠ 𝟘 := by
    intro hz
    have hc := inv_cube_pair (two 𝟙) small_nonzero.1
    change cube (two 𝟙)*x₀ = 𝟙 at hc
    rw [hz,mul_zero] at hc
    exact TField.zero_ne_one hc
  have ht : t ≠ 𝟘 := TField.mul_ne_zero' (ff_extra_scale_ne_zero _ _) h₀
  have hh : v*v = k*(t*t) := by
    rw [defect₀,defect₁] at h
    change (q*q)*(two 𝟙*(x₁*x₁)) = (a*a)*(seven 𝟙*(x₀*x₀)) at h
    unfold v
    rw [prep,h]
    exact cross a x₀
  have hv : (v*inv t)*(v*inv t) = k := by
    rw [(cancel_scale v (inv t) k).1,hh,(cancel_scale t (inv t) k).2,mul_inv_cancel' ht,mul_one,mul_one]
  have hk : k = TreeQ.ofZ (α := ChildOmega) (twoModFour 𝟙 (three 𝟙)) := by
    unfold k twoModFour three SuccessorNonsquare.four two
    rw [TreeQ.ofZ_add,TreeQ.ofZ_mul]
    simp only [TreeQ.ofZ_add,TreeQ.ofZ_one]
  exact no_rational_square (three 𝟙) (v*inv t) (hv.trans hk)

theorem no_binary_matching_word_of_rational_read (p : N) (c : Child (r248Arity b₀))
    (xs : List OmegaHaarAnchorIndex)
    (hr : ∃ q : QStar, r164EdgeCoord p (p3psWord p xs (rawDetail p b₀ c))
      (selectedEdge p b₀ c) = ofQ q) :
    p3psWord p xs (ffFoilAdjacentChart p b₀ c 𝟘 𝟙) ≠
      ffFoilAdjacentTransport p b₀ b₁ c (liftChild b₀ c) (ffFoilAdjacentChart p b₀ c 𝟘 𝟙) :=
  no_matching_word_of_square_test p b₀ c xs hr concrete_square_test

end LocalStar.Rootless.BinarySuccessorObstruction
