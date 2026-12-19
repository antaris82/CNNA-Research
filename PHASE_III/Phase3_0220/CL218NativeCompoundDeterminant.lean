import Phase3_0220.CL218NativeCompoundMatrix
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): accepted candidate file candidates/CL-218/4d64e23acefe43698f096e6daa81f780/NativeCompoundDeterminant.lean, body verbatim; integrated as native module Phase3_0220.CL218NativeCompoundDeterminant; import lines renamed to integrated module names.

open CSR CRing TField TOField
namespace LocalStar.Rootless.NativeCompoundDeterminant
open CollectiveSpectrum NativeCompoundMatrix PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

structure Mat (K : Type) where
  a : K
  b : K
  c : K
  d : K

section Formula
variable {K : Type} [Add K] [Mul K] [Neg K]

def applyMat (a : Mat K) (j k : K) : K × K :=
  (a.a*j+a.b*k,a.c*j+a.d*k)

def det (a : Mat K) : K := a.a*a.d + -(a.b*a.c)
def trace (a : Mat K) : K := a.a+a.d
def chi (a : Mat K) (x : K) : K := x*x + -(trace a*x) + det a

def leftResponse (a : Mat K) (u x : K) : K :=
  (a.b+a.d+ -u)*x+(a.a+ -a.b+ -det a)

def rightResponse (b : Mat K) (m u x : K) : K :=
  (b.a+ -u+m*b.c)*x+(b.d+ -(m*b.c)+ -det b)

def block (a b : Mat K) (m r : K) (z : Col K) : Col K :=
  let p := r*(z.b+m*z.y)
  let v := applyMat a z.r (z.x+p)
  let j := v.2+ -p
  let q := v.1+j
  let w := applyMat b (z.b+q) z.y
  ⟨v.1,j,w.1+ -q,w.2⟩

def blockDet (a b : Mat K) (m r u z x : K) : K :=
  let i := block a b m r ⟨u,z,z,z⟩
  let j := block a b m r ⟨z,u,z,z⟩
  let k := block a b m r ⟨z,z,u,z⟩
  let l := block a b m r ⟨z,z,z,u⟩
  det4 ⟨x+ -i.r,-i.x,-i.b,-i.y⟩ ⟨-j.r,x+ -j.x,-j.b,-j.y⟩
    ⟨-k.r,-k.x,x+ -k.b,-k.y⟩ ⟨-l.r,-l.x,-l.b,x+ -l.y⟩
end Formula

theorem block_factor {K : Type} [CRing K] (a b : Mat K) (m r x : K) :
    blockDet a b m r 𝟙 𝟘 x = chi a x * chi b x +
      -(r*x*leftResponse a 𝟙 x*rightResponse b m 𝟙 x) := by
  let j := TreeN.succ
  let n₀ := TreeN.zero
  let n₁ := j n₀
  let n₂ := j n₁
  let n₃ := j n₂
  let n₄ := j n₃
  let n₅ := j n₄
  let n₆ := j n₅
  let n₇ := j n₆
  let n₈ := j n₇
  let n₉ := j n₈
  let nₓ := j n₉
  let A : Mat PE := ⟨PE.var n₀,PE.var n₁,PE.var n₂,PE.var n₃⟩
  let B : Mat PE := ⟨PE.var n₄,PE.var n₅,PE.var n₆,PE.var n₇⟩
  let M := PE.var n₈
  let R := PE.var n₉
  let X := PE.var nₓ
  have hc : polyCheck (blockDet A B M R PE.one PE.zero X)
    (chi A X * chi B X + -(R*X*leftResponse A PE.one X*rightResponse B M PE.one X)) = true := by
    decide +kernel
  cases a
  cases b
  rename_i a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  exact polyCheck_sound (ρ := lookup [a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄,m,r,x]) hc

def squaredMat {K : Type} [Add K] [Mul K] [Neg K] (l u : K) : Mat K :=
  let t := u+u
  let a := t*t*l+ -t+u
  let b := t*l
  let c := -t
  let d := u+ -t
  ⟨a*a+b*c,a*b+b*d,c*a+d*c,c*b+d*d⟩

private theorem mat_mul_assoc {K : Type} [CRing K] (a b c d j k : K) :
    a*(a*j+b*k)+b*(c*j+d*k) = (a*a+b*c)*j+(a*b+b*d)*k := by
  rw [left_distrib a,left_distrib b,right_distrib,right_distrib]
  repeat rw [← mul_assoc]
  rw [add_add_add_comm]

private theorem mat_mul_assoc₂ {K : Type} [CRing K] (a b c d j k : K) :
    c*(a*j+b*k)+d*(c*j+d*k) = (c*a+d*c)*j+(c*b+d*d)*k := by
  rw [left_distrib c,left_distrib d,right_distrib,right_distrib]
  repeat rw [← mul_assoc]
  rw [add_add_add_comm]

theorem square_matrix {K : Type} [CRing K] (l u j k : K) :
    planeSquare l u j k = applyMat (squaredMat l u) j k := by
  unfold planeSquare plane squaredMat applyMat
  apply Prod.ext
  · exact mat_mul_assoc _ _ _ _ _ _
  · exact mat_mul_assoc₂ _ _ _ _ _ _

theorem compound_block {K : Type} [CRing K] (l m r u : K) (z : Col K) :
    compound l m r u z = block (squaredMat l u) (squaredMat m u) m r z := by
  dsimp only [compound,first4,second4,block]
  simp only [square_matrix]

theorem centered_plane {K : Type} [CRing K] (l x : K) :
    chi (squaredMat l 𝟙) (x+𝟙) = x*x+(decay l+decay l)*(x+𝟙) := by
  let L := PE.var TreeN.zero
  let X := PE.var TreeN.one
  let t := PE.one+PE.one
  let f := t+t
  let a := (f+f)*L*(PE.one+ -L)
  have hc : polyCheck (chi (squaredMat L PE.one) (X+PE.one))
    (X*X+(a+a)*(X+PE.one)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [l,x]) hc

theorem left_plane_response {K : Type} [CRing K] (l x : K) :
    leftResponse (squaredMat l 𝟙) 𝟙 (x+𝟙) = -(decay l*(x+𝟙+𝟙)) := by
  let L := PE.var TreeN.zero
  let X := PE.var TreeN.one
  let t := PE.one+PE.one
  let f := t+t
  let a := (f+f)*L*(PE.one+ -L)
  have hc : polyCheck (leftResponse (squaredMat L PE.one) PE.one (X+PE.one))
    (-(a*(X+PE.one+PE.one))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [l,x]) hc

theorem right_plane_response {K : Type} [CRing K] (l x : K) :
    rightResponse (squaredMat l 𝟙) l 𝟙 (x+𝟙) = -(decay l*(x+𝟙+𝟙)) := by
  let L := PE.var TreeN.zero
  let X := PE.var TreeN.one
  let t := PE.one+PE.one
  let f := t+t
  let a := (f+f)*L*(PE.one+ -L)
  have hc : polyCheck (rightResponse (squaredMat L PE.one) L PE.one (X+PE.one))
    (-(a*(X+PE.one+PE.one))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [l,x]) hc

def joinFormula {K : Type} [Add K] [Mul K] [Neg K] (a b r u x : K) : K :=
  (x*x+(a+a)*(x+u))*(x*x+(b+b)*(x+u)) +
    -(r*(x+u)*(-(a*(x+u+u)))*(-(b*(x+u+u))))

theorem factor_join {K : Type} [CRing K] (a b r x : K) :
    joinFormula a b r 𝟙 x = reduced a b r 𝟙 x := by
  let A := PE.var TreeN.zero
  let B := PE.var TreeN.one
  let R := PE.var TreeN.two
  let X := PE.var (TreeN.succ TreeN.two)
  have hc : polyCheck (joinFormula A B R PE.one X) (reduced A B R PE.one X) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a,b,r,x]) hc

theorem characteristic {K : Type} [CRing K] (l m r x : K) :
    characteristicShift l m r 𝟙 𝟘 x = reduced (decay l) (decay m) r 𝟙 x := by
  dsimp only [characteristicShift]
  simp only [compound_block]
  change blockDet (squaredMat l 𝟙) (squaredMat m 𝟙) m r 𝟙 𝟘 (x+𝟙) = _
  rw [block_factor,centered_plane,centered_plane,left_plane_response,right_plane_response]
  exact factor_join _ _ _ _

end LocalStar.Rootless.NativeCompoundDeterminant
