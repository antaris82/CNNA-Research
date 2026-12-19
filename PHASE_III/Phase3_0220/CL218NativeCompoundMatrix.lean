import Phase3_0220.CL218CollectiveSpectrum
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): accepted candidate file candidates/CL-218/4d64e23acefe43698f096e6daa81f780/NativeCompoundMatrix.lean, body verbatim; integrated as native module Phase3_0220.CL218NativeCompoundMatrix; import lines renamed to integrated module names.

open CSR CRing TField TOField
namespace LocalStar.Rootless.NativeCompoundMatrix
open CollectiveSpectrum PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

section Formula
variable {K : Type} [Add K] [Mul K] [Neg K]

def plane (l u j k : K) : K × K :=
  let two := u+u
  ((two*two*l + -two+u)*j + (two*l)*k, (-two)*j+(u+ -two)*k)

def planeSquare (l u j k : K) : K × K :=
  let v := plane l u j k
  plane l u v.1 v.2

def first4 (l m rho u : K) (z : Col K) : Col K :=
  let p := rho*(z.b+m*z.y)
  let c := planeSquare l u z.r (z.x+p)
  ⟨c.1,c.2+ -p,z.b,z.y⟩

def second4 (m u : K) (z : Col K) : Col K :=
  let p := z.r+z.x
  let c := planeSquare m u (z.b+p) z.y
  ⟨z.r,z.x,c.1+ -p,c.2⟩

def compound (l m rho u : K) (z : Col K) : Col K :=
  second4 m u (first4 l m rho u z)

def characteristicShift (l m rho u z x : K) : K :=
  let f := compound l m rho u
  let i := f ⟨u,z,z,z⟩
  let j := f ⟨z,u,z,z⟩
  let k := f ⟨z,z,u,z⟩
  let l := f ⟨z,z,z,u⟩
  det4 ⟨(x+u)+ -i.r,-i.x,-i.b,-i.y⟩ ⟨-j.r,(x+u)+ -j.x,-j.b,-j.y⟩
    ⟨-k.r,-k.x,(x+u)+ -k.b,-k.y⟩ ⟨-l.r,-l.x,-l.b,(x+u)+ -l.y⟩
end Formula

end LocalStar.Rootless.NativeCompoundMatrix
