import NativeRingMacro

open CSR CRing LocalStar
open LocalStar.PolyId LocalStar.CNNA27.PathProof

namespace CNNA.RingStress

variable {K : Type}

theorem ext_exact (s t : List K) :
    Ext s t ↔ ∃ p, t = s ++ p := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h.tail []
    exact ⟨p, (List.append_nil t).symm.trans hp⟩
  · rintro ⟨p, rfl⟩
    exact ⟨fun l => ⟨p ++ l, List.append_assoc s p l⟩⟩

variable [CRing K]

theorem append_val {s t : List K} {x : K} {a : PE}
    (h : Val s x t a) (p : List K) : Val s x (t ++ p) a := by
  have g : Ext t (t ++ p) := (ext_exact _ _).mpr ⟨p,rfl⟩
  exact ⟨link h.ext g, fun l => weakening h g l⟩

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem wide_atoms (a b c d e f g h i j k l m n p q r s : K) :
    a+b+c+d+e+f+g+h+i+j+k+l+m+n+p+q+r+s =
      s+r+q+p+n+m+l+k+j+i+h+g+f+e+d+c+b+a := by
  cnna27_ring

theorem wide_atoms_fast (a b c d e f g h i j k l m n p q r s : K) :
    a+b+c+d+e+f+g+h+i+j+k+l+m+n+p+q+r+s =
      s+r+q+p+n+m+l+k+j+i+h+g+f+e+d+c+b+a := by
  cnna27_ring_fast

theorem wide_products (a b c d e f g h i j k l m n p q r s : K) :
    (a*b+c*d+e*f+g*h+i*j+k*l+m*n+p*q+r*s) +
      (a*s + b*r) =
      (s*a + r*b) + (s*r+q*p+n*m+l*k+j*i+h*g+f*e+d*c+b*a) := by
  cnna27_ring_fast

theorem mixed_opaque (f : K → K) (x y z : K) :
    (f x + f y) * (f z + -f x) =
      f x * f z + f y * f z + -(f x * f x) + -(f y * f x) := by
  cnna27_ring

theorem suffix_repeated (x y z : K) :
    (x + (y*z + -x)) * (𝟙 + -𝟘) = y*z := by
  cnna27_ring_fast

theorem no_atoms_poly : ((𝟙 : K) + -𝟙) * 𝟙 = 𝟘 := by
  cnna27_ring

end CNNA.RingStress
