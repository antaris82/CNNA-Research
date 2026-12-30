import Phase3_0272.FTA.FMod

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

theorem dirs (k : TreeN) :
        ∃ g : C, M g = 𝟙 ∧ pw g (s k) = I := by
    obtain ⟨g,_,hg,h|h⟩ := turn (s k) (TreeN.zero_lt_succ _)
    · exact ⟨g,hg,h⟩
    · refine ⟨g*g*g,?_,?_⟩
      · rw [times,times,hg,mul_one,mul_one]
      · rw [power_mul,power_mul,h,neg_mul I (-I),mul_neg I I,neg_neg,ii,neg_mul,one_mul,neg_neg]

theorem turnAgainst (z : C) (k : TreeN) (d : F) (hd : 𝟘 < d) (h : d+d < M z) :
        ∃ g : C, M g = 𝟙 ∧ (z * pw g (s k)).1 < -d := by
    obtain ⟨g,hg,hi⟩ := dirs k
    rcases split_sum (TreeR.lt_of_lt_of_le h (norm_box z)) with hx|hy
    · rcases signs hd hx with hx'|hx'
      · exact ⟨𝟙,oneM,by rw [powerOne,mul_one];exact hx'⟩
      · refine ⟨g*g,by rw [times,hg,mul_one],?_⟩
        rw [power_mul,hi,ii,mul_neg,mul_one]
        exact hx'
    · have hzi : (z * I).1 = -z.2 := by
          change z.1*𝟘 + -(z.2*𝟙) = _
          rw [mul_zero,mul_one,zero_add]
      rcases signs hd hy with hy'|hy'
      · refine ⟨g*g*g,by rw [times,times,hg,mul_one,mul_one],?_⟩
        rw [power_mul,power_mul,hi,ii,neg_mul,one_mul,mul_neg]
        change -(z*I).1 < _
        rw [hzi,neg_neg]
        exact hy'
      · exact ⟨g,hg,by rw [hi,hzi];exact hy'⟩

def conj (x : C) : C := r173RotationInv x

theorem mod_square (x : C) : M x*M x = (conj x * x).1 := by
    rw [r86D_complexModulus_square]
    change x.1*x.1+x.2*x.2 = x.1*x.1 + -(-x.2*x.2)
    rw [neg_mul,neg_neg]

theorem expansion (p b : C) (t : F) :
    M (p+real t*b) * M (p+real t*b) =
        M p*M p + t*((conj p*b).1+(conj p*b).1 + t*(M b*M b)) := by
    have e : real t*b = (t*b.1,t*b.2) := by
        change (t*b.1 + -(𝟘*b.2), 𝟘*b.1 + t*b.2) = _
        rw [zero_mul,neg_zero,add_zero,zero_mul,zero_add]
    rw [e,r86D_complexModulus_square,r86D_complexModulus_square,r86D_complexModulus_square]
    change (p.1+t*b.1)*(p.1+t*b.1)+(p.2+t*b.2)*(p.2+t*b.2) =
        p.1*p.1+p.2*p.2 + t*((p.1*b.1 + -(-p.2*b.2))+(p.1*b.1 + -(-p.2*b.2)) +
          t*(b.1*b.1+b.2*b.2))
    rw [neg_mul,neg_neg]
    have L (x y : F) : (x+t*y)*(x+t*y) = x*x+t*(x*y+x*y+t*(y*y)) := by
        rw [left_distrib,right_distrib,right_distrib,mul_comm (t*y) x,
            mul_left_comm x t y,mul_mul_mul_comm t y t y, mul_assoc t t,
            ← add_assoc,add_assoc (x*x),left_distrib,left_distrib,← add_assoc,add_assoc,add_assoc,add_assoc]
    rw [L,L,add_add_add_comm,← left_distrib,add_add_add_comm (p.1*b.1+p.1*b.1),
        add_add_add_comm (p.1*b.1),← left_distrib]

end CNNA.WordPolar.Track.FTA
