import Rootless_Global.G659HaarTwistedLieBridge

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r177LorentzSigns : R175Coordinates := ⟨𝟙,-𝟙,-𝟙,-𝟙⟩
def r177SplitSigns : R175Coordinates := ⟨𝟙,-𝟙,𝟙,-𝟙⟩
def r177LorentzPESigns : Cliff.V4 PE := ⟨PE.one,-PE.one,-PE.one,-PE.one⟩
def r177SplitPESigns : Cliff.V4 PE := ⟨PE.one,-PE.one,PE.one,-PE.one⟩

def r177LBracket (B C : r175Biv) : r175Biv := Cliff.bbrG 𝟙 (-𝟙) (-𝟙) (-𝟙) B C
def r177SBracket (B C : r175Biv) : r175Biv := Cliff.bbrG 𝟙 (-𝟙) 𝟙 (-𝟙) B C
def r177LPEBracket (B C : Cliff.Biv PE) : Cliff.Biv PE := Cliff.bbrG PE.one (-PE.one) (-PE.one) (-PE.one) B C
def r177SPEBracket (B C : Cliff.Biv PE) : Cliff.Biv PE := Cliff.bbrG PE.one (-PE.one) PE.one (-PE.one) B C

def r177Mixed {K : Type} (q b c d e : K) : Cliff.Biv K := ⟨q,b,c,d,e,q⟩
def r177Full {K : Type} (a b c d e f : K) : Cliff.Biv K := ⟨a,b,c,d,e,f⟩

structure r177Closed (g : R175Coordinates) (S : r175Biv → Prop) : Prop where
  plus : ∀ B C, S B → S C → S (Cliff.addB B C)
  scale : ∀ k B, S B → S (Cliff.smulB k B)
  minus : ∀ B, S B → S (Cliff.negB B)
  bracket : ∀ B C, S B → S C → S (Cliff.bbrG g.y1 g.y2 g.y3 g.y4 B C)

def r177Generated (g : R175Coordinates) (L M B : r175Biv) : Prop :=
  ∀ S : r175Biv → Prop, r177Closed g S → S L → S M → S B

theorem r177Generated_closed (g : R175Coordinates) (L M : r175Biv) : r177Closed g (r177Generated g L M) := by
  constructor
  · intro B C hB hC S hS hL hM
    exact hS.plus B C (hB S hS hL hM) (hC S hS hL hM)
  · intro k B hB S hS hL hM
    exact hS.scale k B (hB S hS hL hM)
  · intro B hB S hS hL hM
    exact hS.minus B (hB S hS hL hM)
  · intro B C hB hC S hS hL hM
    exact hS.bracket B C (hB S hS hL hM) (hC S hS hL hM)

theorem r177Closed_cancelScale (g : R175Coordinates) (S : r175Biv → Prop) (h : r177Closed g S)
    (k l : R175Scalar) (B : r175Biv) (hi : k*l=𝟙) (hm : S (Cliff.smulB l B)) : S B := by
  have hs := h.scale k _ hm
  rw [r175Scale_twice,hi,r175Scale_one] at hs
  exact hs

theorem r177Closed_negNeg (g : R175Coordinates) (S : r175Biv → Prop) (h : r177Closed g S)
    (B : r175Biv) (hB : S (Cliff.negB B)) : S B := by
  have h' := h.minus _ hB
  have he : Cliff.negB (Cliff.negB B)=B := by
    apply Cliff.biv_ext <;> exact neg_neg _
  rw [he] at h'
  exact h'

theorem r177Six_span (g : R175Coordinates) (S : r175Biv → Prop) (h : r177Closed g S)
    (h1 : S r175E12) (h2 : S r175E13) (h3 : S r175E23) (h4 : S r175E14) (h5 : S r175E24) (h6 : S r175E34) (B : r175Biv) : S B := by
  have hs := h.plus _ _ (h.plus _ _ (h.plus _ _ (h.scale B.b12 _ h1) (h.scale B.b13 _ h2))
    (h.plus _ _ (h.scale B.b23 _ h3) (h.scale B.b14 _ h4))) (h.plus _ _ (h.scale B.b24 _ h5) (h.scale B.b34 _ h6))
  have he : Cliff.addB (Cliff.addB (Cliff.addB (Cliff.smulB B.b12 r175E12) (Cliff.smulB B.b13 r175E13))
    (Cliff.addB (Cliff.smulB B.b23 r175E23) (Cliff.smulB B.b14 r175E14)))
    (Cliff.addB (Cliff.smulB B.b24 r175E24) (Cliff.smulB B.b34 r175E34))=B := by
    apply Cliff.biv_ext <;> simp only [Cliff.addB,Cliff.smulB,r175E12,r175E13,r175E23,r175E14,r175E24,r175E34,
      mul_one,mul_zero,add_zero,zero_add]
  rw [he] at hs
  exact hs

theorem r177Positive_add (x y : R175Scalar) (hx : 𝟘 < x) (hy : 𝟘 < y) : 𝟘 < x+y :=
  (TreeR.pos_iff _).2 (TreeR.rpos_add ((TreeR.pos_iff _).1 hx) ((TreeR.pos_iff _).1 hy))

theorem r177Positive_add_nonneg (x y : R175Scalar) (hx : 𝟘 < x) (hy : 𝟘 ≤ y) : 𝟘 < x+y :=
  (TreeR.pos_iff _).2 (TreeR.rpos_add_nonneg ((TreeR.pos_iff _).1 hx) ((TreeR.nonneg_iff _).1 hy))

theorem r177Positive_leftInverse (x : R175Scalar) (hx : 𝟘 < x) : ∃ y, y*x=𝟙 := by
  obtain ⟨y,hy⟩ := TreeR.exists_inv_of_apart (x:=x) (Or.inr hx)
  exact ⟨y,(mul_comm y x).trans hy⟩

end Rootless
end LocalStar
