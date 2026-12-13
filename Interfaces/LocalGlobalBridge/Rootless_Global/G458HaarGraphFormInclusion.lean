import Rootless_Global.G455HaarFormDomain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarFormNorm_graph_bound {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p : FinPot q) :
    (omegaHaarFormNorm q hq hp).sq p ≤
      (𝟙+𝟙)*(omegaHaarWeightedForm q hq).sq p + (𝟙+𝟙)*(omegaHaarWeightedForm q hq).sq (omegaHaarSpectralPot p) := by
  let Q := omegaHaarWeightedForm q hq
  let d := omegaHaarSpectralPot p
  let c := Q.form d p
  have ht := natCast_twoPow_mul_eps (K := QStar) TreeN.zero
  rw [eps_zero,mul_one] at ht
  have h := Q.form_cs d p TreeN.zero
  change abs c + abs c ≤ natCast (twoPow TreeN.zero) * Q.sq d + eps TreeN.zero * Q.sq p at h
  rw [ht,eps_zero,one_mul,one_mul] at h
  have hc : 𝟘 ≤ abs c := abs_nonneg c
  have hE : c ≤ Q.sq d + Q.sq p := le_trans (le_abs_self c) (le_trans (le_add_of_nonneg_right hc) h)
  change Q.sq p + c ≤ (𝟙+𝟙)*Q.sq p + (𝟙+𝟙)*Q.sq d
  have h1 := add_le_add_left (Q.sq p) hE
  have h2 : Q.sq p + (Q.sq d + Q.sq p) = (𝟙+𝟙)*Q.sq p + Q.sq d := by
    rw [add_comm (Q.sq d) (Q.sq p),← add_assoc,right_distrib,one_mul]
  rw [h2] at h1
  apply le_trans h1
  apply add_le_add_left
  rw [right_distrib,one_mul]
  exact le_add_of_nonneg_right (Q.sq_nonneg d)

theorem omegaHaarFormNorm_graph_small {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p : FinPot q) (k : TreeN)
    (h1 : (omegaHaarWeightedForm q hq).sq p ≤ eps (TreeN.succ k)*eps (TreeN.succ k))
    (h2 : (omegaHaarWeightedForm q hq).sq (omegaHaarSpectralPot p) ≤ eps (TreeN.succ k)*eps (TreeN.succ k)) :
    (omegaHaarFormNorm q hq hp).sq p ≤ eps k*eps k := by
  apply le_trans (omegaHaarFormNorm_graph_bound hq hp p)
  have hpos : (𝟘 : QStar) ≤ 𝟙+𝟙 := by
    have h := add_le_add (show (𝟘 : QStar) ≤ 𝟙 from zero_le_one) (show (𝟘 : QStar) ≤ 𝟙 from zero_le_one)
    rw [zero_add] at h
    exact h
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hpos h1) (mul_le_mul_of_nonneg_left hpos h2)) ?_
  rw [← eps_succ_add k,add_mul_self]
  generalize eps (K := QStar) (TreeN.succ k)*eps (TreeN.succ k) = E
  rw [two_mul' E]
  exact le_of_eq (add4_assoc E)

theorem omegaHaarTrackedGraph_formDomain {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarCompletion q hq)
    (h : OmegaHaarTrackedOperatorGraph hq x y) : OmegaHaarTrackedFormDomain hq hp x := by
  obtain ⟨X,Y,hX,_,hBX,_,he⟩ := h
  let Q := omegaHaarWeightedForm q hq
  let Z : MC (omegaHaarFormNorm q hq hp) := {
    seq := X.seq
    mod := fun k => TreeN.maxN (X.mod (TreeN.succ k)) (Y.mod (TreeN.succ k))
    cauchy := fun k i j hi hj => by
      have hx := X.cauchy (TreeN.succ k) i j (TreeN.le_of_maxN_le_left hi) (TreeN.le_of_maxN_le_left hj)
      have hy := Y.cauchy (TreeN.succ k) i j (TreeN.le_of_maxN_le_right hi) (TreeN.le_of_maxN_le_right hj)
      apply omegaHaarFormNorm_graph_small hq hp ((X.seq i).sub (X.seq j)) k hx
      have hg : FinPot.Eqv (omegaHaarSpectralPot ((X.seq i).sub (X.seq j))) ((Y.seq i).sub (Y.seq j)) := by
        refine FinPot.Eqv.trans (omegaHaarSpectralPot_sub (X.seq i) (X.seq j)) ?_
        intro w
        change (omegaHaarSpectralPot (X.seq i)).fn w + -(omegaHaarSpectralPot (X.seq j)).fn w = (Y.seq i).fn w + -(Y.seq j).fn w
        rw [he i w,he j w]
      rw [Q.sq_congr hg]
      exact hy }
  refine ⟨Z,?_,hBX⟩
  have hZ : cls (MC.transfer (omegaHaarFormNorm_dom hq hp) Z) = cls X := cls_eq_of_seq fun _ => rfl
  exact hZ.trans hX

end Rootless
end LocalStar
