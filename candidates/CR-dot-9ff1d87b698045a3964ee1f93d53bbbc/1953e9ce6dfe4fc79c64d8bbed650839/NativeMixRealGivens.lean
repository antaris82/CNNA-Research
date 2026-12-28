import NativeMixPhaseDensity

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixRealGivens
open NativeMixPhaseDensity NativeMixChord NativeMixAmbientError PrimitiveStrongClosure PolyId
local notation "N" => OmegaNode TreeN.zero
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "C" => r173RotationCoord
local notation "U" => r163EdgeUnit
local notation "R" => r174AmbientRotation
local notation "cap" => MarkerModulus.precision
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def opposite (q : C) : C := (-q.1,-q.2)

theorem chord_opposite (q w : C) : chord (opposite q) (opposite w) = chord q w := by
    unfold chord delta r173RotationNorm opposite
    let X := PE.var o
    let Y := PE.var (s o)
    let Z := PE.var (s (s o))
    let V := PE.var (s (s (s o)))
    have hh : polyCheck (((-X) + -(-Z))*((-X) + -(-Z))+((-Y) + -(-V))*((-Y) + -(-V)))
      ((X + -Z)*(X + -Z)+(Y + -V)*(Y + -V)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [q.1,q.2,w.1,w.2]) hh

theorem chord_symm (q w : C) : chord q w = chord w q := by
    unfold chord delta r173RotationNorm
    let X := PE.var o
    let Y := PE.var (s o)
    let Z := PE.var (s (s o))
    let V := PE.var (s (s (s o)))
    have hh : polyCheck ((X + -Z)*(X + -Z)+(Y + -V)*(Y + -V)) ((Z + -X)*(Z + -X)+(V + -Y)*(V + -Y)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [q.1,q.2,w.1,w.2]) hh

theorem neg_lt {x y : F} (h : x < y) : -y < -x := by
    have hh := TreeR.add_lt_add_right (-x) h
    rw [add_neg_cancel] at hh
    have ht := TreeR.add_lt_add_right (-y) hh
    rw [zero_add,add_right_comm y,add_neg_cancel,zero_add] at ht
    exact ht

theorem dense (q : C) (hq : r173RotationUnit q) (k : TreeN) :
    ∃ a b : Q, a*a+b*b=𝟙 ∧ chord (ofQ a,ofQ b) q ≤ cap k := by
    rcases q with ⟨u,v⟩
    change u*u+v*v=𝟙 at hq
    have hlt : (-𝟙 : F) < 𝟙 := TreeR.lt_trans (neg_lt TreeR.zero_lt_one) TreeR.zero_lt_one
    rcases TreeR.lt_cotrans u hlt with hn | hp
    · obtain ⟨x,hx⟩ := exact_parameter u v hq hn
      obtain ⟨t,ht⟩ := approximate x k
      refine ⟨(circleQ t).1,(circleQ t).2,rational_unit t,?_⟩
      rw [← circle_lift,← hx,chord_symm]
      exact ht
    · have hneg : (-u)*(-u)+(-v)*(-v)=𝟙 := by rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]; exact hq
      obtain ⟨x,hx⟩ := exact_parameter (-u) (-v) hneg (neg_lt hp)
      obtain ⟨t,ht⟩ := approximate x k
      have hh := rational_unit t
      refine ⟨-(circleQ t).1,-(circleQ t).2,?_,?_⟩
      · rw [neg_mul_neg,neg_mul_neg]; exact hh
      · rw [ofQ_neg,ofQ_neg]
        change chord (opposite (ofQ (circleQ t).1,ofQ (circleQ t).2)) (u,v) ≤ cap k
        have h1 : opposite (opposite (u,v)) = (u,v) := by unfold opposite; rw [neg_neg,neg_neg]
        rw [← h1,chord_opposite,← circle_lift]
        change chord (circle (ofQ t)) (-u,-v) ≤ cap k
        rw [← hx,chord_symm]
        exact ht

theorem real (p : N) (e f : Edge) (hne : e ≠ f) (q : C) (hq : r173RotationUnit q) :
    Approx p (R p (U p e) (U p f) q) := by
    apply relative_limit p _
    intro k
    obtain ⟨a,b,hu,hc⟩ := dense q hq (inc6 k)
    refine ⟨R p (U p e) (U p f) (ofQ a,ofQ b),NativeAllEdgeGivens.rational p e f hne a b hu,fun x => ?_⟩
    exact phase_change p (U p e) (U p f) x _ _ (r163EdgeUnit_pair_self p e) (r163EdgeUnit_pair_self p f) k hc

end LocalStar.Rootless.NativeMixRealGivens
