import Phase3_0260.CL241EdgeTransfer
import Phase3_0221.CL219StarSampling
import Phase3_0087.RadialFlowTail

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.SelectedEdgeReturn
open EdgeTransfer OtherRoot RootLayer StarSampling StarCompression VisibleStride

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "Y" => omegaSelectedWordNode o
local notation "J" k => Child (r248Arity k)
local notation "F" => TreeR QStar

theorem entering_edge_fixed (p u : N) (i m l : TreeN) :
    move p (omegaStep o u i) m l (U p (u,i)) = U p (u,i) := by
  rw [move, rebase_unit, outside_fixed _ _ _ _ _ (omega_not_inCone_child_parent o u i),
    rebase_unit]

theorem signed_gain_at_each_depth (p u : N) (n m h : TreeN) (i j : J n) :
    ∃ w : R248Word n, Word.depth (appL w [i]) = s h ∧
      let f := U p (Y u (appL w [i]),j.idx)
      let e := U p (u,i.idx)
      let a := B p (move p u n m e) f
      B p e f = 𝟘 ∧ a < 𝟘 ∧ 𝟘 < a*a := by
  obtain ⟨w, hw, hs⟩ := every_depth p u n m h i j
  obtain ⟨before, after⟩ := target_gain p u n m i j w
  exact ⟨w, hw, before, hs, after⟩

theorem affine_row_equalizes (a b c d t : F) (hc : c ≠ 𝟘) (hab : a ≠ b) :
    c * (t + d*a) = c * (t + d*b) ↔ d = 𝟘 := by
  constructor
  · intro h
    have eq := TreeR.mul_left_cancel_of_ne hc h
    have ep : d*a = d*b := add_left_cancel eq
    exact TreeR.eq_zero_of_mul_eq_zero_of_ne
      (show a + -b ≠ 𝟘 from fun hz => hab (by
        have hzb := congrArg (fun y : F => y + b) hz
        rw [add_assoc, neg_add_cancel, add_zero, zero_add] at hzb
        exact hzb))
      (by rw [mul_comm, left_distrib, mul_neg, ep, add_neg_cancel])
  · intro h
    rw [h, zero_mul, zero_mul]

theorem affine_row_resonance (a b c t : F) (hc : c ≠ 𝟘) (hab : a ≠ b)
    (k m : TreeN) :
    let d := ofQ (StarSampling.four (gain k m) + -𝟙)
    c * (t + d*a) = c * (t + d*b) ↔
      (k = o ∧ m = TreeN.one) ∨ (k = TreeN.one ∧ m = StarSampling.seven) := by
  dsimp only
  rw [affine_row_equalizes a b c _ t hc hab, ← ofQ_zero]
  constructor
  · intro h
    apply (arity_iff k m).mp
    have hh := congrArg (fun z : QStar => z + 𝟙) (ofQ_injective h)
    rw [add_assoc, neg_add_cancel, add_zero, zero_add] at hh
    exact hh
  · intro h
    rw [(arity_iff k m).mpr h, add_neg_cancel]

theorem ordered_affine_row_resonance (a b c t : F) (hc : c ≠ 𝟘) (hab : a ≠ b)
    (j k m : TreeN) (hk : TreeN.PathLT j k) :
    let d := ofQ (StarSampling.four (gain k m) + -𝟙)
    c * (t + d*a) = c * (t + d*b) ↔ k = TreeN.one ∧ m = StarSampling.seven := by
  dsimp only
  have h := affine_row_resonance a b c t hc hab k m
  dsimp only at h
  rw [h]
  exact ⟨fun h => h.elim
    (fun h₀ => False.elim (TreeN.not_lt_zero j (h₀.left ▸ hk))) id,
    Or.inr⟩

theorem native_radial_tail (p u : N) (b : TreeN)
    (w : Word (Child (s (s b)))) (a : Child (s (s b))) :
    let T := p3ckFlowTail p u b
    r164EdgeCoord p T (omegaParent o u,omegaIncoming o u) = 𝟘 ∧
    r164EdgeCoord p T (omegaSelectedPrimitiveEdge o u w a) =
      ofQ (omegaGeometricVariationProfile (s b) (Word.depth w)) ∧
    B p T T = ofQ (inv (𝟙 + -inv (omegaNoteArity (s b))) + -𝟙) :=
  ⟨p3ck_tail_incoming p u b, p3ck_tail_selected p u b w a, p3ck_tail_energy p u b⟩

def readCoefficient (n : TreeN) : F := -coeff (-𝟙) (s n)

def rowValue (a c t : F) (n : TreeN) : F :=
    c * (t + readCoefficient n * a)

theorem row_period_three (a c t : F) (n : TreeN) :
    rowValue a c t (s (s (s n))) = rowValue a c t n := by
  unfold rowValue readCoefficient
  rw [three_period (s n)]

def deepValue (a c t residual : F) (n : TreeN) : F :=
    rowValue a c t n + if UnaryPath.iterate Bool.not n false then residual else 𝟘

theorem row_returns_deep_differs (a c t residual : F) (h : residual ≠ 𝟘) :
    let n := s (s (s o))
    let m := s (s (s n))
    rowValue a c t n = rowValue a c t o ∧
    deepValue a c t residual n ≠ deepValue a c t residual o ∧
    deepValue a c t residual m = deepValue a c t residual o := by
  dsimp only
  have hrow := row_period_three a c t o
  have hrow' := row_period_three a c t (s (s (s o)))
  refine ⟨hrow, ?_, ?_⟩
  · unfold deepValue
    rw [hrow]
    change rowValue a c t o + residual ≠ rowValue a c t o + 𝟘
    exact fun eq => h (add_left_cancel eq)
  · unfold deepValue
    rw [hrow', hrow]
    rfl

end LocalStar.Rootless.SelectedEdgeReturn
