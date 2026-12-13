import Phase3_0119.SelectionTransport
import Phase3_0119.SelectionGeometry
import Rootless_Global.G593HaarFiniteEdgeProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "T" => p3selTransport
local notation "tr" => omegaTranslateEdge TreeN.zero
local notation "C" => r164EdgeCoord p
local notation "u" => r163EdgeUnit p
local notation "B" => omegaHaarCompletion_pair p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "Z" => omegaHaarCompletion_zero p

theorem p3dq_edge_translate_inverse (t : TreeZ) (e : E) :
    tr t (tr (-t) e) = e := by
  obtain ⟨v,c⟩ := e
  change (omegaTranslate TreeN.zero t (omegaTranslate TreeN.zero (-t) v),c) = (v,c)
  rw [omegaTranslate_rightInverse]

theorem p3dq_transport_coord (t : TreeZ) (X : H) (e : E) :
    C (T t p X) e = C X (tr t e) := by
  rw [r164EdgeCoord_drop,r164EdgeCoord_drop]
  obtain ⟨v,c⟩ := e
  unfold omegaRealEdgeDrop omegaTranslateEdge
  change (omegaHaarNamedEnergyCompletion_pinned p (T t p X)).potential v +
    -(omegaHaarNamedEnergyCompletion_pinned p (T t p X)).potential (omegaStep TreeN.zero v c) = _
  rw [p3sel_transport_at,p3sel_transport_at,omegaTranslate_step,add_sub_add_right]

theorem p3dq_transport_edge_unit (t : TreeZ) (e : E) :
    T t p (u e) = u (tr (-t) e) := by
  apply r164EdgeCoord_ext p
  intro f
  rw [p3dq_transport_coord,r164EdgeCoord_drop,r164EdgeCoord_drop]
  by_cases h : f = tr (-t) e
  · rw [h,p3dq_edge_translate_inverse,r163EdgeUnit_drop_self,r163EdgeUnit_drop_self]
  · have hn : tr t f ≠ e := by
      intro he
      apply h
      apply omegaTranslateEdge_injective TreeN.zero t
      rw [he,p3dq_edge_translate_inverse]
    rw [r163EdgeUnit_drop_other p e (tr t f) hn,r163EdgeUnit_drop_other p (tr (-t) e) f h]

theorem p3dq_transport_side_fixed_read_zero (t : TreeZ) (r : OmegaHaarAnchorIndex) (X : H)
    (hr : ∃ (z : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero) (w : Word TreeN),
      r.root = .side z c hc w)
    (ht : t ≠ TreeZ.zeroZ) (hx : P r X = X) : P r (T t p X) = Z := by
  have hn : -t ≠ TreeZ.zeroZ := by
    intro h
    apply ht
    have hh := congrArg (fun a : TreeZ => -a) h
    rw [neg_neg] at hh
    exact hh.trans neg_zero
  have hfix : P (r237TranslateAnchor (-t) r) (T t p X) = T t p X := by
    rw [← p3sel_transport_covariant,hx]
  calc
    _ = P r (P (r237TranslateAnchor (-t) r) (T t p X)) := congrArg (P r) hfix.symm
    _ = Z := omegaHaarCompletion_reminimize_disjoint_zero p r _ _ (p3sel_shift_side_disjoint (-t) r hr hn)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dq_edge_translate_inverse
#print axioms LocalStar.Rootless.p3dq_transport_coord
#print axioms LocalStar.Rootless.p3dq_transport_edge_unit
#print axioms LocalStar.Rootless.p3dq_transport_side_fixed_read_zero
