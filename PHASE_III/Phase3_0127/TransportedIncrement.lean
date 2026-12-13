import Phase3_0126.WanderingWindowBound

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "W" => p3ebIncrement o

theorem p3ee_increment_range_transport (t : TreeZ) (a d : OmegaHaarAnchorIndex) (y : H) :
    (∃ x : H, p3selTransport t o (W a d x) = y) ↔
    (∃ x : H, W (r237TranslateAnchor (-t) a) (r237TranslateAnchor (-t) d) x = y) := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h
    exact ⟨p3selTransport t o x, (p3eb_increment_transport o t a d x).symm.trans hx⟩
  · intro h
    obtain ⟨x,hx⟩ := h
    refine ⟨p3selTransport (-t) o x,?_⟩
    rw [p3eb_increment_transport,p3sel_transport_right_inverse]
    exact hx

def p3eeSpineCell (z : TreeZ) (b : TreeN) (x : H) : H :=
  W ⟨.spine (z + TreeZ.oneZ),b⟩ ⟨.spine z,b⟩ x

theorem p3ee_spine_cell_transport (z : TreeZ) (b : TreeN) (x : H) :
    p3selTransport (-TreeZ.oneZ) o (p3eeSpineCell o z b x) =
      p3eeSpineCell o (z + TreeZ.oneZ) b (p3selTransport (-TreeZ.oneZ) o x) := by
  unfold p3eeSpineCell
  rw [p3eb_increment_transport,neg_neg]; rfl

theorem p3ee_spine_cell_onto (z : TreeZ) (b : TreeN) (y : H) :
    (∃ x : H, p3selTransport (-TreeZ.oneZ) o (p3eeSpineCell o z b x) = y) ↔
    (∃ x : H, p3eeSpineCell o (z + TreeZ.oneZ) b x = y) := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h
    exact ⟨p3selTransport (-TreeZ.oneZ) o x, (p3ee_spine_cell_transport o z b x).symm.trans hx⟩
  · intro h
    obtain ⟨x,hx⟩ := h
    refine ⟨p3selTransport (-(-TreeZ.oneZ)) o x,?_⟩
    rw [p3ee_spine_cell_transport,p3sel_transport_right_inverse]
    exact hx

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ee_increment_range_transport
#print axioms LocalStar.Rootless.p3eeSpineCell
#print axioms LocalStar.Rootless.p3ee_spine_cell_transport
#print axioms LocalStar.Rootless.p3ee_spine_cell_onto
