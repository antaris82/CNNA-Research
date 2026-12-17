import Phase3_0126.SpinChartTransport
-- CL-41 (claim 658321d3daf34df58ad934b994226c83): accepted candidate file candidates/CL-41/658321d3daf34df58ad934b994226c83/CL41Native.lean, body verbatim; integrated as native module Phase3_0212.CL41Native.

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless Energy

namespace CL41

abbrev N := OmegaNode TreeN.zero
abbrev H := OmegaHaarNamedEnergyCompletion

def move (o : N) (s t : TreeZ) (x : H o) : H o :=
  p3selTransport t o (p3selTransport (-s) o x)

def frame (o : N) (b : TreeN) (c : Child (r248Arity b)) (r : R248Word b)
    (t : TreeZ) : R175Frame o :=
  p3edTransportFrame o t (p3fFrame4 o b c r)

theorem move_self (o : N) (s : TreeZ) (x : H o) : move o s s x = x :=
  p3sel_transport_right_inverse s o x

theorem move_comp (o : N) (s t u : TreeZ) (x : H o) :
    move o t u (move o s t x) = move o s u x := by
  unfold move
  rw [p3sel_transport_inverse]

theorem move_pair (o : N) (s t : TreeZ) (x y : H o) :
    omegaHaarCompletion_pair o (move o s t x) (move o s t y) =
      omegaHaarCompletion_pair o x y := by
  unfold move
  rw [p3sel_transport_pair,p3sel_transport_pair]

theorem move_native_chart (o : N) (b : TreeN) (c : Child (r248Arity b)) (r : R248Word b)
    (s t : TreeZ) (x : R175Coordinates) :
    move o s t (r175Embed o (frame o b c r s) x) = r175Embed o (frame o b c r t) x := by
  unfold move frame
  rw [← p3ed_transport_embed,p3sel_transport_inverse]
  exact p3ed_transport_embed o t _ x

theorem chart_readback (o : N) (b : TreeN) (c : Child (r248Arity b)) (r : R248Word b)
    (s t : TreeZ) (x : R175Coordinates) :
    r175Coords o (frame o b c r t) (move o s t (r175Embed o (frame o b c r s) x)) = x := by
  rw [move_native_chart,r175Coords_embed]

theorem chart_hamilton_readback (o : N) (b : TreeN) (c : Child (r248Arity b))
    (r : R248Word b) (s t : TreeZ) (x : Quat.H4 R175Scalar) :
    p3ea_readH o (frame o b c r t) (move o s t (p3ea_writeH o (frame o b c r s) x)) = x := by
  unfold p3ea_readH p3ea_writeH
  rw [chart_readback,r175ToHamilton_from]

end CL41
