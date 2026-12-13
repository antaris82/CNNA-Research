import Phase3_0006.ChainHilbert
import Rootless_Global.G663HaarSignedFrameReflection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "E" => omegaHaarCompletion_pair o
local notation "N" => omegaHaarCompletion_neg o
local notation "u" => p3fUnitIncrement o b π
local notation "a" => fun j => r249Deep o b (b+j) π
local notation "R" => fun j => omegaHaarCompletion_reflection o (r249Deep o b (b+j) π)

theorem p3spin_increment_fixed (j m : TreeN) (h : TreeN.PathLT m j) : R j (u m) = u m :=
  r177Reflection_image o (p3dProjector o b π j) (u m) (p3f_unit_projector_fixed o b π j m h)

theorem p3spin_increment_flipped (j m : TreeN) (h : TreeN.PathLE j m) : R j (u m) = N (u m) :=
  r177Reflection_kernel o (p3dProjector o b π j) (u m) (p3f_unit_projector_killed o b π j m h)

theorem p3spin_reflect_neg (j : TreeN) (v : H) : R j (N v) = N (R j v) :=
  r165SelfAdjoint_neg o _ (omegaHaarCompletion_reflection_selfAdjoint o (a j)) v

theorem p3spin_reflect_commute (i j : TreeN) (h : TreeN.PathLE i j) (v : H) :
    R i (R j v) = R j (R i v) := by
  let c := a i
  let d := a j
  have hn : OmegaHaarAnchorLE c d :=
    p3_same_path_anchor_nested o b (b+i) (b+j) π (TreeN.add_le_add_left b h)
  let P := omegaHaarCompletion_reminimize o c
  let Q := omegaHaarCompletion_reminimize o d
  have hp : R165SelfAdjoint o P := omegaHaarCompletion_reminimize_selfAdjoint o c
  have hR : P (R j v) = R j (P v) := by
    change P (omegaHaarCompletion_difference o (omegaHaarCompletion_scale o omegaRealTwo (Q v)) v) =
      omegaHaarCompletion_difference o (omegaHaarCompletion_scale o omegaRealTwo (Q (P v))) (P v)
    rw [r165SelfAdjoint_difference o P hp,r165SelfAdjoint_scale o P hp]
    unfold P Q
    rw [omegaHaarCompletion_reminimize_nested_down o c d hn,
      omegaHaarCompletion_reminimize_nested_up o c d hn]
  change omegaHaarCompletion_difference o (omegaHaarCompletion_scale o omegaRealTwo (P (R j v))) (R j v) =
    R j (omegaHaarCompletion_difference o (omegaHaarCompletion_scale o omegaRealTwo (P v)) v)
  have hj := omegaHaarCompletion_reflection_selfAdjoint o d
  rw [r165SelfAdjoint_difference o (R j) hj,r165SelfAdjoint_scale o (R j) hj,hR]

theorem p3spin_six_letters (i j k : TreeN) (hij : TreeN.PathLE i j) (hjk : TreeN.PathLE j k) (v : H) :
    R j (R i (R k (R j (R k (R i v))))) = v := by
  have hs (l : TreeN) (x : H) : R l (R l x) = x := omegaHaarCompletion_reflection_involution o (a l) x
  rw [← p3spin_reflect_commute o b π j k hjk (R k (R i v)), hs k (R i v),
    p3spin_reflect_commute o b π i j hij (R i v), hs i v, hs j v]

local notation "n0" => TreeN.zero
local notation "n1" => TreeN.succ TreeN.zero
local notation "n2" => TreeN.succ (TreeN.succ TreeN.zero)
local notation "n3" => TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))

theorem p3spin_marked_signs :
    R n1 (u n0)=u n0 ∧ R n1 (u n1)=N (u n1) ∧ R n1 (u n2)=N (u n2) ∧ R n1 (u n3)=N (u n3) :=
  ⟨p3spin_increment_fixed o b π n1 n0 (by decide), p3spin_increment_flipped o b π n1 n1 (by decide),
   p3spin_increment_flipped o b π n1 n2 (by decide), p3spin_increment_flipped o b π n1 n3 (by decide)⟩

theorem p3spin_A_signs :
    R n2 (u n0)=u n0 ∧ R n2 (u n1)=u n1 ∧ R n2 (u n2)=N (u n2) ∧ R n2 (u n3)=N (u n3) :=
  ⟨p3spin_increment_fixed o b π n2 n0 (by decide), p3spin_increment_fixed o b π n2 n1 (by decide),
   p3spin_increment_flipped o b π n2 n2 (by decide), p3spin_increment_flipped o b π n2 n3 (by decide)⟩

theorem p3spin_R3_signs :
    R n3 (u n0)=u n0 ∧ R n3 (u n1)=u n1 ∧ R n3 (u n2)=u n2 ∧ R n3 (u n3)=N (u n3) :=
  ⟨p3spin_increment_fixed o b π n3 n0 (by decide), p3spin_increment_fixed o b π n3 n1 (by decide),
   p3spin_increment_fixed o b π n3 n2 (by decide), p3spin_increment_flipped o b π n3 n3 (by decide)⟩

theorem p3spin_B_signs :
    R n1 (R n3 (u n0))=u n0 ∧ R n1 (R n3 (u n1))=N (u n1) ∧
    R n1 (R n3 (u n2))=N (u n2) ∧ R n1 (R n3 (u n3))=u n3 := by
  obtain ⟨h0,h1,h2,h3⟩ := p3spin_marked_signs o b π
  obtain ⟨k0,k1,k2,k3⟩ := p3spin_R3_signs o b π
  refine ⟨?_,?_,?_,?_⟩
  · rw [k0,h0]
  · rw [k1,h1]
  · rw [k2,h2]
  · rw [k3,p3spin_reflect_neg o b π,h3]
    apply omegaHaarCompletion_pair_ext o
    intro v
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]


theorem p3spin_chart_self (x : Child (r248Arity b)) (ρ : R248Word b) (m : TreeN) :
    E (p3fUnitIncrement o b (x::ρ) m) (p3fUnitIncrement o b (x::ρ) m) = 𝟙 :=
  p3f_unit_increment_self o b x ρ m

theorem p3spin_chart_cross (m n : TreeN) (h : m ≠ n) : E (u m) (u n) = 𝟘 :=
  p3f_unit_increment_pair_distinct o b π m n h

theorem p3spin_chart_commutator (v : H) :
    R n2 (R n1 (R n3 (R n2 (R n3 (R n1 v))))) = v :=
  p3spin_six_letters o b π n1 n2 n3 (by decide) (by decide) v


end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3spin_increment_fixed
#print axioms LocalStar.Rootless.p3spin_increment_flipped
#print axioms LocalStar.Rootless.p3spin_reflect_neg
#print axioms LocalStar.Rootless.p3spin_reflect_commute
#print axioms LocalStar.Rootless.p3spin_six_letters
#print axioms LocalStar.Rootless.p3spin_marked_signs
#print axioms LocalStar.Rootless.p3spin_A_signs
#print axioms LocalStar.Rootless.p3spin_R3_signs
#print axioms LocalStar.Rootless.p3spin_B_signs
#print axioms LocalStar.Rootless.p3spin_chart_self
#print axioms LocalStar.Rootless.p3spin_chart_cross
#print axioms LocalStar.Rootless.p3spin_chart_commutator
