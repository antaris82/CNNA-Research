import Phase3_0149.AdjointWordPair
import Phase3_0148.ResponseCoreResolution

open CSR CRing TreeR
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "ip" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => p3selTransport (-TreeZ.oneZ)
local notation "B" => p3selTransport TreeZ.oneZ
local notation "s" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))

def p3arC (p : N) (z : TreeZ) (b : TreeN) (x : H p) : H p :=
  U p (P p (A (s z) b) x)

def p3arA (p : N) (z : TreeZ) (b : TreeN) (x : H p) : H p :=
  P p (A (s z) b) (B p x)

theorem p3ar_UB (p : N) (x : H p) : U p (B p x) = x := by
  have he := p3sel_transport_right_inverse (-TreeZ.oneZ) p x
  rw [neg_neg] at he
  exact he

theorem p3ar_BU (p : N) (x : H p) : B p (U p x) = x :=
  p3sel_transport_right_inverse TreeZ.oneZ p x

theorem p3ar_transport_adj (p : N) (x y : H p) : ip p (U p x) y = ip p x (B p y) :=
  calc
    _ = ip p (U p x) (U p (B p y)) := congrArg (ip p (U p x)) (p3ar_UB p y).symm
    _ = _ := p3sel_transport_pair _ _ _ _

theorem p3ar_transport_zero (t : TreeZ) (p : N) : p3selTransport t p (Z p) = Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro w
  have he := p3sel_transport_pair t p (p3selTransport (-t) p w) (Z p)
  rw [p3sel_transport_right_inverse,omegaHaarCompletion_pair_zero_right] at he
  rw [he,omegaHaarCompletion_pair_zero_right]

theorem p3ar_anchor_shift (z : TreeZ) (b : TreeN) :
    r237TranslateAnchor (-(-TreeZ.oneZ)) (A (s z) b) = A (s (z+TreeZ.oneZ)) b := by
  rw [neg_neg]
  rfl

theorem p3ar_projection_shift (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    U p (P p (A (s z) b) x) = P p (A (s (z+TreeZ.oneZ)) b) (U p x) := by
  rw [p3sel_transport_covariant,p3ar_anchor_shift]

theorem p3ar_adjoint (p : N) (z : TreeZ) (b : TreeN) (x y : H p) :
    ip p (p3arC p z b x) y = ip p x (p3arA p z b y) := by
  unfold p3arC p3arA
  rw [p3ar_transport_adj,omegaHaarCompletion_reminimize_selfAdjoint]

theorem p3ar_AC_parent (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    p3arA p z b (p3arC p z b x) = P p (A (s z) b) x := by
  unfold p3arA p3arC
  rw [p3ar_BU,omegaHaarCompletion_reminimize_idem]

theorem p3ar_CA_child (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    p3arC p z b (p3arA p z b x) = P p (A (s (z+TreeZ.oneZ)) b) x := by
  unfold p3arA p3arC
  rw [omegaHaarCompletion_reminimize_idem,p3ar_projection_shift,p3ar_UB]

theorem p3ar_image_child (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    P p (A (s (z+TreeZ.oneZ)) b) (p3arC p z b x) = p3arC p z b x := by
  unfold p3arC
  rw [p3ar_projection_shift,omegaHaarCompletion_reminimize_idem]

theorem p3ar_image_parent (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    P p (A (s z) b) (p3arA p z b x) = p3arA p z b x :=
  omegaHaarCompletion_reminimize_idem _ _ _

theorem p3ar_energy_embedding (p : N) (z : TreeZ) (b : TreeN) (x y : H p)
    (hx : P p (A (s z) b) x = x) (hy : P p (A (s z) b) y = y) :
    ip p (p3arC p z b x) (p3arC p z b y) = ip p x y := by
  unfold p3arC
  rw [hx,hy,p3sel_transport_pair]

theorem p3ar_A_kernel (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    p3arA p z b x = Z p ↔ P p (A (s (z+TreeZ.oneZ)) b) x = Z p := by
  have hc : p3arC p z b (Z p) = Z p := by
    unfold p3arC
    rw [omegaHaarCompletion_reminimize_zero,p3ar_transport_zero]
  have ha : p3arA p z b (Z p) = Z p := by
    unfold p3arA
    rw [p3ar_transport_zero,omegaHaarCompletion_reminimize_zero]
  constructor
  · intro hx
    rw [← p3ar_CA_child,hx,hc]
  · intro hx
    have hh := congrArg (p3arA p z b) hx
    rw [← p3ar_CA_child,p3ar_AC_parent,p3ar_image_parent,ha] at hh
    exact hh

def p3arK (p : N) (z : TreeZ) (b : TreeN) (x : H p) : H p :=
  p3gpEdge p (s z) b TreeN.zero x

theorem p3ar_relative_kernel (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    p3arK p z b x = x ↔ P p (A (s z) b) x = x ∧ p3arA p z b x = Z p := by
  unfold p3arK
  rw [p3gp_fixed_iff p (s z) b TreeN.zero (TreeN.zero_lt_succ _),p3ar_A_kernel]
  rfl

theorem p3ar_transport_word_sector (p : N) (z : TreeZ) (b : TreeN) (w : R248Word b) (x : H p) :
    let c := r252CFirst b
    U p (P p (A (p3wlEndpoint (s z) w) b) x) =
      P p (A (p3wlEndpoint (s z) (p3awPut c w)) b) (U p x) := by
  dsimp only
  rw [p3sel_transport_covariant,neg_neg,p3aw_word_child_cone]
  unfold r237TranslateAnchor p3wlEndpoint
  rw [r237_translate_selected]
  rfl

theorem p3ar_commutator_is_complement (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    omegaHaarCompletion_difference p (p3arA p z b (p3arC p z b x))
      (p3arC p z b (p3arA p z b x)) = p3arK p z b x := by
  rw [p3ar_AC_parent,p3ar_CA_child]
  rfl

theorem p3ar_core_annihilated (p : N) (z : TreeZ) (b : TreeN) (x : H p)
    (hx : p3netNodeCore p (s z) b x = x) : p3arA p z b x = Z p := by
  apply (p3ar_A_kernel p z b x).mpr
  exact ((p3net_node_core_iff p (s z) b x).mp hx).2 (r252CFirst b)

theorem p3ar_kernel_contains_sibling (p : N) (z : TreeZ) (b : TreeN) :
    ∃ x : H p, x ≠ Z p ∧ p3arK p z b x = x ∧ p3arA p z b x = Z p ∧
      p3netNodeCore p (s z) b x ≠ x := by
  let d := r252COther TreeN.zero
  have hd := r252C_other b TreeN.zero
  let a := A (omegaStep TreeN.zero (s z) d) b
  obtain ⟨x,hx,hn⟩ := r252C_image_vector p a
  have hk : p3arK p z b x = x := by
    change p3gpEdge p (s z) b TreeN.zero x = x
    rw [← hx]
    exact p3net_sibling_visible_in_complement p (s z) b TreeN.zero d (TreeN.zero_lt_succ _) hd.2 (fun h => hd.1 h.symm) x
  refine ⟨x,hn,hk,((p3ar_relative_kernel p z b x).mp hk).2,?_⟩
  intro hc
  have hzero := ((p3net_node_core_iff p (s z) b x).mp hc).2 ⟨d,hd.2⟩
  exact hn (hx.symm.trans hzero)

theorem p3ar_pull_word_sector (p : N) (z : TreeZ) (b : TreeN) (w : R248Word b) (x : H p) :
    let c := r252CFirst b
    B p (P p (A (p3wlEndpoint (s z) (p3awPut c w)) b) x) =
      P p (A (p3wlEndpoint (s z) w) b) (B p x) := by
  have he := congrArg (B p) (p3ar_transport_word_sector p z b w (B p x))
  rw [p3ar_BU,p3ar_UB] at he
  exact he.symm

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3ar_UB
#print axioms LocalStar.Rootless.p3ar_BU
#print axioms LocalStar.Rootless.p3ar_transport_adj
#print axioms LocalStar.Rootless.p3ar_transport_zero
#print axioms LocalStar.Rootless.p3ar_anchor_shift
#print axioms LocalStar.Rootless.p3ar_projection_shift
#print axioms LocalStar.Rootless.p3ar_adjoint
#print axioms LocalStar.Rootless.p3ar_AC_parent
#print axioms LocalStar.Rootless.p3ar_CA_child
#print axioms LocalStar.Rootless.p3ar_image_child
#print axioms LocalStar.Rootless.p3ar_image_parent
#print axioms LocalStar.Rootless.p3ar_energy_embedding
#print axioms LocalStar.Rootless.p3ar_A_kernel
#print axioms LocalStar.Rootless.p3ar_relative_kernel
#print axioms LocalStar.Rootless.p3ar_transport_word_sector
#print axioms LocalStar.Rootless.p3ar_commutator_is_complement
#print axioms LocalStar.Rootless.p3ar_core_annihilated
#print axioms LocalStar.Rootless.p3ar_kernel_contains_sibling
#print axioms LocalStar.Rootless.p3ar_pull_word_sector
