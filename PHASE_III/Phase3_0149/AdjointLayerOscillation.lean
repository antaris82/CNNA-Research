import Phase3_0149.AdjointComplementResponse

open CSR CRing TreeR
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "ad" => omegaHaarCompletion_add
local notation "ng" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => p3selTransport (-TreeZ.oneZ)
local notation "B" => p3selTransport TreeZ.oneZ
local notation "K" => p3arK
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "s" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "n" => (fun z : TreeZ => z+TreeZ.oneZ)

theorem p3ao_layer_idem (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    K p z b (K p z b x) = K p z b x :=
  p3gp_idem p (s z) b TreeN.zero (TreeN.zero_lt_succ _) x

theorem p3ao_layer_symm (p : N) (z : TreeZ) (b : TreeN) (x y : H p) :
    ip p (K p z b x) y = ip p x (K p z b y) :=
  p3gp_symmetric p (s z) b TreeN.zero x y

theorem p3ao_layer_transport (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    U p (K p z b x) = K p (n z) b (U p x) := by
  unfold p3arK
  rw [p3gp_edge_covariant,neg_neg]
  rfl

theorem p3ao_layers_disjoint (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    K p z b (K p (n z) b x) = Z p ∧ K p (n z) b (K p z b x) = Z p := by
  have ha := p3gp_anchor_le (s z) b TreeN.zero (TreeN.zero_lt_succ _)
  have hb := p3gp_anchor_le (s (n z)) b TreeN.zero (TreeN.zero_lt_succ _)
  exact ⟨p3net_nested_disjoint p _ _ _ ha hb x,p3net_nested_disjoint_reverse p _ _ _ ha hb x⟩

theorem p3ao_layer_back_transport (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    K p z b (B p x) = B p (K p (n z) b x) := by
  have he := congrArg (B p) (p3ao_layer_transport p z b (B p x))
  rw [p3ar_BU,p3ar_UB] at he
  exact he

def p3aoF (p : N) (z : TreeZ) (b : TreeN) (x : H p) : H p := U p (K p z b x)
def p3aoG (p : N) (z : TreeZ) (b : TreeN) (x : H p) : H p := K p z b (B p x)

theorem p3ao_layer_adj (p : N) (z : TreeZ) (b : TreeN) (x y : H p) :
    ip p (p3aoF p z b x) y = ip p x (p3aoG p z b y) := by
  unfold p3aoF p3aoG
  rw [p3ar_transport_adj,p3ao_layer_symm]

theorem p3ao_GF (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    p3aoG p z b (p3aoF p z b x) = K p z b x := by
  unfold p3aoG p3aoF
  rw [p3ar_BU,p3ao_layer_idem]

theorem p3ao_FG (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    p3aoF p z b (p3aoG p z b x) = K p (n z) b x := by
  unfold p3aoF p3aoG
  rw [p3ao_layer_idem,p3ao_layer_transport,p3ar_UB]

theorem p3ao_FF (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    p3aoF p z b (p3aoF p z b x) = Z p := by
  unfold p3aoF
  rw [p3ao_layer_transport p z b x,(p3ao_layers_disjoint p z b (U p x)).1,p3ar_transport_zero]

theorem p3ao_GG (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    p3aoG p z b (p3aoG p z b x) = Z p := by
  unfold p3aoG
  rw [p3ao_layer_back_transport p z b (K p z b (B p x)),
    (p3ao_layers_disjoint p z b (B p x)).2,p3ar_transport_zero]

def p3aoJ (p : N) (z : TreeZ) (b : TreeN) (x : H p) : H p :=
  D p (p3aoF p z b x) (p3aoG p z b x)

theorem p3ao_skew (p : N) (z : TreeZ) (b : TreeN) (x y : H p) :
    ip p (p3aoJ p z b x) y = -ip p x (p3aoJ p z b y) := by
  unfold p3aoJ
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    p3ao_layer_adj p z b x y,omegaHaarCompletion_pair_comm _ (p3aoG p z b x) y,
    ← p3ao_layer_adj p z b y x,omegaHaarCompletion_pair_comm _ (p3aoF p z b y) x,
    neg_add,neg_neg,add_comm]

theorem p3ao_F_diff (p : N) (z : TreeZ) (b : TreeN) (x y : H p) :
    p3aoF p z b (D p x y) = D p (p3aoF p z b x) (p3aoF p z b y) := by
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [omegaHaarCompletion_pair_comm _ w,
    p3ao_layer_adj,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_comm _ w (p3aoF p z b x),
    omegaHaarCompletion_pair_comm _ w (p3aoF p z b y),p3ao_layer_adj,p3ao_layer_adj]

theorem p3ao_G_diff (p : N) (z : TreeZ) (b : TreeN) (x y : H p) :
    p3aoG p z b (D p x y) = D p (p3aoG p z b x) (p3aoG p z b y) := by
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [← p3ao_layer_adj,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,p3ao_layer_adj,p3ao_layer_adj]

theorem p3ao_J_square (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    p3aoJ p z b (p3aoJ p z b x) = ng p (ad p (K p z b x) (K p (n z) b x)) := by
  unfold p3aoJ
  rw [p3ao_F_diff,p3ao_G_diff,p3ao_FF,p3ao_GG,p3ao_FG,p3ao_GF]
  apply omegaHaarCompletion_pair_ext p
  intro w
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
    omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_add_right,
    neg_zero,add_zero,zero_add,neg_add]
  rw [add_comm]

theorem p3ao_J_neg (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    p3aoJ p z b (ng p x) = ng p (p3aoJ p z b x) := by
  apply omegaHaarCompletion_pair_ext p
  intro w
  have he (v : H p) : ip p w (p3aoJ p z b v) = -ip p (p3aoJ p z b w) v := by
    rw [p3ao_skew,neg_neg]
  rw [he (ng p x),omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,he x]

theorem p3ao_first_quarter (p : N) (z : TreeZ) (b : TreeN) (x : H p) (hx : K p z b x = x) :
    p3aoJ p z b x = U p x := by
  have hz : K p (n z) b x = Z p := by
    have hh := (p3ao_layers_disjoint p z b x).2
    rw [hx] at hh
    exact hh
  unfold p3aoJ p3aoF p3aoG
  rw [hx,p3ao_layer_back_transport,hz,p3ar_transport_zero,p3gp_difference_zero_right]

theorem p3ao_second_quarter (p : N) (z : TreeZ) (b : TreeN) (x : H p) (hx : K p z b x = x) :
    p3aoJ p z b (U p x) = ng p x := by
  rw [← p3ao_first_quarter p z b x hx,p3ao_J_square,hx]
  have hh := (p3ao_layers_disjoint p z b x).2
  rw [hx] at hh
  rw [hh,omegaHaarCompletion_add_zero]

theorem p3ao_four_cycle (p : N) (z : TreeZ) (b : TreeN) (x : H p) (hx : K p z b x = x) :
    p3aoJ p z b x = U p x ∧
    p3aoJ p z b (U p x) = ng p x ∧
    p3aoJ p z b (ng p x) = ng p (U p x) ∧
    p3aoJ p z b (ng p (U p x)) = x := by
  refine ⟨p3ao_first_quarter p z b x hx,p3ao_second_quarter p z b x hx,?_,?_⟩
  · rw [p3ao_J_neg,p3ao_first_quarter p z b x hx]
  · rw [p3ao_J_neg,p3ao_second_quarter p z b x hx]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]

theorem p3ao_orthogonal_partner (p : N) (z : TreeZ) (b : TreeN) (x : H p) (hx : K p z b x = x) :
    ip p x (U p x) = 𝟘 ∧ ip p (U p x) (U p x) = ip p x x := by
  have he : K p (n z) b (U p x) = U p x := by rw [← p3ao_layer_transport,hx]
  refine ⟨?_,p3sel_transport_pair _ _ _ _⟩
  have hh := (p3ao_layers_disjoint p z b (U p x)).1
  rw [he] at hh
  calc
    _ = ip p (K p z b x) (U p x) := congrArg (fun q => ip p q (U p x)) hx.symm
    _ = _ := by rw [p3ao_layer_symm,hh,omegaHaarCompletion_pair_zero_right]

theorem p3ao_exists_unit_start (z : TreeZ) (b : TreeN) :
    ∃ x : H (s z), K (s z) z b x = x ∧ ip (s z) x x = 𝟙 := by
  obtain ⟨x,hx,hu⟩ := p3net_core_contains_unit (s z) b
  let c := r252CFirst b
  have he := (p3net_node_core_iff (s z) (s z) b x).mp hx
  exact ⟨x,(p3gp_fixed_iff (s z) (s z) b TreeN.zero c.lt x).mpr ⟨he.1,he.2 c⟩,hu⟩

theorem p3ao_isometry_on_two_layers (p : N) (z : TreeZ) (b : TreeN) (x y : H p)
    (hy : ad p (K p z b y) (K p (n z) b y) = y) :
    ip p (p3aoJ p z b x) (p3aoJ p z b y) = ip p x y := by
  rw [p3ao_skew,p3ao_J_square,hy,omegaHaarCompletion_pair_neg_right,neg_neg]

private theorem p3ao_layer_difference (p : N) (z : TreeZ) (b : TreeN) (x y : H p) :
    K p z b (D p x y) = D p (K p z b x) (K p z b y) := by
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [← p3ao_layer_symm,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,p3ao_layer_symm,p3ao_layer_symm]

theorem p3ao_image_in_two_layers (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    ad p (K p z b (p3aoJ p z b x)) (K p (n z) b (p3aoJ p z b x)) = p3aoJ p z b x := by
  have hf : K p (n z) b (p3aoF p z b x) = p3aoF p z b x := by
    unfold p3aoF
    rw [p3ao_layer_transport,p3ao_layer_idem]
  have hg : K p z b (p3aoG p z b x) = p3aoG p z b x := p3ao_layer_idem p z b (B p x)
  have hF0 := (p3ao_layers_disjoint p z b (p3aoF p z b x)).1
  have hG1 := (p3ao_layers_disjoint p z b (p3aoG p z b x)).2
  rw [hf] at hF0
  rw [hg] at hG1
  unfold p3aoJ
  rw [p3ao_layer_difference,p3ao_layer_difference,hF0,hG1,hf,hg,p3gp_difference_zero_right]
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_zero_right,zero_add,omegaHaarCompletion_pair_difference_right,add_comm]

def p3aoUnit (z : TreeZ) (b : TreeN) : H (s z) := r249Eval (s z) b [] (r252CFirst b)

theorem p3ao_explicit_unit_start (z : TreeZ) (b : TreeN) :
    K (s z) z b (p3aoUnit z b) = p3aoUnit z b ∧ ip (s z) (p3aoUnit z b) (p3aoUnit z b) = 𝟙 := by
  let c := r252CFirst b
  have he := p3net_root_detail_common (s z) b (r249Amplitude b c) (r249_amp_balanced b c)
  have hc : p3netNodeCore (s z) (s z) b (p3aoUnit z b) = p3aoUnit z b := he
  have hp := (p3net_node_core_iff (s z) (s z) b (p3aoUnit z b)).mp hc
  exact ⟨(p3gp_fixed_iff (s z) (s z) b TreeN.zero c.lt _).mpr ⟨hp.1,hp.2 c⟩,
    r249_eval_unit (s z) b [] c⟩

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3ao_layer_idem
#print axioms LocalStar.Rootless.p3ao_layer_symm
#print axioms LocalStar.Rootless.p3ao_layer_transport
#print axioms LocalStar.Rootless.p3ao_layers_disjoint
#print axioms LocalStar.Rootless.p3ao_layer_back_transport
#print axioms LocalStar.Rootless.p3ao_layer_adj
#print axioms LocalStar.Rootless.p3ao_GF
#print axioms LocalStar.Rootless.p3ao_FG
#print axioms LocalStar.Rootless.p3ao_FF
#print axioms LocalStar.Rootless.p3ao_GG
#print axioms LocalStar.Rootless.p3ao_skew
#print axioms LocalStar.Rootless.p3ao_F_diff
#print axioms LocalStar.Rootless.p3ao_G_diff
#print axioms LocalStar.Rootless.p3ao_J_square
#print axioms LocalStar.Rootless.p3ao_J_neg
#print axioms LocalStar.Rootless.p3ao_first_quarter
#print axioms LocalStar.Rootless.p3ao_second_quarter
#print axioms LocalStar.Rootless.p3ao_four_cycle
#print axioms LocalStar.Rootless.p3ao_orthogonal_partner
#print axioms LocalStar.Rootless.p3ao_exists_unit_start
#print axioms LocalStar.Rootless.p3ao_isometry_on_two_layers
#print axioms LocalStar.Rootless.p3ao_image_in_two_layers
#print axioms LocalStar.Rootless.p3ao_explicit_unit_start
