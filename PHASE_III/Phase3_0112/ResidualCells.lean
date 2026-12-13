import Phase3_0111.RankTransport
import Phase3_0111.AlignedResidual
import Rootless_Global.G730HaarWordRotationObstruction

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "S" => omegaHaarCompletion_scale g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "Z" => omegaHaarCompletion_zero g
local notation "D" => omegaHaarCompletion_difference g
local notation "ev" => r181ResponseEval g

theorem cnna111_local_residual_fixed (a q t : OmegaHaarAnchorIndex)
    (hat : OmegaHaarAnchorLE a t) (hqt : OmegaHaarAnchorLE q t)
    (x : H) (hx : P q x = x) : P t (D x (P a x)) = D x (P a x) := by
  have htx : P t x = x := by
    calc
      P t x = P t (P q x) := congrArg (P t) hx.symm
      _ = P q x := omegaHaarCompletion_reminimize_nested_up g q t hqt x
      _ = x := hx
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_nested_up g a t hat,htx]

theorem cnna111_disjoint_fixed_pair (a b : OmegaHaarAnchorIndex) (hab : r185AnchorDisjoint a b)
    (x y : H) (hx : P a x = x) (hy : P b y = y) : B x y = 𝟘 := by
  calc
    B x y = B (P a x) (P b y) := by rw [hx,hy]
    _ = B x (P a (P b y)) := omegaHaarCompletion_reminimize_selfAdjoint g a x (P b y)
    _ = 𝟘 := by rw [omegaHaarCompletion_reminimize_disjoint_zero g a b y hab,omegaHaarCompletion_pair_zero_right]

theorem cnna111_sibling_anchors_disjoint (o : OmegaNode TreeN.zero) (b c d : TreeN) (hne : c ≠ d) :
    r185AnchorDisjoint ⟨omegaStep TreeN.zero o c,b⟩ ⟨omegaStep TreeN.zero o d,b⟩ := by
  apply r188SeparatedCones_disjoint
  exact omega_distinct_child_cones TreeN.zero o c d hne

theorem cnna111_scale_rank (X : R181ResponseExpr) (x : H) (r k : TreeR QStar)
    (hx : ∀ y, ev X y = S (k * B x y) x) (hr : r * k = 𝟙) (y : H) :
    ev (.scale r X) y = S (B x y) x := by
  change S r (ev X y) = _
  rw [hx,omegaHaarCompletion_scale_mul,← mul_assoc,hr,one_mul]

theorem cnna111_unit_rank_normalization (X : R181ResponseExpr) (x : H) (q : QStar)
    (hq : q ≠ 𝟘) (hx : ∀ y, ev X y = S (B x y) x)
    (he : B x x = TreeR.ofQ q) :
    ev (.scale (TreeR.ofQ (inv q)) X) x = x := by
  change S (TreeR.ofQ (inv q)) (ev X x) = x
  rw [hx,omegaHaarCompletion_scale_mul,he,← TreeR.ofQ_mul,
    (inv_mul_cancel' hq : inv q * q = 𝟙),TreeR.ofQ_one,omegaHaarCompletion_scale_one]

theorem cnna111_unit_rank_eval (X : R181ResponseExpr) (x : H) (q : QStar)
    (hx : ∀ y, ev X y = S (B x y) x) (y : H) :
    ev (.scale (TreeR.ofQ (inv q)) X) y = S (TreeR.ofQ (inv q) * B x y) x := by
  change S (TreeR.ofQ (inv q)) (ev X y) = _
  rw [hx,omegaHaarCompletion_scale_mul]

theorem cnna111_cross_rank_actual (A B₀ M : R181ResponseExpr) (a b m : H) (k : TreeR QStar)
    (hA : ∀ y, ev A y = S (B a y) a) (hB : ∀ y, ev B₀ y = S (B b y) b)
    (hM : ∀ y, ev M y = S (B m y) m)
    (hk : k * (B b m * B m a) = 𝟙) (y : H) :
    ev (.scale k (.product B₀ (.product M A))) y = r184Outer g b a y := by
  change S k (ev B₀ (ev M (ev A y))) = S (B a y) b
  rw [hA,hM,hB,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_scale_mul]
  have hr : k * ((B a y * B m a) * B b m) = B a y := by
    rw [mul_right_comm (B a y) (B m a) (B b m),
      mul_assoc (B a y) (B b m) (B m a),
      mul_comm (B a y) (B b m * B m a), ← mul_assoc, hk, one_mul]
  rw [hr]

theorem cnna111_bridge_sandwich (A F : R181ResponseExpr) (a : H)
    (ha : ∀ y, ev A y = S (B a y) a) (y : H) :
    ev (.product F (.product A (r181ResponseStar F))) y = S (B (ev F a) y) (ev F a) := by
  have hh := p3di_response_rank_transport g F A a 𝟙
    (fun z => by rw [one_mul]; exact ha z) y
  rw [one_mul] at hh
  exact hh

def cnna111ResidualLineExpr (o : OmegaNode TreeN.zero) (b d : TreeN) (c : Child (r248Arity b)) :
    R181ResponseExpr :=
  let F : R181ResponseExpr := .sum .unit (.scale (-𝟙) (.sector (r249Base o b)))
  let Q : R181ResponseExpr := .sector (r249Deep o b d [c])
  let X : R181ResponseExpr := .product Q (.product (p3kAncestorRankExpr o b c []) Q)
  .product F (.product X (r181ResponseStar F))

def cnna111ResidualNormQ (b d : TreeN) : QStar :=
  r248CEnergy b d + -(r248CEnergy b d * (r248CEnergy b d * r249NormSq b TreeN.one))

def cnna111ResidualProjExpr (o : OmegaNode TreeN.zero) (b d : TreeN) (c : Child (r248Arity b)) :
    R181ResponseExpr :=
  .scale (TreeR.ofQ (inv (cnna111ResidualNormQ b d))) (cnna111ResidualLineExpr o b d c)

theorem cnna111_residual_line_actual (b d : TreeN) (h : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (y : H) :
    let x := D (r249Profile g b d h [c]) (P (r249Base g b) (r249Profile g b d h [c]))
    ev (cnna111ResidualLineExpr g b d c) y = S (B x y) x := by
  dsimp only
  have hk := p3cx_eta_at_rank_normalized g (r249Base g b) c []
  rw [p3cx_eta_at_root_unit,mul_one] at hk
  unfold cnna111ResidualLineExpr
  dsimp only
  have hh := p3di_profile_residual_rank_actual g b d h c [] (r249Base g b) y
  dsimp only at hh
  change r249CK b [c] = 𝟙 at hk
  rw [hk,one_mul] at hh
  exact hh

theorem cnna111_residual_norm_actual (b d : TreeN) (h : TreeN.PathLE b d) (c : Child (r248Arity b)) :
    let x := D (r249Profile g b d h [c]) (P (r249Base g b) (r249Profile g b d h [c]))
    B x x = TreeR.ofQ (cnna111ResidualNormQ b d) := by
  dsimp only
  rw [cnna108_residual_self g b d h [] c]
  unfold cnna111ResidualNormQ
  rw [TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_mul,TreeR.ofQ_mul]
  rfl

theorem cnna111_residual_norm_nonzero (b d : TreeN) (h : TreeN.PathLT b d) :
    cnna111ResidualNormQ b d ≠ 𝟘 := by
  intro hn
  have hp := cnna108_residual_scale_pos b d h TreeN.one
  have he : TreeR.ofQ (cnna111ResidualNormQ b d) = 𝟘 := by rw [hn, TreeR.ofQ_zero]
  unfold cnna111ResidualNormQ at he
  rw [TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_mul,TreeR.ofQ_mul] at he
  rw [he] at hp
  exact TreeR.lt_irrefl _ hp

theorem cnna111_residual_proj_actual (b d : TreeN) (h : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (y : H) :
    let x := D (r249Profile g b d h [c]) (P (r249Base g b) (r249Profile g b d h [c]))
    ev (cnna111ResidualProjExpr g b d c) y = S (TreeR.ofQ (inv (cnna111ResidualNormQ b d)) * B x y) x := by
  dsimp only
  exact cnna111_unit_rank_eval g _ _ _ (cnna111_residual_line_actual g b d h c) y

theorem cnna111_residual_proj_fixes (b d : TreeN) (h : TreeN.PathLT b d)
    (c : Child (r248Arity b)) :
    let q := r249Profile g b d (TreeN.le_of_lt h) [c]
    let x := D q (P (r249Base g b) q)
    ev (cnna111ResidualProjExpr g b d c) x = x := by
  dsimp only
  exact cnna111_unit_rank_normalization g _ _ _ (cnna111_residual_norm_nonzero b d h)
    (cnna111_residual_line_actual g b d (TreeN.le_of_lt h) c)
    (cnna111_residual_norm_actual g b d (TreeN.le_of_lt h) c)

theorem cnna111_residual_proj_region (b d : TreeN) (c : Child (r248Arity b))
    (t : OmegaHaarAnchorIndex) (hb : OmegaHaarAnchorLE (r249Base g b) t)
    (hc : OmegaHaarAnchorLE (r249Deep g b (TreeN.succ b) [c]) t)
    (hd : OmegaHaarAnchorLE (r249Deep g b d [c]) t) :
    r185RegionExpr (r185ConeRegion t) (cnna111ResidualProjExpr g b d c) := by
  have ha : r185RegionExpr (r185ConeRegion t) (p3kAngleExpr g b c []) := ⟨hb,hc,hb⟩
  have hr : r185RegionExpr (r185ConeRegion t) (p3kAncestorRankExpr g b c []) :=
    ⟨trivial,ha,ha,ha⟩
  let F : R181ResponseExpr := .sum .unit (.scale (-𝟙) (.sector (r249Base g b)))
  have hf : r185RegionExpr (r185ConeRegion t) F := ⟨trivial,hb⟩
  exact ⟨hf,⟨hd,hr,hd⟩,r185RegionExpr_star _ F hf⟩

theorem cnna111_aligned_child_path (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (c e : Child (r248Arity b)) (t : R248Word b) :
    let r := omegaSelectedWordNode TreeN.zero o (appL t [c])
    let X := r249Profile o b d h [c]
    let Y := r249Profile o b d h (appL (e :: t) [c])
    let x := omegaHaarCompletion_difference o X (omegaHaarCompletion_reminimize o (r249Base o b) X)
    let y := omegaHaarCompletion_difference o Y (omegaHaarCompletion_reminimize o (r249Base r b) Y)
    omegaHaarCompletion_pair o x y =
      TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth (e :: t))) *
        omegaHaarCompletion_pair o x x ∧
      omegaHaarCompletion_pair o y y = omegaHaarCompletion_pair o x x := by
  dsimp only
  let r := omegaSelectedWordNode TreeN.zero o (appL t [c])
  have ha : OmegaHaarAnchorLE (r249Base r b) (r249Base o b) :=
    ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image TreeN.zero o _ r).mpr ⟨appL t [c],rfl⟩⟩
  exact cnna108_aligned_residual_gram o b d h [] (e :: t) [] c e r ha rfl rfl

theorem cnna111_aligned_sibling_disjoint (o : OmegaNode TreeN.zero) (b d : TreeN)
    (c i j : Child (r248Arity b)) (t : R248Word b) (hne : i.idx ≠ j.idx) :
    r185AnchorDisjoint ⟨omegaSelectedWordNode TreeN.zero o (i :: appL t [c]),d⟩
      ⟨omegaSelectedWordNode TreeN.zero o (j :: appL t [c]),d⟩ :=
  cnna111_sibling_anchors_disjoint (omegaSelectedWordNode TreeN.zero o (appL t [c])) d i.idx j.idx hne

theorem cnna111_disjoint_descendant_anchors (a b : OmegaHaarAnchorIndex)
    (z : OmegaNode TreeN.zero) (i j : TreeN) (hne : i ≠ j)
    (ha : OmegaInCone TreeN.zero (omegaStep TreeN.zero z i) a.root)
    (hb : OmegaInCone TreeN.zero (omegaStep TreeN.zero z j) b.root) :
    r185AnchorDisjoint a b := by
  apply r188SeparatedCones_disjoint
  intro x hx
  obtain ⟨ta,hta⟩ := ha
  obtain ⟨tb,htb⟩ := hb
  obtain ⟨sa,hsa⟩ := hx.1
  obtain ⟨sb,hsb⟩ := hx.2
  exact omega_distinct_child_cones TreeN.zero z i j hne x
    ⟨⟨sa ++ ta,by rw [← omega_descend_comp,hta,hsa]⟩,
      ⟨sb ++ tb,by rw [← omega_descend_comp,htb,hsb]⟩⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnna111_local_residual_fixed
#print axioms LocalStar.Rootless.cnna111_disjoint_fixed_pair
#print axioms LocalStar.Rootless.cnna111_sibling_anchors_disjoint
#print axioms LocalStar.Rootless.cnna111_scale_rank
#print axioms LocalStar.Rootless.cnna111_unit_rank_normalization
#print axioms LocalStar.Rootless.cnna111_unit_rank_eval
#print axioms LocalStar.Rootless.cnna111_cross_rank_actual
#print axioms LocalStar.Rootless.cnna111_bridge_sandwich

#print axioms LocalStar.Rootless.cnna111ResidualLineExpr
#print axioms LocalStar.Rootless.cnna111ResidualNormQ
#print axioms LocalStar.Rootless.cnna111ResidualProjExpr
#print axioms LocalStar.Rootless.cnna111_residual_line_actual
#print axioms LocalStar.Rootless.cnna111_residual_norm_actual
#print axioms LocalStar.Rootless.cnna111_residual_norm_nonzero
#print axioms LocalStar.Rootless.cnna111_residual_proj_actual
#print axioms LocalStar.Rootless.cnna111_residual_proj_fixes
#print axioms LocalStar.Rootless.cnna111_residual_proj_region

#print axioms LocalStar.Rootless.cnna111_aligned_child_path
#print axioms LocalStar.Rootless.cnna111_aligned_sibling_disjoint

#print axioms LocalStar.Rootless.cnna111_disjoint_descendant_anchors
