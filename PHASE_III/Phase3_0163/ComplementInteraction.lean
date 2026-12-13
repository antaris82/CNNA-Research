import Phase3_0148.ResponseComplementNet
import Phase3_0100.GlobalCommutant
import LocalStar.PolyIdentity
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_pair
local notation "E" => p3netDelta

def p3ogComm (p : N) (a b c d : OmegaHaarAnchorIndex) (x : H p) : H p :=
  D p (E p a b (E p c d x)) (E p c d (E p a b x))

theorem p3og_forward (p : N) (a b c d : OmegaHaarAnchorIndex)
    (hac : OmegaHaarAnchorLE a c) (hbc : OmegaHaarAnchorLE b c)
    (hbd : OmegaHaarAnchorLE b d) (x : H p) :
    E p a b (E p c d x) = D p (P p a x) (P p a (P p d x)) := by
  unfold p3netDelta
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_nested_down _ _ _ hac,
    omegaHaarCompletion_reminimize_nested_down _ _ _ hbc,
    omegaHaarCompletion_reminimize_nested_down _ _ _ hbd]
  rw [show D p (P p b x) (P p b x) = Z p from
    (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl,p3gp_difference_zero_right]

theorem p3og_reverse (p : N) (a b c d : OmegaHaarAnchorIndex)
    (hac : OmegaHaarAnchorLE a c) (hbc : OmegaHaarAnchorLE b c)
    (hbd : OmegaHaarAnchorLE b d) (x : H p) :
    E p c d (E p a b x) = D p (P p a x) (P p d (P p a x)) := by
  unfold p3netDelta
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_nested_up _ _ _ hac,
    omegaHaarCompletion_reminimize_nested_up _ _ _ hbc,
    omegaHaarCompletion_reminimize_nested_up _ _ _ hbd]
  apply omegaHaarCompletion_pair_ext p
  intro y
  simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
  rw [add_add_add_comm,neg_add_cancel,add_zero]

theorem p3og_cross_reduction (p : N) (a b c d : OmegaHaarAnchorIndex)
    (hac : OmegaHaarAnchorLE a c) (hbc : OmegaHaarAnchorLE b c)
    (hbd : OmegaHaarAnchorLE b d) (x : H p) :
    p3ogComm p c d a b x = omegaHaarCompletion_commutator p a d x := by
  unfold p3ogComm omegaHaarCompletion_commutator
  rw [p3og_reverse _ _ _ _ _ hac hbc hbd,p3og_forward _ _ _ _ _ hac hbc hbd]
  apply omegaHaarCompletion_pair_ext p
  intro y
  simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
  rw [add_add_add_comm,add_neg_cancel,zero_add,add_comm]

theorem p3og_cross_image (p : N) (a b c d : OmegaHaarAnchorIndex)
    (hac : OmegaHaarAnchorLE a c) (hbc : OmegaHaarAnchorLE b c)
    (hbd : OmegaHaarAnchorLE b d) (hcross : R251Cross a d) :
    ∃ R : R252RankData p a d, ∀ y : H p,
      (∃ x : H p, p3ogComm p c d a b x = y) ↔
        ∃ s t : TreeR QStar, y = r252Plane R s t := by
  obtain ⟨R⟩ := r252_cross_rank_at p a d hcross
  refine ⟨R,fun y => ?_⟩
  simp only [p3og_cross_reduction p a b c d hac hbc hbd]
  exact r252_C_image R y

theorem p3og_same_path (p u v : N) (b f : TreeN)
    (hbf : TreeN.PathLE b f)
    (hv : OmegaSelectedWordReach TreeN.zero u (r248Arity b) v) (x : H p) :
    p3ogComm p ⟨u,f⟩ ⟨v,f⟩ ⟨u,b⟩ ⟨v,b⟩ x =
      omegaHaarCompletion_commutator p ⟨u,b⟩ ⟨v,f⟩ x := by
  have hac : OmegaHaarAnchorLE ⟨u,b⟩ ⟨u,f⟩ := ⟨hbf,.origin⟩
  have hab : OmegaHaarAnchorLE ⟨v,b⟩ ⟨u,b⟩ := ⟨TreeN.le_refl b,hv⟩
  have hbc : OmegaHaarAnchorLE ⟨v,b⟩ ⟨u,f⟩ := omegaHaarAnchorLE_trans _ _ _ hab hac
  have hbd : OmegaHaarAnchorLE ⟨v,b⟩ ⟨v,f⟩ := ⟨hbf,.origin⟩
  exact p3og_cross_reduction p _ _ _ _ hac hbc hbd x

private def p3ogV0 : PE := PE.var TreeN.zero
private def p3ogV1 : PE := PE.var (TreeN.succ TreeN.zero)
private def p3ogV2 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
private def p3ogV3 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
private def p3ogV4 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
private def p3ogV5 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))
private def p3ogV6 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))
private def p3ogV7 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))

private theorem p3ogFourCert : polyCheck
    (((p3ogV0 + -p3ogV1) + -(p3ogV2 + -p3ogV3)) +
      -((p3ogV4 + -p3ogV5) + -(p3ogV6 + -p3ogV7)))
    (((p3ogV0 + -p3ogV4) + -(p3ogV1 + -p3ogV6)) +
      -((p3ogV2 + -p3ogV5) + -(p3ogV3 + -p3ogV7))) = true := by
  decide +kernel

theorem p3og_four_term (p : N) (a b c d : OmegaHaarAnchorIndex) (x : H p) :
    p3ogComm p a b c d x =
      D p (D p (omegaHaarCompletion_commutator p a c x)
        (omegaHaarCompletion_commutator p a d x))
        (D p (omegaHaarCompletion_commutator p b c x)
          (omegaHaarCompletion_commutator p b d x)) := by
  unfold p3ogComm p3netDelta omegaHaarCompletion_commutator
  apply omegaHaarCompletion_pair_ext p
  intro y
  simp only [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_pair_difference_right]
  exact polyCheck_sound (ρ := lookup
    [B p y (P p a (P p c x)),B p y (P p a (P p d x)),
     B p y (P p b (P p c x)),B p y (P p b (P p d x)),
     B p y (P p c (P p a x)),B p y (P p c (P p b x)),
     B p y (P p d (P p a x)),B p y (P p d (P p b x))]) p3ogFourCert

theorem p3og_rank_formula (p : N) (a d : OmegaHaarAnchorIndex)
    (R : R252RankData p a d) (x : H p) :
    omegaHaarCompletion_commutator p a d x =
      omegaHaarCompletion_scale p (R.r*((𝟙 + -R.l)*R.l))
        (r252Plane R (-r252CoeffV R x) (r252CoeffU R x)) := by
  rw [r252_C_from_J,r252_J_formula]

local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Q" => p3gpEdge

def p3ogJoin (p u : N) (b c d : TreeN) (x : H p) : H p :=
  D p (A p (Q p u b c x) (Q p u b d x)) (Q p u b c (Q p u b d x))

private theorem p3ogJoinCert : polyCheck
    (((p3ogV0 + -p3ogV1)+(p3ogV0 + -p3ogV2)) + -(p3ogV0 + -(p3ogV1+p3ogV2)))
    p3ogV0 = true := by
  decide +kernel

theorem p3og_parent_from_siblings (p u : N) (b c d : TreeN)
    (hc : TreeN.PathLT c (r248Arity b)) (hd : TreeN.PathLT d (r248Arity b))
    (hne : c ≠ d) (x : H p) : p3ogJoin p u b c d x = P p ⟨u,b⟩ x := by
  unfold p3ogJoin
  rw [p3net_sibling_product p u b c d hc hd hne]
  unfold p3gpEdge
  apply omegaHaarCompletion_pair_ext p
  intro y
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
  exact polyCheck_sound (ρ := lookup [B p y (P p ⟨u,b⟩ x),
    B p y (P p ⟨omegaStep TreeN.zero u c,b⟩ x),
    B p y (P p ⟨omegaStep TreeN.zero u d,b⟩ x)]) p3ogJoinCert

private theorem p3og_neg_scale (p : N) (x : H p) :
    omegaHaarCompletion_neg p x = S p (-𝟙) x := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

private theorem p3og_linear_difference (p : N) (T : R165Endo p)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ r x, T (S p r x) = S p r (T x)) (x y : H p) :
    T (D p x y) = D p (T x) (T y) := by
  unfold omegaHaarCompletion_difference
  rw [ha,p3og_neg_scale,hs,← p3og_neg_scale]

theorem p3og_edge_commutant_sector (p : N) (T : R165Endo p)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ r x, T (S p r x) = S p r (T x))
    (hE : ∀ (u : N) (b c : TreeN), TreeN.PathLT c (r248Arity b) →
      ∀ x, T (Q p u b c x) = Q p u b c (T x)) : R181SectorCommutant p T := by
  intro a x
  cases a with
  | mk u b =>
    have h0 : TreeN.PathLT TreeN.zero (r248Arity b) := TreeN.zero_lt_succ _
    have h1 : TreeN.PathLT TreeN.one (r248Arity b) :=
      TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)
    have h01 : TreeN.zero ≠ TreeN.one := by intro h; cases h
    rw [← p3og_parent_from_siblings p u b TreeN.zero TreeN.one h0 h1 h01 x,
      ← p3og_parent_from_siblings p u b TreeN.zero TreeN.one h0 h1 h01 (T x)]
    unfold p3ogJoin
    simp only [p3og_linear_difference p T ha hs,ha,hE u b TreeN.zero h0,hE u b TreeN.one h1]

theorem p3og_edge_commutant_scalar (p : N) (T : R165Endo p)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ r x, T (S p r x) = S p r (T x))
    (hE : ∀ (u : N) (b c : TreeN), TreeN.PathLT c (r248Arity b) →
      ∀ x, T (Q p u b c x) = Q p u b c (T x)) :
    ∃ r : TreeR QStar, ∀ x : H p, T x = S p r x := by
  have hT := p3og_edge_commutant_sector p T ha hs hE
  exact ⟨p3cxAnchorScalar p T ⟨p,TreeN.zero⟩,fun x =>
    p3cx_global_real_commutant_scalar p T hT ha hs x⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3og_forward
#print axioms LocalStar.Rootless.p3og_reverse
#print axioms LocalStar.Rootless.p3og_cross_reduction
#print axioms LocalStar.Rootless.p3og_cross_image
#print axioms LocalStar.Rootless.p3og_same_path

#print axioms LocalStar.Rootless.p3og_four_term
#print axioms LocalStar.Rootless.p3og_rank_formula
#print axioms LocalStar.Rootless.p3og_parent_from_siblings
#print axioms LocalStar.Rootless.p3og_edge_commutant_sector
#print axioms LocalStar.Rootless.p3og_edge_commutant_scalar
