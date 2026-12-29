import Phase3_0148.GenesisResponseOrder
import Phase3_0173.GenesisComplexCutObstruction
import Phase3_0253.CR5901637bPortWitness

open CSR CRing TreeR

namespace LocalStar.Rootless.PaperA

set_option warningAsError true

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize

abbrev Readings (p : N) := N → TreeN → H p → H p

def Siblings (p : N) (L R : Readings p) : Prop :=
  ∀ u b, ∃ c d, TreeN.PathLT c (r248Arity b) ∧ TreeN.PathLT d (r248Arity b) ∧
    c ≠ d ∧ (∀ x, L u b x = p3gpEdge p u b c x) ∧ (∀ x, R u b x = p3gpEdge p u b d x)

theorem canonical_pair (p : N) :
    Siblings p (fun u b => p3gpEdge p u b TreeN.zero)
      (fun u b => p3gpEdge p u b TreeN.one) := by
  intro u b
  exact ⟨TreeN.zero, TreeN.one, TreeN.zero_lt_succ _,
    TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _), (fun h => nomatch h),
    (fun _ => rfl), (fun _ => rfl)⟩

variable (p : N) (L R : Readings p)

def recover (u : N) (b : TreeN) (x : H p) : H p :=
  D p (A p (L u b x) (R u b x)) (L u b (R u b x))

def precedes (u v : N) : Prop :=
  ∃ b, ∀ x, recover p L R u b (recover p L R v b x) = recover p L R v b x

def covers (u v : N) : Prop :=
  precedes p L R u v ∧ u ≠ v ∧
    ∀ w, precedes p L R u w → precedes p L R w v → w = u ∨ w = v

variable (h : Siblings p L R)

include h in
theorem recover_sector (u : N) (b : TreeN) (x : H p) :
    recover p L R u b x = P p ⟨u,b⟩ x := by
  obtain ⟨c,d,hc,hd,hcd,hl,hr⟩ := h u b
  unfold recover
  rw [hl,hr,hl]
  exact p3og_parent_from_siblings p u b c d hc hd hcd x

include h in
theorem recover_cone (u v : N) :
    precedes p L R u v ↔ OmegaInCone TreeN.zero u v := by
  unfold precedes
  simp only [recover_sector p L R h]
  exact p3go_response_cone_iff p u v

include h in
theorem recover_parent (u v : N) :
    covers p L R u v ↔ omegaParent TreeN.zero v = u := by
  unfold covers
  simp only [recover_cone p L R h, ← p3go_response_cone_iff p]
  exact p3go_response_cover_parent p u v

variable (T : R165Endo p)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ r x, T (S p r x) = S p r (T x))
    (hl : ∀ u b x, T (L u b x) = L u b (T x))
    (hr : ∀ u b x, T (R u b x) = R u b (T x))

include ha hs in
private theorem preserve_diff (x y : H p) : T (D p x y) = D p (T x) (T y) := by
  have hn (z : H p) : omegaHaarCompletion_neg p z = S p (-𝟙) z := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
  unfold omegaHaarCompletion_difference
  rw [ha,hn,hs,← hn]

include h ha hs hl hr in
theorem commutes_with_sectors : R181SectorCommutant p T := by
  rintro ⟨u,b⟩ x
  rw [← recover_sector p L R h u b x, ← recover_sector p L R h u b (T x)]
  unfold recover
  rw [preserve_diff p T ha hs, ha, hl, hr, hl, hr]

include h ha hs hl hr in
theorem scalar :
    ∃ r : TreeR QStar, ∀ x : H p, T x = S p r x :=
  ⟨p3cxAnchorScalar p T ⟨p,TreeN.zero⟩, fun x =>
    p3cx_global_real_commutant_scalar p T (commutes_with_sectors p L R h T ha hs hl hr) ha hs x⟩

include h ha hs hl hr in
theorem no_common_complex_structure : ¬ (∀ x, T (T x) = S p (-𝟙) x) := by
  intro hJ
  apply ff_complex_no_edge_complements p (CNNA.PortWitness.first TreeN.zero) T ha hs hJ
  intro u b c _ x
  have he := commutes_with_sectors p L R h T ha hs hl hr
  unfold p3gpEdge
  rw [preserve_diff p T ha hs, he, he]

#print axioms canonical_pair
#print axioms recover_sector
#print axioms recover_cone
#print axioms recover_parent
#print axioms commutes_with_sectors
#print axioms scalar
#print axioms no_common_complex_structure

end LocalStar.Rootless.PaperA
