import Phase3_0118.RegionalAccess
import Phase3_0099.RegionalScalar
import Phase3_0102.FixedArityDynamics

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground

section

variable (p : OmegaNode TreeN.zero)

local notation "Alg" => R181ResponseAlgebra p
local notation "E" => r181AlgebraRep p
local notation "K" => OmegaHaarAnchorIndex
local notation "P" => omegaHaarCompletion_reminimize p
local notation "T" => r181AlgebraMul p
local notation "Z" => omegaHaarCompletion_zero p
local notation "C" => r185ConeRegion
local notation "L" => r185RegionAlgebra p

def pgConeInclusion (a d : K) : Prop :=
    ∀ A : Alg, L (C a) A → L (C d) A

def pgConeCommute (a d : K) : Prop :=
    ∀ A B : Alg, L (C a) A → L (C d) B → T A B = T B A

theorem pg_common_exterior_edge (a d : K) :
    ∃ e, P a (r163EdgeUnit p e) = Z ∧ P d (r163EdgeUnit p e) = Z := by
    obtain ⟨s,ha,hd⟩ := omegaHaarAnchorLE_common a d
    let e := (omegaParent TreeN.zero s.root,omegaIncoming TreeN.zero s.root)
    have he : r185OmitRegion e s := r185OmitRegion_incoming s
    exact ⟨e,r185Omitted_unit_zero p a e (r185OmitRegion_down e a s ha he),
        r185Omitted_unit_zero p d e (r185OmitRegion_down e d s hd he)⟩

theorem pg_sector_mem_cone_iff (a d : K) :
    L (C d) (r181AlgebraClass p (.sector a)) ↔ OmegaHaarAnchorLE a d := by
    constructor
    · intro h
      obtain ⟨k,hk⟩ := p3cw_cone_algebra_outside p d _ h
      obtain ⟨e,ha0,hd0⟩ := pg_common_exterior_edge p a d
      have hkey : P a (r163EdgeUnit p e) =
          omegaHaarCompletion_scale p k (r163EdgeUnit p e) := hk _ hd0
      have eq := congrArg (omegaHaarCompletion_pair p (r163EdgeUnit p e)) hkey
      rw [ha0,omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_scale_right,
          r163EdgeUnit_pair_self,mul_one] at eq
      apply (p3acc_exterior_kill_iff p a d).mp
      intro x hx
      have hpx : P a x = omegaHaarCompletion_scale p k x := hk x hx
      rw [hpx,← eq,omegaHaarCompletion_scale_zero]
    · exact fun h => r185RegionAlgebra_sector p _ a h

theorem pg_cone_inclusion_iff (a d : K) :
    pgConeInclusion p a d ↔ OmegaHaarAnchorLE a d := by
    constructor
    · intro h
      exact (pg_sector_mem_cone_iff p a d).mp
          (h _ (r185RegionAlgebra_sector p _ a (omegaHaarAnchorLE_refl a)))
    · exact r185Cone_isotony p a d

theorem pg_cone_ext_iff (a d : K) :
    (∀ A : Alg, L (C a) A ↔ L (C d) A) ↔ a = d := by
    constructor
    · intro h
      have h₁ := (pg_cone_inclusion_iff p a d).mp (fun A => (h A).mp)
      have h₂ := (pg_cone_inclusion_iff p d a).mp (fun A => (h A).mpr)
      apply r252C_projector_injective p a d
      intro x
      exact (omegaHaarCompletion_reminimize_nested_down p a d h₁ x).symm.trans
          (omegaHaarCompletion_reminimize_nested_up p d a h₂ x)
    · intro h A
      rw [h]

theorem pg_cone_commute_symm (a d : K) (h : pgConeCommute p a d) :
    pgConeCommute p d a := fun A B hA hB => (h B A hB hA).symm

theorem pg_cone_no_cross (a d : K) (h : pgConeCommute p a d)
    (s t : K) (hs : OmegaHaarAnchorLE s a) (ht : OmegaHaarAnchorLE t d) :
    ¬ (R251Cross s t ∨ R251Cross t s) := by
    have hc := h _ _ (r185RegionAlgebra_sector p _ s hs) (r185RegionAlgebra_sector p _ t ht)
    apply (p3acc_boundary_sector_commute_iff p s t).mp
    intro x
    have he := congrArg (fun A => E A x) hc
    change E (T _ _) x = E (T _ _) x at he
    rw [r181AlgebraMul_rep,r181AlgebraMul_rep] at he
    exact he

theorem pg_nested_commute_binary (a d : K) (h : pgConeCommute p a d)
    (had : OmegaHaarAnchorLE a d) : a.b = TreeN.zero ∧ d.b = TreeN.zero := by
    cases TreeN.le_or_lt d.b TreeN.zero with
    | inl hd =>
      exact ⟨TreeN.le_antisymm (TreeN.le_trans had.1 hd) (TreeN.zero_le _),
          TreeN.le_antisymm hd (TreeN.zero_le _)⟩
    | inr hd =>
      let c : Child (r248Arity TreeN.zero) := Child.first (TreeN.zero_lt_succ _)
      let s := r249Base a.root TreeN.zero
      let t := r249Deep a.root TreeN.zero d.b [c]
      have hs : OmegaHaarAnchorLE s a := ⟨TreeN.zero_le _,OmegaSelectedWordReach.origin⟩
      have ht : OmegaHaarAnchorLE t d := by
        refine ⟨TreeN.le_refl _,?_⟩
        exact (omegaSelectedWordReach_step_iff TreeN.zero d.root (r248Arity d.b)
            a.root had.2 TreeN.zero).mpr (TreeN.zero_lt_succ _)
      have hx : R251Cross s t := ⟨a.root,TreeN.zero,d.b,c,[],hd,rfl,rfl⟩
      exact (pg_cone_no_cross p a d h s t hs ht (Or.inl hx)).elim

theorem pg_binary_cones_commute (a d : K) (ha : a.b = TreeN.zero) (hd : d.b = TreeN.zero) :
    pgConeCommute p a d := by
    have incl (r : K) (hr : r.b = TreeN.zero) (s : K) (hs : C r s) : p3czArityRegion TreeN.zero s := by
      change OmegaHaarAnchorLE s r at hs
      exact (TreeN.le_antisymm hs.1 (by rw [hr]; exact TreeN.zero_le _)).trans hr
    intro A B hA hB
    obtain ⟨X,hX,rfl⟩ := hA
    obtain ⟨Y,hY,rfl⟩ := hB
    apply r181AlgebraRep_injective p
    funext x
    rw [r181AlgebraMul_rep,r181AlgebraMul_rep]
    exact p3cz_arity_expr_commute p TreeN.zero X Y
        (r185RegionExpr_mono _ _ (incl a ha) X hX) (r185RegionExpr_mono _ _ (incl d hd) Y hY) x

theorem pg_cones_commute_iff (a d : K) :
    pgConeCommute p a d ↔ r185AnchorDisjoint a d ∨ (a.b = TreeN.zero ∧ d.b = TreeN.zero) := by
    constructor
    · intro h
      have hx := pg_cone_no_cross p a d h a d (omegaHaarAnchorLE_refl a) (omegaHaarAnchorLE_refl d)
      rcases r251_sector_cases a d with had|hda|hd|hc|hc
      · exact Or.inr (pg_nested_commute_binary p a d h had)
      · exact Or.inr (pg_nested_commute_binary p d a (pg_cone_commute_symm p a d h) hda).symm
      · exact Or.inl hd
      · exact (hx (Or.inl hc)).elim
      · exact (hx (Or.inr hc)).elim
    · rintro (hd|⟨ha,hd⟩)
      · exact r185Cone_locality p a d hd
      · exact pg_binary_cones_commute p a d ha hd

theorem pg_cone_abelian_iff (a : K) : pgConeCommute p a a ↔ a.b = TreeN.zero :=
    ⟨fun h => (pg_nested_commute_binary p a a h (omegaHaarAnchorLE_refl a)).1,
     fun h => pg_binary_cones_commute p a a h h⟩

theorem pg_disjoint_excludes_inclusion (a d : K) (hd : r185AnchorDisjoint a d) :
    ¬ pgConeInclusion p a d := by
    intro h
    obtain ⟨e,m,n,hem,hen⟩ := r251_overlap_of_reach d a ((pg_cone_inclusion_iff p a d).mp h).2
    exact (hd e).elim (fun ha => ha n hen) (fun hb => hb m hem)

theorem pg_disjoint_iff_commuting_incomparable (a d : K) :
    r185AnchorDisjoint a d ↔
      pgConeCommute p a d ∧ ¬ pgConeInclusion p a d ∧ ¬ pgConeInclusion p d a := by
    constructor
    · intro hd
      exact ⟨r185Cone_locality p a d hd,pg_disjoint_excludes_inclusion p a d hd,
          pg_disjoint_excludes_inclusion p d a (r185AnchorDisjoint_symm a d hd)⟩
    · rintro ⟨h,hn,hm⟩
      have hx := pg_cone_no_cross p a d h a d (omegaHaarAnchorLE_refl a) (omegaHaarAnchorLE_refl d)
      rcases r251_sector_cases a d with had|hda|hd|hc|hc
      · exact (hn ((pg_cone_inclusion_iff p a d).mpr had)).elim
      · exact (hm ((pg_cone_inclusion_iff p d a).mpr hda)).elim
      · exact hd
      · exact (hx (Or.inl hc)).elim
      · exact (hx (Or.inr hc)).elim
def pgScalarOperator (A : Alg) : Prop :=
    ∃ k : TreeR QStar, A = r181AlgebraScale p k (r181AlgebraOne p)

theorem pg_sector_nonscalar (a : K) : ¬ pgScalarOperator p (r181AlgebraClass p (.sector a)) := by
    rintro ⟨k,he⟩
    let d := r252CAux a
    have hn : ¬ pgConeInclusion p a d := pg_disjoint_excludes_inclusion p a d (r252C_aux_disjoint a)
    apply hn
    apply (pg_cone_inclusion_iff p a d).mpr
    apply (pg_sector_mem_cone_iff p a d).mp
    rw [he]
    exact r185RegionAlgebra_scale p _ k _ (r185RegionAlgebra_one p _)

theorem pg_disjoint_intersection (a d : K) (hd : r185AnchorDisjoint a d) (A : Alg) :
    (L (C a) A ∧ L (C d) A) ↔ pgScalarOperator p A := by
    constructor
    · rintro ⟨h₁,h₂⟩
      obtain ⟨k,hk⟩ := p3cw_cone_algebra_outside p a A h₁
      obtain ⟨j,hj⟩ := p3cw_cone_algebra_outside p d A h₂
      obtain ⟨e,ha0,hd0⟩ := pg_common_exterior_edge p a d
      have eq := congrArg (omegaHaarCompletion_pair p (r163EdgeUnit p e))
          ((hk _ ha0).symm.trans (hj _ hd0))
      rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
          r163EdgeUnit_pair_self,mul_one,mul_one] at eq
      subst j
      refine ⟨k,?_⟩
      apply r181AlgebraRep_injective p
      funext x
      rw [r181AlgebraScale_rep,r181AlgebraOne_rep]
      have hres : P a (omegaHaarCompletion_residual p a x) = Z := by
        change P a (omegaHaarCompletion_difference p x (P a x)) = Z
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
      have hd0x := omegaHaarCompletion_reminimize_disjoint_zero p d a x
          (r185AnchorDisjoint_symm a d hd)
      rw [← omegaHaarCompletion_residual_decompose p a x,r181AlgebraRep_add,hk _ hres,
          hj _ hd0x,omegaHaarCompletion_scale_add]
    · rintro ⟨k,rfl⟩
      exact ⟨r185RegionAlgebra_scale p _ k _ (r185RegionAlgebra_one p _),
          r185RegionAlgebra_scale p _ k _ (r185RegionAlgebra_one p _)⟩

theorem pg_overlap_nonscalar_witness (a d : K) (h : R251Overlap a d) :
    ∃ s : K, L (C a) (r181AlgebraClass p (.sector s)) ∧
        L (C d) (r181AlgebraClass p (.sector s)) ∧
        ¬ pgScalarOperator p (r181AlgebraClass p (.sector s)) := by
    obtain ⟨e,m,n,hem,hen⟩ := h
    let s : K := ⟨e.1,TreeN.zero⟩
    have ha : OmegaHaarAnchorLE s a := ⟨TreeN.zero_le _,r251_edge_source_reach a e m hem⟩
    have hd : OmegaHaarAnchorLE s d := ⟨TreeN.zero_le _,r251_edge_source_reach d e n hen⟩
    exact ⟨s,r185RegionAlgebra_sector p _ s ha,r185RegionAlgebra_sector p _ s hd,
        pg_sector_nonscalar p s⟩

theorem pg_disjoint_iff_scalar_intersection (a d : K) :
    r185AnchorDisjoint a d ↔
      ∀ A : Alg, (L (C a) A ∧ L (C d) A) ↔ pgScalarOperator p A := by
    constructor
    · exact pg_disjoint_intersection p a d
    · intro h
      cases r251_overlap_or_disjoint a d with
      | inl ho =>
        obtain ⟨s,ha,hd,hn⟩ := pg_overlap_nonscalar_witness p a d ho
        exact (hn ((h _).mp ⟨ha,hd⟩)).elim
      | inr hd => exact hd

end

end LocalStar.Rootless
