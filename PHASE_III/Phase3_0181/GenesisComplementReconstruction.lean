import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

set_option maxHeartbeats 6000000

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "J" => omegaHaarCompletion_rebase
local notation "Cut" => OmegaHaarAnchorIndex

def ffComplementRead (p : N) (a b : Cut) (x : H p) : H p × H p :=
  (Q p a x, Q p b x)

theorem ff_reconstruct_residual_zero_iff (p : N) (a : Cut) (x : H p) :
    Q p a x = Z p ↔ P p a x = x := by
  change D p x (P p a x) = Z p ↔ _
  exact (omegaHaarCompletion_difference_zero_iff p x (P p a x)).trans eq_comm

theorem ff_reconstruct_pair_kernel (p : N) (a b : Cut) (x : H p) :
    ffComplementRead p a b x = (Z p,Z p) ↔ P p a x = x ∧ P p b x = x := by
  change (Q p a x,Q p b x) = (Z p,Z p) ↔ _
  rw [Prod.mk.injEq,ff_reconstruct_residual_zero_iff,ff_reconstruct_residual_zero_iff]

theorem ff_reconstruct_reach_shared_cut (a b : Cut) (v : N)
    (ha : OmegaSelectedWordReach TreeN.zero a.root (r248Arity a.b) v)
    (hb : OmegaSelectedWordReach TreeN.zero b.root (r248Arity b.b) v) :
    ∃ c : Cut, c.root = v ∧ OmegaHaarAnchorLE c a ∧ OmegaHaarAnchorLE c b := by
  rcases TreeN.le_or_lt a.b b.b with hab | hba
  · exact ⟨⟨v,a.b⟩,rfl,⟨TreeN.le_refl _,ha⟩,⟨hab,hb⟩⟩
  · exact ⟨⟨v,b.b⟩,rfl,⟨TreeN.le_of_lt hba,ha⟩,⟨TreeN.le_refl _,hb⟩⟩

theorem ff_reconstruct_overlap_shared_cut (a b : Cut) (h : R251Overlap a b) :
    ∃ c : Cut, OmegaHaarAnchorLE c a ∧ OmegaHaarAnchorLE c b := by
  obtain ⟨e,i,j,hi,hj⟩ := h
  obtain ⟨c,_,ha,hb⟩ := ff_reconstruct_reach_shared_cut a b e.1
    (r251_edge_source_reach a e i hi) (r251_edge_source_reach b e j hj)
  exact ⟨c,ha,hb⟩

theorem ff_reconstruct_cut_nonzero (p : N) (a : Cut) :
    ∃ x : H p, x ≠ Z p ∧ P p a x = x := by
  let c : Child (r248Arity a.b) := Child.first (TreeN.zero_lt_succ _)
  let x := r249Eta a.root a.b [c]
  have hx : x ≠ Z a.root := r249_eta_nonzero a.root a.b c []
  have hp : P a.root a x = x := by
    change P a.root (r249Base a.root a.b) x = x
    exact r249_eta_fixed a.root a.b [c]
  refine ⟨J a.root p x,?_,?_⟩
  · intro hn
    have he := (omegaHaarCompletion_energy_rebase a.root p x)
    rw [hn] at he
    exact hx ((omegaHaarCompletion_pair_definite a.root x).mp (by
      rw [omegaHaarCompletion_pair_self,← he,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_zero_right]))
  · rw [← omegaHaarCompletion_reminimize_rebase,hp]

theorem ff_reconstruct_nested_fixes (p : N) (a b : Cut) (h : OmegaHaarAnchorLE a b)
    (x : H p) (hx : P p a x = x) : P p b x = x := by
  have he := omegaHaarCompletion_reminimize_nested_up p a b h x
  rwa [hx] at he

theorem ff_reconstruct_overlap_blind (p : N) (a b : Cut) (h : R251Overlap a b) :
    ∃ x : H p, x ≠ Z p ∧ ffComplementRead p a b x = (Z p,Z p) := by
  obtain ⟨c,ha,hb⟩ := ff_reconstruct_overlap_shared_cut a b h
  obtain ⟨x,hx,hc⟩ := ff_reconstruct_cut_nonzero p c
  exact ⟨x,hx,(ff_reconstruct_pair_kernel p a b x).mpr
    ⟨ff_reconstruct_nested_fixes p c a ha x hc,ff_reconstruct_nested_fixes p c b hb x hc⟩⟩

theorem ff_reconstruct_project_opposite_complement (p : N) (a b : Cut)
    (h : R251EdgeDisjoint a b) (x : H p) :
    P p a (Q p b x) = P p a x := by
  change P p a (D p x (P p b x)) = P p a x
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_disjoint_zero p a b x h]
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem ff_reconstruct_disjoint_decode (p : N) (a b : Cut)
    (h : R251EdgeDisjoint a b) (x : H p) :
    A p (P p a (ffComplementRead p a b x).2) (ffComplementRead p a b x).1 = x := by
  change A p (P p a (Q p b x)) (Q p a x) = x
  rw [ff_reconstruct_project_opposite_complement p a b h x,omegaHaarCompletion_residual_decompose]

theorem ff_reconstruct_injective_iff (p : N) (a b : Cut) :
    Function.Injective (ffComplementRead p a b) ↔ R251EdgeDisjoint a b := by
  constructor
  · intro hinj
    rcases r251_overlap_or_disjoint a b with hover | hd
    · obtain ⟨x,hx,he⟩ := ff_reconstruct_overlap_blind p a b hover
      have hz : ffComplementRead p a b (Z p) = (Z p,Z p) :=
        (ff_reconstruct_pair_kernel p a b (Z p)).mpr
          ⟨omegaHaarCompletion_reminimize_zero p a,omegaHaarCompletion_reminimize_zero p b⟩
      exact False.elim (hx (hinj (he.trans hz.symm)))
    · exact hd
  · intro hd x y he
    rw [← ff_reconstruct_disjoint_decode p a b hd x,he,ff_reconstruct_disjoint_decode p a b hd y]

theorem ff_reconstruct_disjoint_bound (p : N) (a b : Cut) (h : R251EdgeDisjoint a b)
    (x : H p) : E p x ≤ E p (Q p a x) + E p (Q p b x) := by
  have he := omegaHaarCompletion_reminimize_energy_le p a (Q p b x)
  rw [ff_reconstruct_project_opposite_complement p a b h x] at he
  rw [omegaHaarCompletion_reminimize_pythagoras p a x,add_comm]
  exact TreeR.add_le_add_left _ he

theorem ff_reconstruct_injective_bound (p : N) (a b : Cut)
    (h : Function.Injective (ffComplementRead p a b)) (x : H p) :
    E p x ≤ E p (Q p a x) + E p (Q p b x) :=
  ff_reconstruct_disjoint_bound p a b ((ff_reconstruct_injective_iff p a b).mp h) x

theorem ff_reconstruct_old_resonance_criterion (p : N) (a b : Cut)
    (h : R251Cross a b ∨ R251Cross b a) :
    (∃ n : TreeN, R251Period p a b (TreeN.succ n)) ↔ R251Exceptional a b :=
  r251_cross_finite_iff_exceptional p a b h


def ffComplementInnovation (p : N) (a b : Cut) (y z : H p) : H p :=
  P p a (D p z (Q p b y))

theorem ff_reconstruct_innovation (p : N) (a b : Cut) (x : H p) :
    ffComplementInnovation p a b (Q p a x) (Q p b x) =
      D p (P p a x) (omegaHaarAngle p a b (P p a x)) := by
  let v := P p a x
  let y := Q p a x
  have hx : A p v y = x := omegaHaarCompletion_residual_decompose p a x
  have hq : Q p b x = A p (Q p b v) (Q p b y) := by
    conv => lhs; rw [← hx]
    change D p (A p v y) (P p b (A p v y)) =
      A p (D p v (P p b v)) (D p y (P p b y))
    rw [omegaHaarCompletion_reminimize_add]
    apply omegaHaarCompletion_pair_ext p
    intro w
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,neg_add]
    exact add_add_add_comm _ _ _ _
  have ht : D p (Q p b x) (Q p b y) = Q p b v := by
    rw [hq]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
      add_assoc,add_neg_cancel,add_zero]
  change P p a (D p (Q p b x) (Q p b y)) = D p v (omegaHaarAngle p a b v)
  rw [ht]
  change P p a (D p v (P p b v)) = D p v (P p a (P p b (P p a v)))
  rw [omegaHaarCompletion_reminimize_difference]
  change D p (P p a (P p a x)) (P p a (P p b (P p a x))) =
    D p (P p a x) (P p a (P p b (P p a (P p a x))))
  rw [omegaHaarCompletion_reminimize_idem]

def ffComplementDecodeCross (p : N) (a b : Cut) (k : TreeR QStar) (y z : H p) : H p :=
  let t := ffComplementInnovation p a b y z
  A p y (A p t (omegaHaarCompletion_scale p k (omegaHaarAngle p a b t)))

theorem ff_reconstruct_cross_decode (o : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (x : H o) :
    let a := r249Base o b
    let f := r249Deep o b d (c::w)
    let l := r249CL b d (c::w)
    let n := r249CN b d (c::w)
    A o (ffComplementDecodeCross o a f (n*l) (Q o a x) (Q o f x))
      (r247E1 o a f l n (P o a x)) = x := by
  intro a f l n
  let v := P o a x
  let M := omegaHaarAngle o a f
  let s := r247Emid o a f l n v
  let z := r247E1 o a f l n v
  let t := ffComplementInnovation o a f (Q o a x) (Q o f x)
  have hn : n*((𝟙 + -l)*l) = 𝟙 := r249C_normalizes b d hlt c w
  have ht : t = D o v (M v) := ff_reconstruct_innovation o a f x
  obtain ⟨_,hs,hz,_,hv,_,_,_,_,_,_,_,_,_⟩ := r249C_path_decomposition o b d hlt c w v v
  change M s = omegaHaarCompletion_scale o l s at hs
  change M z = omegaHaarCompletion_scale o 𝟙 z at hz
  change A o (omegaHaarCompletion_scale o l s) z = M v at hv
  have hm : M t = omegaHaarCompletion_scale o ((𝟙 + -l)*l) s := by
    have hdiff : M (D o v (M v)) = D o (M v) (M (M v)) := by
      unfold M omegaHaarAngle
      simp only [omegaHaarCompletion_reminimize_difference]
    have huv : M (M v) = A o (omegaHaarCompletion_scale o (l*l) s) z := by
      have ha : M (A o (omegaHaarCompletion_scale o l s) z) =
          A o (M (omegaHaarCompletion_scale o l s)) (M z) := r227_angle_add o a f _ _
      have hsc : M (omegaHaarCompletion_scale o l s) =
          omegaHaarCompletion_scale o l (M s) := r227_angle_scale o a f s l
      conv => lhs; rw [← hv,ha,hsc,hs,hz,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_one]
    rw [ht,hdiff,huv,← hv]
    apply omegaHaarCompletion_pair_ext o
    intro u
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,neg_add]
    rw [add_add_add_comm,add_neg_cancel,add_zero,right_distrib,one_mul,neg_mul,right_distrib,neg_mul]
  have hk : (n*l)*((𝟙 + -l)*l) = l := by
    rw [mul_right_comm n,hn,one_mul]
  change A o (A o (Q o a x) (A o t (omegaHaarCompletion_scale o (n*l) (M t)))) z = x
  rw [hm,omegaHaarCompletion_scale_mul,hk,
    omegaHaarCompletion_add_assoc o (Q o a x) (A o t (omegaHaarCompletion_scale o l s)) z,
    omegaHaarCompletion_add_assoc o t (omegaHaarCompletion_scale o l s) z,hv,ht]
  have hjoin : A o (D o v (M v)) (M v) = v := by
    apply omegaHaarCompletion_pair_ext o
    intro u
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
      add_assoc,neg_add_cancel,add_zero]
  rw [hjoin,omegaHaarCompletion_add_comm,omegaHaarCompletion_residual_decompose]

theorem ff_reconstruct_cross_common_fixed (o : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (x : H o) :
    let a := r249Base o b
    let f := r249Deep o b d (c::w)
    let z := r247E1 o a f (r249CL b d (c::w)) (r249CN b d (c::w)) (P o a x)
    P o a z = z ∧ P o f z = z := by
  intro a f z
  have ha : P o a z = z := r247C_E1_fixed o a f _ _ _
  have hz : omegaHaarAngle o a f z = omegaHaarCompletion_scale o 𝟙 z :=
    r247_E_one_eigen o a f _ _ (r249C_path_poly o b d (TreeN.le_of_lt hlt) c w) (P o a x)
  exact ⟨ha,r247_mode_one_Q_fixed o a f z ⟨ha,hz⟩⟩

theorem ff_reconstruct_cross_common_identity (o : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (u : H o) :
    let a := r249Base o b
    let f := r249Deep o b d (c::w)
    P o a u = u → P o f u = u →
      r247E1 o a f (r249CL b d (c::w)) (r249CN b d (c::w)) u = u := by
  intro a f ha hf
  apply r247C_E1_on_one o a f _ _ (r249C_normalizes b d hlt c w)
  change P o a (P o f (P o a u)) = omegaHaarCompletion_scale o 𝟙 u
  rw [ha,hf,ha,omegaHaarCompletion_scale_one]

theorem ff_reconstruct_cross_decode_orthogonal (o : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (x u : H o) :
    let a := r249Base o b
    let f := r249Deep o b d (c::w)
    let l := r249CL b d (c::w)
    let n := r249CN b d (c::w)
    P o a u = u → P o f u = u →
      B o (ffComplementDecodeCross o a f (n*l) (Q o a x) (Q o f x)) u = 𝟘 := by
  intro a f l n ha hf
  let z := r247E1 o a f l n (P o a x)
  let y := ffComplementDecodeCross o a f (n*l) (Q o a x) (Q o f x)
  have he : A o y z = x := ff_reconstruct_cross_decode o b d hlt c w x
  have hz : B o z u = B o x u := by
    change B o (r247E1 o a f l n (P o a x)) u = B o x u
    rw [r247C_E1_selfAdjoint,ff_reconstruct_cross_common_identity o b d hlt c w u ha hf,
      omegaHaarCompletion_reminimize_selfAdjoint,ha]
  have hsum : B o y u + B o z u = B o x u := by
    rw [← omegaHaarCompletion_pair_add_left,he]
  have heq := congrArg (fun q : TreeR QStar => q + -(B o z u)) hsum
  rw [add_assoc,add_neg_cancel,add_zero,hz,add_neg_cancel] at heq
  exact heq

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffComplementRead
#print axioms LocalStar.Rootless.ff_reconstruct_residual_zero_iff
#print axioms LocalStar.Rootless.ff_reconstruct_pair_kernel
#print axioms LocalStar.Rootless.ff_reconstruct_reach_shared_cut
#print axioms LocalStar.Rootless.ff_reconstruct_overlap_shared_cut
#print axioms LocalStar.Rootless.ff_reconstruct_cut_nonzero
#print axioms LocalStar.Rootless.ff_reconstruct_nested_fixes
#print axioms LocalStar.Rootless.ff_reconstruct_overlap_blind
#print axioms LocalStar.Rootless.ff_reconstruct_project_opposite_complement
#print axioms LocalStar.Rootless.ff_reconstruct_disjoint_decode
#print axioms LocalStar.Rootless.ff_reconstruct_injective_iff
#print axioms LocalStar.Rootless.ff_reconstruct_disjoint_bound
#print axioms LocalStar.Rootless.ff_reconstruct_injective_bound
#print axioms LocalStar.Rootless.ff_reconstruct_old_resonance_criterion
#print axioms LocalStar.Rootless.ffComplementInnovation
#print axioms LocalStar.Rootless.ff_reconstruct_innovation
#print axioms LocalStar.Rootless.ffComplementDecodeCross
#print axioms LocalStar.Rootless.ff_reconstruct_cross_decode
#print axioms LocalStar.Rootless.ff_reconstruct_cross_common_fixed
#print axioms LocalStar.Rootless.ff_reconstruct_cross_common_identity
#print axioms LocalStar.Rootless.ff_reconstruct_cross_decode_orthogonal
