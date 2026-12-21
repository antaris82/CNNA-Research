import Phase3_0254.CR53d36368ContactSupport
import Rootless_Global.G707HaarDirectedResponseConvergence

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.MovingSupport CNNA.ContactSupport

namespace CNNA.MixedAnchors

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "C" => OmegaHaarCompletionConverges
local notation "Idx" => OmegaHaarAnchorIndex
local notation "Mark" => r173Marking
local notation "Mem" => r173MarkingMember
local notation "Edges" => List (OmegaOrientedEdge o)
local notation "E" => r164EdgeCoord
local notation "R" => r163EdgeUnit
local notation "Q" => omegaSelectedChildIndices
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable (p : N)

inductive Block (allow : Idx → Prop) : V p → V p → Prop where
    | segment {a : Idx} {x y : V p} (ha : allow a) (h : Walk p a x y) : Block allow x y
    | compose {x y z : V p} (h : Block allow x y) (g : Block allow y z) : Block allow x z

def unrestricted (_ : Idx) := True

def bounded (b : TreeN) (a : Idx) := TreeN.PathLE a.b b

theorem norm {allow : Idx → Prop} {x y : V p} (h : Block p allow x y) :
    B p y y = B p x x := by
    induction h with
    | segment ha h => exact (walk_trace p _ h).1
    | compose h g ih ig => exact ig.trans ih

theorem lift_fixed {a d : Idx} (ad : OmegaHaarAnchorLE a d) {x : V p} (h : Fixed p a x) :
    Fixed p d x := by
    have e := omegaHaarCompletion_reminimize_nested_up p a d ad x
    unfold Fixed at h
    rw [h] at e
    exact e

theorem telescope (x y z : V p) : A p (D p z y) (D p y x) = D p z x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        add_assoc,← add_assoc (-(B p w y)),neg_add_cancel,zero_add]

theorem common {allow : Idx → Prop} {x y : V p} (h : Block p allow x y) :
    ∃ a : Idx, Fixed p a (D p y x) := by
    induction h with
    | @segment a x y ha h => exact ⟨a,walk_difference p a h⟩
    | @compose x y z h g ih ig =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨d,hd⟩ := ig
      obtain ⟨u,hu,hv⟩ := omegaHaarAnchorLE_common a d
      refine ⟨u,?_⟩
      rw [← telescope p x y z]
      exact fixed_add p u (lift_fixed p hv hd) (lift_fixed p hu ha)

theorem finite_rigid {allow : Idx → Prop} {x y : V p} (h : Block p allow x y)
    (hd : FiniteChange p x y) : y = x := by
    obtain ⟨a,ha⟩ := common p h
    obtain ⟨e,he⟩ := hd
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp
        (r178Sector_finite_fixed_zero p a e _ he ha)

theorem marked_rigid {allow : Idx → Prop} {x y : V p} (h : Block p allow x y)
    (v w : N) (k l : TreeN) (m : Mark k) (n : Mark l)
    (hx : Mem p v k m x) (hy : Mem p w l n y) : y = x :=
    finite_rigid p h ⟨_,finite_difference p _ _ _ _
        (p3bb_marking_member_support p w l n _ hy) (p3bb_marking_member_support p v k m _ hx)⟩

theorem contact_loop (v : N) (k : TreeN) (m : Mark k) (H : R165Endo p)
    (hH : r173Holonomy p v k m H) (x : V p) (hx : Mem p v k m x) :
    Block p unrestricted x (H x) ↔ H x = x := by
    constructor
    · exact fun h => marked_rigid p h v v k k m m hx (r173Holonomy_member p v k m H hH x hx)
    · intro he
      rw [he]
      exact .segment (a:=⟨v,k⟩) trivial (.stay x)

theorem moves_iff {allow : Idx → Prop} {x y : V p} (h : Block p allow x y) :
    Moves p x y ↔ y = x := by
    constructor
    · exact fun hm => finite_rigid p h (moves_finite p hm)
    · intro he
      rw [he]
      exact .stay x

theorem compressed {allow : Idx → Prop} {x y : V p} (h : Block p allow x y)
    (v w : N) (k l : TreeN) (m : Mark k) (n : Mark l) (hx : Mem p v k m x)
    (L T : V p) (hf : r170OrthonormalFrame p L T) (hl : Mem p w l n L) (hr : Mem p w l n T) :
    let z := r174PlaneProjection p L T y
    B p z z = B p x x → y = x ∧ z = x := by
    intro z he
    have hz : y = z := projection_exact p L T y hf (he.trans (norm p h).symm)
    have hs := p3bb_frame_support p _ L T (p3bb_marking_member_support p w l n L hl)
      (p3bb_marking_member_support p w l n T hr) (B p y L) (B p y T)
    change r178FiniteSupported p _ z at hs
    rw [← hz] at hs
    have heq := finite_rigid p h ⟨_,finite_difference p y x _ _ hs
      (p3bb_marking_member_support p v k m x hx)⟩
    exact ⟨heq,hz.symm.trans heq⟩

def row (v : N) : List TreeN → V p
    | [] => Z p
    | c :: cs => A p (R p (v,c)) (row v cs)

theorem row_pair (x : V p) (v : N) (cs : List TreeN) :
    B p (row p v cs) x = SComplex.sumRL cs (fun c => E p x (v,c)) := by
    induction cs with
    | nil => exact omegaHaarCompletion_pair_zero_left p x
    | cons c cs ih =>
      rw [row,omegaHaarCompletion_pair_add_left,ih,omegaHaarCompletion_pair_comm p (R p _)]
      rfl

def probe (b : TreeN) (v : N) :=
    D p (R p (omegaParent o v,omegaIncoming o v)) (row p v (Q (s b)))

def flow (b : TreeN) (x : V p) := ∀ v, B p (probe p b v) x = 𝟘

theorem flow_iff (b : TreeN) (x : V p) :
    flow p b x ↔ ∀ v, E p x (omegaParent o v,omegaIncoming o v) =
        SComplex.sumRL (Q (s b)) (fun c => E p x (v,c)) := by
    unfold flow probe
    simp only [omegaHaarCompletion_pair_difference_left,row_pair,omegaHaarCompletion_pair_comm p (R p _)]
    constructor
    · exact fun h v => eq_of_add_neg_eq_zero (h v)
    · intro h v
      change E p x _ + -_ = 𝟘
      rw [h,add_neg_cancel]

theorem fixed_flow (b : TreeN) (a : Idx) (ha : bounded b a) (x : V p)
    (hx : Fixed p a x) : flow p b x := by
    apply (flow_iff p b x).mpr
    let y := omegaHaarCompletion_sectorStage p a x
    have he (e) : E p x e = omegaRealEdgeDrop (omegaHaarStagePotential a.root a.b y) e := by
        have h : E p (P p a x) e = E p x e := congrArg (fun w => E p w e) hx
        rw [← h,r164EdgeCoord_drop,omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_edge]
        rfl
    intro v
    simp only [he]
    exact omegaHaarRealLift_nestedKirchhoff a.b b a.root _ _ _ _ _ y.val
        (omegaHaarStageChildIncl a.b b ha) (fun _ => rfl) v

theorem block_flow (b : TreeN) {x y : V p} (h : Block p (bounded b) x y) :
    flow p b (D p y x) := by
    induction h with
    | segment ha h => exact fixed_flow p b _ ha _ (walk_difference p _ h)
    | @compose x y z h g ih ig =>
      intro v
      rw [← telescope p x y z,omegaHaarCompletion_pair_add_right,ig v,ih v,add_zero]

theorem finite_flow_zero (b : TreeN) (x : V p) (e : Edges) (he : r178FiniteSupported p e x)
    (hx : flow p b x) : x = Z p := by
    have hk := (flow_iff p b x).mp hx
    apply r164EdgeCoord_ext p
    rintro ⟨v,j⟩
    let u := omegaStep o v j
    let d := omegaFiniteGradientCylinderDepth u e
    have go (n : TreeN) (w : Word (Child (s (s b)))) (hn : TreeN.PathLE d (n + Word.depth w)) :
        E p x (omegaParent o (omegaSelectedWordNode o u w),
            omegaIncoming o (omegaSelectedWordNode o u w)) = 𝟘 := by
        induction n generalizing w with
        | nil =>
            rw [hk]
            apply SComplex.sumRL_eq_zero
            intro i hi
            let c : Child (s (s b)) := ⟨i,(omegaSelectedChildIndices_mem_iff _ _).mp hi⟩
            exact he _ (omegaFiniteGradientCylinder_edge_outside _ u e w c hn)
        | cons h n ih =>
            cases h
            rw [hk]
            apply SComplex.sumRL_eq_zero
            intro i hi
            let c : Child (s (s b)) := ⟨i,(omegaSelectedChildIndices_mem_iff _ _).mp hi⟩
            have hh : TreeN.PathLE d (n + Word.depth (c :: w)) := by
                change TreeN.PathLE d (n + s (Word.depth w))
                rw [TreeN.add_succ]
                exact hn
            have h₀ := ih (c :: w) hh
            rw [omegaSelectedWordNode_cons,omegaParent_step,omegaIncoming_step] at h₀
            exact h₀
    have h := go d [] (TreeN.le_add d _)
    change E p x (omegaParent o (omegaStep o v j),omegaIncoming o (omegaStep o v j)) = 𝟘 at h
    rw [omegaParent_step,omegaIncoming_step] at h
    rw [h]
    exact (omegaHaarCompletion_pair_zero_left p _).symm

def Approx (b : TreeN) (x y : V p) :=
    ∀ k, ∃ z, Block p (bounded b) x z ∧ r73HaarSqDist p y z ≤ TreeR.ofQ (eps (K := QStar) k)

theorem discrepancy (b : TreeN) {x y : V p} (h : Block p (bounded b) x y) (z : V p) (v : N) :
    let a := B p (probe p b v) (D p z x)
    a*a ≤ B p (probe p b v) (probe p b v) * r73HaarSqDist p z y := by
    have hc := r61C_haarPair_cauchySchwarz p (probe p b v) (D p z y)
    rw [omegaHaarCompletion_pair_self p (D p z y)] at hc
    have eq : B p (probe p b v) (D p z y) = B p (probe p b v) (D p z x) := by
      rw [← ContactSupport.translate p x z y,omegaHaarCompletion_pair_difference_right,
          block_flow p b h v,neg_zero,add_zero]
    rw [eq] at hc
    exact hc

theorem approx_flow (b : TreeN) {x y : V p} (h : Approx p b x y) : flow p b (D p y x) := by
    intro v
    let u := probe p b v
    obtain ⟨j,hj⟩ := TreeR.archimedean (B p u u)
    let c : QStar := natCast j
    have hc : (𝟘 : QStar) ≤ c := TOField.natCast_nonneg j
    have hu : B p u u ≤ TreeR.ofQ c := TreeR.le_of_lt hj
    apply (omegaReal_square_eq_zero_iff _).1
    apply TreeR.le_antisymm _ (omegaReal_square_nonneg _)
    apply TreeR.le_of_forall_le_add_eps
    intro k
    let i := omegaCylinderTraceModulus c k
    obtain ⟨z,hz,hb⟩ := h i
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_pair_nonneg p u) hb
    have h₂ := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) i)) hu
    rw [mul_comm (TreeR.ofQ (eps i)) (B p u u),mul_comm (TreeR.ofQ (eps i)) (TreeR.ofQ c),
        ← TreeR.ofQ_mul] at h₂
    have h₃ := omegaCylinderTraceModulus_bound c hc k i (TreeN.le_refl i)
    have h₄ := TOField.mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) k) (eps_le_one (K := QStar) k)
    rw [mul_one] at h₄
    rw [zero_add]
    exact TreeR.le_trans (discrepancy p b hz y v) (TreeR.le_trans h₁ (TreeR.le_trans h₂
        (TreeR.ofQ_le_ofQ (TOField.le_trans h₃ h₄))))

theorem approx_rigid (b : TreeN) {x y : V p} (h : Approx p b x y)
    (hd : FiniteChange p x y) : y = x := by
    obtain ⟨e,he⟩ := hd
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp
        (finite_flow_zero p b _ e he (approx_flow p b h))

theorem approx_loop (b : TreeN) (v : N) (k : TreeN) (m : Mark k) (H : R165Endo p)
    (hH : r173Holonomy p v k m H) (x : V p) (hx : Mem p v k m x) :
    Approx p b x (H x) ↔ H x = x := by
    constructor
    · intro h
      exact approx_rigid p b h ⟨_,finite_difference p _ _ _ _
        (p3bb_marking_member_support p v k m _ (r173Holonomy_member p v k m H hH x hx))
        (p3bb_marking_member_support p v k m _ hx)⟩
    · intro he
      rw [he]
      intro j
      refine ⟨x,.segment (a:=⟨v,b⟩) (TreeN.le_refl _) (.stay x),?_⟩
      unfold r73HaarSqDist
      rw [(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,← omegaHaarCompletion_pair_self,
          omegaHaarCompletion_pair_zero_left,← TreeR.ofQ_zero]
      exact TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) j)

theorem frequent_approx (b : TreeN) {x y : V p} (f : TreeN → V p) (hf : C p f y)
    (h : ∀ i, ∃ j, TreeN.PathLE i j ∧ Block p (bounded b) x (f j)) :
    Approx p b x y := by
    intro k
    obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hf k
    obtain ⟨j,hj,hb⟩ := h i
    exact ⟨f j,hb,hi j hj⟩

theorem limit_loop (b : TreeN) (v : N) (k : TreeN) (m : Mark k) (H : R165Endo p)
    (hH : r173Holonomy p v k m H) (x : V p) (hx : Mem p v k m x) (f : TreeN → V p)
    (hf : C p f (H x)) (h : ∀ i, ∃ j, TreeN.PathLE i j ∧ Block p (bounded b) x (f j)) :
    H x = x :=
    (approx_loop p b v k m H hH x hx).mp (frequent_approx p b f hf h)

theorem wider_approximation (x : V p) (b k : TreeN) :
    ∃ a : Idx, TreeN.PathLT b a.b ∧ Fixed p a (P p a x) ∧
        flow p a.b (P p a x) ∧ r73HaarSqDist p x (P p a x) ≤ TreeR.ofQ (eps (K := QStar) k) := by
    obtain ⟨d,hd⟩ := r185Directed_response_energy p x k
    obtain ⟨a,ha,hb⟩ := omegaHaarAnchorLE_common d ⟨p,s b⟩
    have hf : Fixed p a (P p a x) := omegaHaarCompletion_reminimize_idem p a x
    exact ⟨a,TreeN.lt_of_succ_le hb.1,hf,fixed_flow p a.b a (TreeN.le_refl _) _ hf,hd a ha⟩

theorem widening_gap (x y : V p) (h : FiniteChange p x y) (hne : y ≠ x) (b k : TreeN) :
    let z := D p y x
    ∃ a : Idx, TreeN.PathLT b a.b ∧ flow p a.b (P p a z) ∧ P p a z ≠ z ∧
        r73HaarSqDist p z (P p a z) ≤ TreeR.ofQ (eps (K := QStar) k) := by
    intro z
    obtain ⟨a,ha,_,hf,hd⟩ := wider_approximation p z b k
    refine ⟨a,ha,hf,?_,hd⟩
    intro e
    rw [e] at hf
    obtain ⟨F,hF⟩ := h
    exact hne ((omegaHaarCompletion_difference_zero_iff p _ _).mp
        (finite_flow_zero p a.b z F hF hf))

end CNNA.MixedAnchors
