import Phase3_0254.CR53d36368HelicityTest

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.MovingSupport

namespace CNNA.MarkGap

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => OmegaOrientedEdge o
local notation "P" => omegaParent o
local notation "S" => omegaStep o
local notation "I" => OmegaHaarAnchorIndex
local notation "C" => r164EdgeCoord
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "Sum" => SComplex.sumRL
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def near (v : N) (k : TreeN) (u : N) := u = P v ∨ u = v ∨ u = S v k

theorem single (v : N) (l : List TreeN) (e : E) (h : InL e (r164MarkedShellEdges v l)) :
    e.1 = P v ∨ e.1 = v := by
    change e = (P v,omegaIncoming o v) ∨ InL e (omegaMarkedStarEdges v l) at h
    rcases h with rfl|h
    · exact Or.inl rfl
    · obtain ⟨_,_,he⟩ := inL_mapL_inv h
      exact Or.inr (congrArg Prod.fst he)

def support (v : N) (k : TreeN) (m : r173Marking k) :=
    appL (r164MarkedShellEdges v m.left) (r164MarkedShellEdges (S v k) m.right)

theorem bound (v : N) (k : TreeN) (m : r173Marking k) (e : E) (h : InL e (support v k m)) :
    near v k e.1 := by
    rcases inL_appL_cases _ _ h with ha|hb
    · exact (single _ _ e ha).imp_right Or.inl
    · have h' := single _ _ e hb
      rw [omegaParent_step] at h'
      exact Or.inr h'

theorem beyond (u v : N) (k a b d : TreeN) (h : near v k u) :
    ¬ near v k (S (S (S u a) b) d) := by
    rintro (he|he|he)
    · have hx : S (S (S (S u a) b) d) (omegaIncoming o v) = v := by
        rw [he,omegaStep_parent]
      rcases h with h|h|h
      · exact absurd (he.trans h.symm) (fun f => nomatch omega_no_forward_cycle o u [d,b,a] f)
      · exact absurd (hx.trans h.symm) (fun f => nomatch omega_no_forward_cycle o u [omegaIncoming o v,d,b,a] f)
      · have hy := (congrArg (fun q => S q k) hx).trans h.symm
        exact nomatch omega_no_forward_cycle o u [k,omegaIncoming o v,d,b,a] hy
    · rcases h with h|h|h
      · have hx := (congrArg P he).trans h.symm
        rw [omegaParent_step] at hx
        exact nomatch omega_no_forward_cycle o u [b,a] hx
      · exact nomatch omega_no_forward_cycle o u [d,b,a] (he.trans h.symm)
      · exact nomatch omega_no_forward_cycle o u [k,d,b,a] ((congrArg (fun q => S q k) he).trans h.symm)
    · have hx := congrArg P he
      rw [omegaParent_step,omegaParent_step] at hx
      rcases h with h|h|h
      · have hy := (congrArg P hx).trans h.symm
        rw [omegaParent_step] at hy
        exact omega_step_ne_self o u a hy
      · exact nomatch omega_no_forward_cycle o u [b,a] (hx.trans h.symm)
      · exact nomatch omega_no_forward_cycle o u [d,b,a] (he.trans h.symm)

variable (p : N)

def localised (x : V p) := ∃ v k m, r178FiniteSupported p (support v k m) x

theorem membership (e : E) (l : List E) : InL e l ∨ ¬InL e l := by
    cases h : memB e l with
    | true => exact Or.inl ((memB_iff e l).mp h)
    | false => exact Or.inr ((memB_false_iff e l).mp h)

theorem separated (x : V p) (h : localised p x) (u : N) (a b d f : TreeN) :
    C p x (u,a) * C p x (S (S (S u a) b) d,f) = 𝟘 := by
    obtain ⟨v,k,m,hm⟩ := h
    rcases membership (u,a) (support v k m) with h₀|h₀
    · rw [hm (S (S (S u a) b) d,f) (fun h₁ => beyond u v k a b d (bound _ _ _ _ h₀) (bound _ _ _ _ h₁)),mul_zero]
    · rw [hm _ h₀,zero_mul]

theorem flow (i : I) (x : V p) (h : Fixed p i x) (u : N) (a : TreeN) :
    C p x (u,a) = Sum (omegaSelectedChildIndices (TreeN.succ i.b))
      (fun b => C p x (S u a,b)) := by
    let y := omegaHaarCompletion_sectorStage p i x
    let t := omegaHaarStagePotential i.root i.b y
    have e (w : E) : C p x w = omegaRealEdgeDrop t w := by
      have hw : C p (omegaHaarCompletion_reminimize p i x) w = omegaRealEdgeDrop t w := by
        rw [r164EdgeCoord_drop,omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_edge]
        rfl
      exact (congrArg (fun z => C p z w) h.symm).trans hw
    have hk : omegaRealSelectedNodeKirchhoff t (S u a) (omegaSelectedChildIndices (TreeN.succ i.b)) :=
      omegaHaarRealLift_selectedKirchhoff i.b i.root _ _ _ _ _ _ y.val
    unfold omegaRealSelectedNodeKirchhoff at hk
    rw [omegaParent_step,omegaIncoming_step] at hk
    rw [e,hk]
    exact SComplex.sumRL_congr _ (fun b _ => (e _).symm)

theorem descend (i : I) (x : V p) (h : Fixed p i x) (u : N) (a : TreeN) (w : K)
    (hz : ∀ b, w * C p x (S u a,b) = 𝟘) : w * C p x (u,a) = 𝟘 := by
    rw [flow p i x h u a,← SComplex.sumRL_mul_left]
    exact SComplex.sumRL_eq_zero _ (fun b _ => hz b)

theorem pointwise (i : I) (x : V p) (h : Fixed p i x) (xs : TreeN → V p)
    (hs : ∀ j, localised p (xs j))
    (hl : ∀ e, ConvergesTo (fun j => C p (xs j) e) (C p x e)) : x = Z p := by
    apply r164EdgeCoord_ext p
    rintro ⟨u,a⟩
    rw [show C p (Z p) (u,a) = 𝟘 from omegaHaarCompletion_pair_zero_left p _]
    apply (omegaReal_square_eq_zero_iff _).mp
    apply descend p i x h
    intro b
    apply descend p i x h
    intro d
    apply descend p i x h
    intro f
    have he := TreeR.converges_mul (hl (u,a)) (hl (S (S (S u a) b) d,f))
    rw [show (fun j => C p (xs j) (u,a) * C p (xs j) (S (S (S u a) b) d,f)) =
        fun _ : TreeN => 𝟘 from funext (fun j => separated p _ (hs j) u a b d f)] at he
    exact TreeR.limit_unique he (omegaRealConverges_constant 𝟘)

theorem strong (i : I) (x : V p) (h : Fixed p i x) (xs : TreeN → V p)
    (hs : ∀ j, localised p (xs j)) (hl : OmegaHaarCompletionConverges p xs x) : x = Z p := by
    apply pointwise p i x h xs hs
    intro e
    simp only [r164EdgeCoord_drop]
    exact omegaPinnedRealStrongConverges_edgewise _ _ hl e

local notation "s" => TreeN.succ
local notation "W" => omegaSectorWords
local notation "L" => omegaWordLevelCount
local notation "R" => r73HaarSqDist
local notation "T" => omegaHaarCompletion_scale
local notation "G" => r174PlaneProjection
local notation "U" => omegaHaarNamedEnergyCompletion_pinned

def incoming (x : V p) (u : N) : K := C p x (P u,omegaIncoming o u)

theorem incoming_step (x : V p) (u : N) (a : TreeN) :
    incoming p x (S u a) = C p x (u,a) := by
    rw [incoming,omegaParent_step,omegaIncoming_step]

def flux (q n : TreeN) (x : V p) (u : N) :=
    Sum (W q n) (fun w => incoming p x (omegaSelectedWordNode o u w))

theorem flux_eq (i : I) (x : V p) (h : Fixed p i x) (u : N) (n : TreeN) :
    flux p (s (s i.b)) n x u = incoming p x u := by
    induction n with
    | nil =>
      unfold flux
      rw [omegaSectorWords,SComplex.sumRL_single,omegaSelectedWordNode_nil]
    | cons hd n ih =>
      cases hd
      refine Eq.trans ?_ ih
      unfold flux
      change Sum (W _ (s n)) _ = _
      rw [omegaRealSectorWords_succ_sum]
      apply SComplex.sumRL_congr
      intro w _
      let v := omegaSelectedWordNode o u w
      have hh := flow p i x h (P v) (omegaIncoming o v)
      rw [omegaStep_parent,omegaSelectedChildIndices,SComplex.sumRL_mapL] at hh
      simp only [omegaSelectedWordNode_cons,incoming_step]
      exact hh.symm

theorem flux_bound (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (x : V p) (u : N) :
    flux p q (s n) x u * flux p q (s n) x u ≤ TreeR.ofQ (L q (s n)) * B p x x := by
    let f := fun w : Word (Child q) => incoming p x (omegaSelectedWordNode o u w)
    have hc := r61C_sumRL_cauchySchwarz (fun _ => 𝟙) f (W q (s n))
    have ht : Sum (W q (s n)) (fun _ => (𝟙 : K)) = TreeR.ofQ (L q (s n)) := by
      rw [← TreeR.ofQ_one,SComplex.sumRL_ofQ,omegaSectorWords_sum,omegaWordLevelSum_const,mul_one]
    simp only [one_mul,ht] at hc
    refine TreeR.le_trans hc (TreeR.mul_le_mul_of_nonneg_left ?_ ?_)
    · exact TreeR.le_of_lt (by rw [← TreeR.ofQ_zero]; exact TreeR.ofQ_lt_ofQ (omegaCylinderLevelCount_pos q _ hq))
    · have h := (omegaHaarCompletion_energy_exact p x).1 _
        ⟨_,omegaSectorLevelEdges_nodup o u q n,rfl⟩
      rw [← omegaRealSectorIncomingSquares_succ,← omegaHaarCompletion_pair_self] at h
      simp only [f,incoming,r164EdgeCoord_drop]
      exact h

theorem count_ge_one (b n : TreeN) : (𝟙 : K) ≤ TreeR.ofQ (L (s b) n) := by
    rw [← TreeR.ofQ_one]
    apply TreeR.ofQ_le_ofQ
    have hu : (𝟙 : QStar) ≤ natCast (s b) := by
      rw [← TOField.natCast_one]
      exact TOField.natCast_le (TreeN.PathLE.succ_le _ _ (TreeN.zero_le b))
    induction n with
    | nil => exact TOField.le_refl _
    | cons _ n ih =>
      have hh := TOField.mul_le_mul_of_nonneg_left (TOField.natCast_nonneg (s b)) ih
      rw [mul_one] at hh
      exact TOField.le_trans hu hh

theorem flux_three (q : TreeN) (x : V p) (u : N) :
    flux p q (s (s (s o))) x u =
       Sum (Child.enum q) (fun b => Sum (Child.enum q) (fun d => Sum (Child.enum q)
          (fun f => C p x (S (S u b.idx) d.idx,f.idx)))) := by
    unfold flux
    rw [omegaRealSectorWords_succ_sum,omegaRealSectorWords_succ_sum,
        omegaRealSectorWords_succ_sum,show W q o = [[]] from rfl,SComplex.sumRL_single]
    simp only [omegaSelectedWordNode_cons,omegaSelectedWordNode_nil,incoming_step]

theorem gap (i : I) (x : V p) (h : Fixed p i x) (y : V p) (hy : localised p y) (e : E) :
    C p x e * C p x e ≤ TreeR.ofQ (L (s (s i.b)) (s (s (s o)))) * R p x y := by
    obtain ⟨v,k,m,hm⟩ := hy
    rcases e with ⟨u,a⟩
    rcases membership (u,a) (support v k m) with hn|hn
    · have he : flux p (s (s i.b)) (s (s (s o))) (D p x y) (S u a) = C p x (u,a) := by
        refine Eq.trans ?_ ((flux_eq p i x h (S u a) (s (s (s o)))).trans (incoming_step p x u a))
        rw [flux_three,flux_three]
        apply SComplex.sumRL_congr
        intro b _
        apply SComplex.sumRL_congr
        intro d _
        apply SComplex.sumRL_congr
        intro f _
        have hh := hm (S (S (S u a) b.idx) d.idx,f.idx)
          (fun h₁ => beyond u v k a b.idx d.idx (bound _ _ _ _ hn) (bound _ _ _ _ h₁))
        unfold r164EdgeCoord at hh ⊢
        rw [omegaHaarCompletion_pair_difference_left,hh,neg_zero,add_zero]
      have ht := flux_bound p (s (s i.b)) (s (s o)) (natCast_pos (TreeN.zero_lt_succ _)) (D p x y) (S u a)
      rw [he,omegaHaarCompletion_pair_self] at ht
      exact ht
    · have hc := r61C_haarPair_cauchySchwarz p (D p x y) (r163EdgeUnit p (u,a))
      have hh := hm _ hn
      unfold r164EdgeCoord at hh ⊢
      rw [r163EdgeUnit_pair_self,mul_one,omegaHaarCompletion_pair_difference_left,hh,neg_zero,add_zero] at hc
      have ht := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_pair_nonneg p (D p x y))
        (count_ge_one (s i.b) (s (s (s o))))
      rw [mul_one,mul_comm (B p (D p x y) (D p x y))] at ht
      unfold r73HaarSqDist
      rw [← omegaHaarCompletion_pair_self]
      exact TreeR.le_trans hc ht

theorem supported (v : N) (k : TreeN) (m : r173Marking k) (x : V p)
    (hx : r173MarkingMember p v k m x) : localised p x :=
    ⟨v,k,m,p3bb_marking_member_support p v k m x hx⟩

theorem scaled (x : V p) (hx : localised p x) (t : K) :
    localised p (T p t x) := by
    obtain ⟨v,k,m,hm⟩ := hx
    refine ⟨v,k,m,fun e he => ?_⟩
    rw [r164EdgeCoord,omegaHaarCompletion_pair_scale_left,show B p x (r163EdgeUnit p e) = 𝟘 from hm e he,mul_zero]

def plane (d g : V p) :=
    ∃ (v : N) (k : TreeN) (m : r173Marking k), r173MarkingMember p v k m d ∧ r173MarkingMember p v k m g

theorem projected (d g x : V p) (h : plane p d g) : localised p (G p d g x) := by
    obtain ⟨v,k,m,hd,hg⟩ := h
    exact ⟨v,k,m,p3bb_frame_support p _ _ _ (p3bb_marking_member_support p v k m _ hd)
      (p3bb_marking_member_support p v k m _ hg) _ _⟩

theorem proj_pair (x d g : V p) (h : r170OrthonormalFrame p d g) :
    B p x (G p d g x) = B p (G p d g x) (G p d g x) := by
    have hh : B p (D p x (G p d g x)) (G p d g x) = 𝟘 := r174Complement_frame p d g x h _ _
    rw [omegaHaarCompletion_pair_difference_left] at hh
    exact eq_of_add_neg_eq_zero hh

theorem sq (x y : V p) :
    R p x y = (B p x x + -B p x y) + -(B p x y + -B p y y) := by
    rw [r73HaarSqDist,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p y x]

theorem proj_gap (i : I) (x : V p) (hx : Fixed p i x) (d g : V p)
    (h : r170OrthonormalFrame p d g) (hm : plane p d g) (e : E) :
    C p x e * C p x e ≤ TreeR.ofQ (L (s (s i.b)) (s (s (s o)))) *
      (B p x x + -B p (G p d g x) (G p d g x)) := by
    have hh := gap p i x hx _ (projected p d g x hm) e
    rw [sq,proj_pair p x d g h,add_neg_cancel,neg_zero,add_zero] at hh
    exact hh

theorem no_alignment (i : I) (x : V p) (hx : Fixed p i x) (y : TreeN → V p)
    (hy : ∀ j, localised p (y j))
    (h₁ : ConvergesTo (fun j => B p x (y j)) (B p x x))
    (h₂ : ConvergesTo (fun j => B p (y j) (y j)) (B p x x)) : x = Z p := by
    have h₃ := TreeR.converges_add
      (TreeR.converges_add (omegaRealConverges_constant (B p x x)) (TreeR.converges_neg h₁))
      (TreeR.converges_neg (TreeR.converges_add h₁ (TreeR.converges_neg h₂)))
    rw [add_neg_cancel] at h₃
    apply strong p i x hx y hy
    apply (r73_haarConverges_iff_sqDist _ _ _).mpr
    intro k
    obtain ⟨n,hn⟩ := h₃ k
    refine ⟨n,fun j hj => ?_⟩
    rw [sq]
    have hle := (hn j hj).1
    rw [zero_add] at hle
    exact hle

theorem no_lossless (i : I) (x : V p) (hx : Fixed p i x) (d g : TreeN → V p)
    (h : ∀ j, r170OrthonormalFrame p (d j) (g j)) (hm : ∀ j, plane p (d j) (g j))
    (he : ConvergesTo (fun j => B p (G p (d j) (g j) x) (G p (d j) (g j) x)) (B p x x)) :
    x = Z p := by
    apply no_alignment p i x hx _ (fun j => projected p (d j) (g j) x (hm j)) _ he
    simp only [proj_pair p x _ _ (h _)]
    exact he

theorem scaled_proj_limit (i : I) (x : V p) (hx : Fixed p i x) (d g y : TreeN → V p)
    (hm : ∀ j, plane p (d j) (g j)) (w : TreeN → K)
    (hl : ∀ e, ConvergesTo (fun j => C p (T p (w j) (G p (d j) (g j) (y j))) e) (C p x e)) :
    x = Z p :=
    pointwise p i x hx _ (fun j => scaled p _ (projected p _ _ (y j) (hm j)) (w j)) hl

open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PhasePackets

variable (c : Ports) (b : TreeN) (t : K) (weak : Bool)

local notation "r" => (cl104A b * cl104A b)
local notation "J" => Joint p c b t weak

theorem joint_limit (ht : (𝟙+r)*t=𝟙) (x : V p) (hx : J x) (ys : TreeN → V p)
    (hs : ∀ j, localised p (ys j)) (hl : ∀ e, ConvergesTo (fun j => C p (ys j) e) (C p x e)) :
    x = Z p :=
    pointwise p (anchor c) x (joint_fixed p c b t ht weak _ hx) ys hs hl

theorem orbit_loss (ht : (𝟙+r)*t=𝟙) (first : Bool) (n : TreeN)
    (d g : TreeN → V p) (h : ∀ j, r170OrthonormalFrame p (d j) (g j)) (hm : ∀ j, plane p (d j) (g j)) :
    let x := MemoryLaw.evolve p c b t weak first n
    ¬ ConvergesTo (fun j => B p (G p (d j) (g j) x) (G p (d j) (g j) x)) 𝟙 := by
    intro x he
    have hu : B p x x = 𝟙 := MemoryLaw.unit p c b t ht weak first n
    have hz := no_lossless p _ x (cyclic_fixed p c b t ht weak first _ (evolve_cyclic p c b t weak first n))
      d g h hm (by rw [hu]; exact he)
    rw [hz,omegaHaarCompletion_pair_zero_left] at hu
    exact TreeR.zero_ne_one hu

theorem packet_limit (z : r173RotationCoord) (hz : r173RotationUnit z)
    (minus : Bool) (j n : TreeN) (y : TreeN → Space p)
    (hy : ∀ i, localised p (y i).1 ∧ localised p (y i).2) :
    let x := packet p c z (circular minus) j (s n)
    ¬ ((∀ e, ConvergesTo (fun i => C p (y i).1 e) (C p x.1 e)) ∧
       (∀ e, ConvergesTo (fun i => C p (y i).2 e) (C p x.2 e))) := by
    intro x hh
    obtain ⟨u,ht⟩ := MemoryLaw.normalizer o
    have hj : Joint p c o u false x.1 ∧ Joint p c o u false x.2 :=
        HelicityTest.joint_packet p c o u false ht z (circular minus) j (s n)
    have h₁ := joint_limit p c o u false ht _ hj.1 _ (fun i => (hy i).1) hh.1
    have h₂ := joint_limit p c o u false ht _ hj.2 _ (fun i => (hy i).2) hh.2
    have hm : 𝟘 < mass p x := by
      rw [show mass p x = _ from mass_packet p c z hz (circular minus) j (s n)]
      exact TreeR.mul_pos (positive_length n) (circular_pos minus)
    rw [mass,h₁,h₂,omegaHaarCompletion_pair_zero_left,add_zero] at hm
    exact TreeR.lt_irrefl _ hm

end CNNA.MarkGap
