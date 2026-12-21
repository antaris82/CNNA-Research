import Phase3_0255.CR20b40093MarkSpan

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps

namespace CNNA.OverlapRigidity

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => OmegaOrientedEdge o
local notation "P" => omegaParent o
local notation "S" => omegaStep o
local notation "C" => r164EdgeCoord
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "R" => r73HaarSqDist
local notation "U" => r163EdgeUnit
local notation "A" => r173MarkingA
local notation "W" => r173MarkingB
local notation "T" => omegaHaarCompletion_scale
local notation "F" => r169Frame
local notation "M" => r173MarkingMember
local notation "J" => r173Holonomy
local notation "L" => r164MarkedShellReciprocal
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (p v : N) (c : TreeN) (m n : r173Marking c)

theorem left_out (j : TreeN) : C p (A p v c m) (S v c,j) = 𝟘 := by
    refine r164ShellProjection_coord_out p _ (r164MarkedShell_nodup _ _ m.left_nodup) _ _ _ _ ?_
    rintro (he|he)
    · exact r161Parent_ne_child v c (congrArg Prod.fst he.symm)
    · obtain ⟨_,_,hd⟩ := inL_mapL_inv he
      exact omega_step_ne_self o v c (congrArg Prod.fst hd)

theorem right_out (j : TreeN) (h : ¬ InL j m.right) : C p (W p v c m) (S v c,j) = 𝟘 := by
    refine r164ShellProjection_coord_out p _ (r164MarkedShell_nodup _ _ m.right_nodup) _ _ _ _ ?_
    rintro (he|he)
    · exact omega_parent_ne_self o _ (congrArg Prod.fst he.symm)
    · obtain ⟨d,hd,he⟩ := inL_mapL_inv he
      have h₁ : j = d := congrArg Prod.snd he
      exact h (h₁.symm ▸ hd)

theorem cross (j : TreeN) (h : InL j m.right) (x y : K) :
    C p (F p (A p v c m) (W p v c m) x y) (S v c,j) = y * L m.right := by
    have hu := left_out p v c m j
    have hv : C p (W p v c m) (S v c,j) = L m.right :=
        r167MiddleShell_cross_coord p v c j _ m.right_nodup h
    unfold r164EdgeCoord at hu hv ⊢
    rw [r169Frame_pair_left,hu,hv,mul_zero,zero_add]

theorem missing (j : TreeN) (h : ¬ InL j m.right) (x : V p) (hx : M p v c m x) :
    C p x (S v c,j) = 𝟘 := by
    obtain ⟨a,b,rfl⟩ := hx
    have hu := left_out p v c m j
    have hv := right_out p v c m j h
    unfold r164EdgeCoord at hu hv ⊢
    rw [r169Frame_pair_left,hu,hv,mul_zero,mul_zero,zero_add]

theorem reciprocal (v : N) (l : List TreeN) : L l ≠ 𝟘 := by
    have h := r164MarkedShell_normalizes v l
    intro he
    rw [he,zero_mul] at h
    exact TreeR.zero_ne_one h

theorem meet (j : TreeN) (hj : InL j m.right) (hk : ¬ InL j n.right)
    (x : V p) (hx : M p v c m x) (hy : M p v c n x) : ∃ t, x = T p t (A p v c m) := by
    obtain ⟨a,b,rfl⟩ := hx
    have h := missing p v c n j hk _ hy
    rw [cross p v c m j hj,mul_comm] at h
    have hb := TreeR.eq_zero_of_mul_eq_zero_of_ne (reciprocal v m.right) h
    exact ⟨a,by rw [r169Frame,hb,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]⟩

theorem weight : B p (A p v c m) (A p v c m) ≠ 𝟘 := by
    have h := (r168Marked_diagonal_target p v c _ _ m.left_nodup m.right_nodup m.marked).1
    exact h.symm ▸ (r171MarkedWeight_ne_zero m.left m.left_pos)

theorem real_rotation (d g x : V p) (hf : r170OrthonormalFrame p d g)
    (hx : r171FrameMember p d g x) (hp : B p x x ≠ 𝟘) (q : r173RotationCoord) (t : K)
    (he : r173RotationAction p d g q x = T p t x) : q = (t,𝟘) := by
    obtain ⟨a,b,rfl⟩ := hx
    have hn : r173RotationNorm (a,b) ≠ 𝟘 := by
        intro he'
        apply hp
        rw [omegaHaarCompletion_pair_comm,r169Frame_pair_right,
            (r174Frame_coord p d g hf a b).1,(r174Frame_coord p d g hf a b).2]
        exact he'
    rw [r173RotationAction_coordinates _ _ _ _ hf] at he
    have hx := congrArg (fun w => B p w d) he
    have hy := congrArg (fun w => B p w g) he
    rw [(r174Frame_coord p d g hf _ _).1,omegaHaarCompletion_pair_scale_left,
        (r174Frame_coord p d g hf a b).1] at hx
    rw [(r174Frame_coord p d g hf _ _).2,omegaHaarCompletion_pair_scale_left,
        (r174Frame_coord p d g hf a b).2] at hy
    let r : r173RotationCoord := (q.1 + -t,q.2)
    have hprod : r173RotationMul r (a,b)=(𝟘,𝟘) := by
        apply Prod.ext
        · change (q.1 + -t)*a + -(q.2*b)=𝟘
          rw [right_distrib,neg_mul,add_assoc,add_comm (-(t*a)),← add_assoc,hx,add_neg_cancel]
        · change q.2*a+(q.1 + -t)*b=𝟘
          rw [right_distrib,neg_mul,← add_assoc,hy,add_neg_cancel]
    have h := r173Rotation_norm_mul r (a,b)
    rw [hprod,mul_comm] at h
    change (𝟘 : K)*𝟘+𝟘*𝟘=r173RotationNorm (a,b)*r173RotationNorm r at h
    rw [zero_mul,add_zero] at h
    obtain ⟨h₁,h₂⟩ := r174SquareSum_zero (q.1 + -t) q.2 (TreeR.eq_zero_of_mul_eq_zero_of_ne hn h.symm)
    exact Prod.ext (CRing.eq_of_add_neg_eq_zero h₁) h₂

theorem rotate_scalar (g d x : V p) (hf : r170OrthonormalFrame p d g)
    (hx : r171FrameMember p d g x) (t : K) :
    r173RotationAction p d g (t,𝟘) x = T p t x := by
    obtain ⟨a,b,rfl⟩ := hx
    rw [r173RotationAction_coordinates _ _ _ _ hf]
    dsimp only
    rw [zero_mul,zero_mul,neg_zero,add_zero,zero_add,r169Frame,r169Frame,
        omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]

def scalar (H : V p → V p) (t : K) :=
    t*t=𝟙 ∧ ∀ x, M p v c m x → H x = T p t x

theorem on_plane (H : V p → V p) (h : J p v c m H) (t : K)
    (ht : H (A p v c m) = T p t (A p v c m)) : scalar p v c m H t := by
    obtain ⟨d,g,hf,hm,hu⟩ := r176Marked_holonomy_rotation p v c m
    obtain ⟨q,hq,hw⟩ := hu H h
    have hr (x : V p) (hx : M p v c m x) : H x = r173RotationAction p d g q x := by
        obtain ⟨a,b,rfl⟩ := (hm x).mpr hx
        exact hw a b
    have ha := r173MarkingA_mem p v c m
    rw [hr _ ha] at ht
    have he := real_rotation p d g _ hf ((hm _).mpr ha) (weight p v c m) q t ht
    subst q
    change t*t+(𝟘 : K)*𝟘=𝟙 at hq
    rw [zero_mul,add_zero] at hq
    exact ⟨hq, fun x hx => (hr _ hx).trans (rotate_scalar p g d x hf ((hm x).mpr hx) t)⟩

theorem overlap (H : V p → V p) (h : J p v c m H) (hleft : m.left = n.left)
    (hn : ∀ x, M p v c n x → M p v c n (H x)) (j : TreeN) (hj : InL j m.right)
    (hk : ¬ InL j n.right) : ∃ t, scalar p v c m H t := by
    have he : A p v c m = A p v c n := by rw [r173MarkingA,r173MarkingA,hleft]
    have h₁ := r173Holonomy_member p v c m H h _ (r173MarkingA_mem p v c m)
    have h₂ := hn (A p v c m) (by rw [he]; exact r173MarkingA_mem p v c n)
    obtain ⟨t,ht⟩ := meet p v c m n j hj hk _ h₁ h₂
    exact ⟨t,on_plane p v c m H h t ht⟩

theorem witness (l : List TreeN) (hl : TreeN.PathLT o (countL l)) : ∃ j, InL j l := by
    cases l with
    | nil => exact False.elim (TreeN.lt_irrefl _ hl)
    | cons j _ => exact ⟨j,Or.inl rfl⟩

def replaceRight (j : TreeN) : r173Marking c :=
    ⟨m.left,[j],m.left_nodup,⟨(fun h => nomatch h),True.intro⟩,m.marked,m.left_pos,TreeN.lt_succ_self o⟩

theorem all_right (H : V p → V p) (h : ∀ n : r173Marking c, m.left=n.left → J p v c n H) :
    ∃ t, t*t = 𝟙 ∧ ∀ n : r173Marking c, m.left=n.left → ∀ x, M p v c n x → H x = T p t x := by
    obtain ⟨j,hj⟩ := witness m.right m.right_pos
    let r := replaceRight c m (s j)
    have hk : ¬ InL j r.right := by
        rintro (he|he)
        · exact TreeN.ne_of_lt (TreeN.lt_succ_self j) he
        · exact nomatch he
    obtain ⟨t,h₁,h₂⟩ := overlap p v c m r H (h m rfl) rfl
        (r173Holonomy_member p v c r H (h r rfl)) j hj hk
    refine ⟨t,h₁,fun w hw => ?_⟩
    have ht := h₂ _ (r173MarkingA_mem p v c m)
    have he : A p v c m = A p v c w := by rw [r173MarkingA,r173MarkingA,hw]
    rw [he] at ht
    exact (on_plane p v c w H (h w hw) t ht).2

theorem dichotomy (t : K) (h : t*t=𝟙) : t = 𝟙 ∨ t = -𝟙 := by
    have hh : (t + -𝟙)*(t + 𝟙) = 𝟘 := by
        rw [left_distrib,right_distrib,neg_mul,one_mul,mul_one,h,add_add_add_comm,
            add_assoc,← add_assoc t,add_neg_cancel,zero_add,add_neg_cancel]
    rcases TreeR.apart_of_mul_eq_one h with ht|ht
    · have h₁ : t + -𝟙 ≠ 𝟘 := by
        intro hz
        have h₂ := CRing.eq_of_add_neg_eq_zero hz
        rw [h₂] at ht
        exact TreeR.lt_irrefl _ (TreeR.lt_trans ht TreeR.zero_lt_one)
      have h₂ := TreeR.eq_zero_of_mul_eq_zero_of_ne h₁ hh
      exact Or.inr (CRing.eq_of_add_neg_eq_zero (by rw [neg_neg,h₂]))
    · have h₁ : t + 𝟙 ≠ 𝟘 := by
        intro hz
        have h₂ := TreeR.add_le_add (TreeR.le_of_lt ht) (TreeR.le_refl (𝟙 : K))
        rw [zero_add,hz] at h₂
        exact TreeR.zero_ne_one (TreeR.le_antisymm (TreeR.le_of_lt TreeR.zero_lt_one) h₂)
      rw [mul_comm] at hh
      exact Or.inl (CRing.eq_of_add_neg_eq_zero (TreeR.eq_zero_of_mul_eq_zero_of_ne h₁ hh))

local notation "G" => MarkSpan.mark

def simultaneous (H : V p → V p) := ∀ (u : N) (d k : TreeN), J p u d (G d k) H

def preserves (H : V p → V p) := ∀ x y, B p (H x) (H y) = B p x y

theorem standard (H : V p → V p) (h : simultaneous p H) :
    ∃ t, t*t = 𝟙 ∧ ∀ k x, M p v c (G c k) x → H x = T p t x := by
    have hj : InL (s o) (G c (s o)).right :=
        (omegaSelectedChildIndices_mem_iff (s o) (s o)).mpr (TreeN.lt_succ_self _)
    have hk : ¬ InL (s o) (G c o).right := fun hi =>
        TreeN.lt_irrefl _ ((omegaSelectedChildIndices_mem_iff o (s o)).mp hi)
    obtain ⟨t,h₁,h₂⟩ := overlap p v c (G c (s o)) (G c o) H (h v c (s o)) rfl
        (r173Holonomy_member p v c _ H (h v c o)) (s o) hj hk
    have ht := h₂ _ (r173MarkingA_mem p v c (G c (s o)))
    exact ⟨t,h₁, fun k => (on_plane p v c (G c k) H (h v c k) t ht).2⟩

theorem continuous (H : V p → V p) (h : preserves p H) (xs : TreeN → V p) (x : V p)
    (hx : OmegaHaarCompletionConverges p xs x) :
    OmegaHaarCompletionConverges p (fun n => H (xs n)) (H x) := by
    intro k
    obtain ⟨j,hj⟩ := MarkSpan.radius p xs x hx k
    refine ⟨j,fun n hn => MarkSpan.finite_test p _ _ k ?_⟩
    have h₁ := (hj n hn).1
    rw [zero_add] at h₁
    rw [MarkGap.sq,h,h,h,← MarkGap.sq]
    exact h₁

def eigen (H : V p → V p) (e : E) (t : K) := H (U p e) = T p t (U p e)

theorem edge (H : V p → V p) (h : simultaneous p H) (hp : preserves p H) :
    ∃ t, t*t = 𝟙 ∧ eigen p H (v,c) t ∧ ∀ k, H (W p v c (G c k)) = T p t (W p v c (G c k)) := by
    obtain ⟨t,ht,hu⟩ := standard p v c H h
    let f := fun k => W p v c (G c k)
    have hw (k : TreeN) : H (f k) = T p t (f k) :=
        hu k _ ⟨𝟘,𝟙,(r169Frame_second p _ _).symm⟩
    have hs := continuous p H hp f _ (MarkSpan.edge_limit p v c)
    rw [funext hw] at hs
    exact ⟨t,ht,omegaHaarCompletion_limit_unique p _ _ _ hs
      (MarkSpan.scaled_limit p f _ (MarkSpan.edge_limit p v c) t),hw⟩

theorem edge_unique (H : V p → V p) (e : E) (a b : K) (ha : eigen p H e a)
    (hb : eigen p H e b) : a = b := by
    have h := congrArg (fun x => B p x (U p e)) (ha.symm.trans hb)
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
        r163EdgeUnit_pair_self,mul_one,mul_one] at h
    exact h

theorem adjacent (H : V p → V p) (h : simultaneous p H) (hp : preserves p H)
    (j : TreeN) (a b : K) (ha : eigen p H (v,c) a) (hb : eigen p H (S v c,j) b) : a = b := by
    obtain ⟨t,ht,he,hw⟩ := edge p v c H h hp
    have ha' := edge_unique p H _ a t ha he
    subst a
    have hj : InL j (G c j).right := (omegaSelectedChildIndices_mem_iff _ _).mpr (TreeN.lt_succ_self _)
    have hc : B p (W p v c (G c j)) (U p (S v c,j)) = L (G c j).right :=
        r167MiddleShell_cross_coord p v c _ _ (G c j).right_nodup hj
    have h₁ := hp (W p v c (G c j)) (U p (S v c,j))
    unfold eigen at hb
    rw [hw,hb,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        hc,← mul_assoc,mul_comm (t*b)] at h₁
    have h₂ : t*b = 𝟙 := TreeR.mul_left_cancel_of_ne (reciprocal v _) (h₁.trans (mul_one _).symm)
    exact TreeR.mul_left_cancel_of_apart (TreeR.apart_of_mul_eq_one ht) (ht.trans h₂.symm)

def incoming (u : N) : E := (P u,omegaIncoming o u)

theorem propagate (H : V p → V p) (h : simultaneous p H) (hp : preserves p H)
    (u w : N) (hr : OmegaReach o u w) (a b : K) :
    eigen p H (incoming u) a → eigen p H (incoming w) b → a = b := by
    induction hr generalizing a b with
    | refl => exact edge_unique p H _ a b
    | forward u d =>
        intro ha hb
        unfold incoming at ha hb
        rw [omegaChildStar_parentEdge] at hb
        have h₁ := adjacent p (P u) (omegaIncoming o u) H h hp d a b ha
        rw [omegaStep_parent] at h₁
        exact h₁ hb
    | reverse _ ih => exact fun ha hb => (ih b a hb ha).symm
    | @trans x y z _ _ ih₁ ih₂ =>
        intro ha hb
        obtain ⟨t,_,he,_⟩ := edge p (P y) (omegaIncoming o y) H h hp
        exact (ih₁ a t ha he).trans (ih₂ t b he hb)

theorem global_scalar (H : V p → V p) (h : simultaneous p H) (hp : preserves p H) :
    ∃ t, t*t = 𝟙 ∧ ∀ x, H x = T p t x := by
    obtain ⟨a,ha,he,_⟩ := edge p (P p) (omegaIncoming o p) H h hp
    refine ⟨a,ha,fun x => ?_⟩
    apply r164EdgeCoord_ext p
    rintro ⟨v,c⟩
    obtain ⟨b,_,hb,_⟩ := edge p v c H h hp
    have hu := propagate p H h hp p (S v c) (omega_primitive_connected _ _) a b he
    unfold incoming at hu
    rw [omegaChildStar_parentEdge] at hu
    have hab := hu hb
    subst b
    have hc := hp x (U p (v,c))
    unfold eigen at hb
    rw [hb,omegaHaarCompletion_pair_scale_right] at hc
    unfold r164EdgeCoord
    rw [omegaHaarCompletion_pair_scale_left,← hc,← mul_assoc,ha,one_mul]

theorem rigidity (H : V p → V p) (h : simultaneous p H) (hp : preserves p H) :
    H = id ∨ H = omegaHaarCompletion_neg p := by
    obtain ⟨t,ht,hu⟩ := global_scalar p H h hp
    rcases dichotomy t ht with rfl|rfl
    · exact Or.inl (funext fun x => (hu x).trans (omegaHaarCompletion_scale_one p x))
    · right
      funext x
      rw [hu]
      apply omegaHaarCompletion_pair_ext
      intro y
      rw [omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,omegaHaarCompletion_pair_neg_right]

end CNNA.OverlapRigidity
