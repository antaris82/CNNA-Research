import Phase3_0256.CR91d2748cOverlapRigidity

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.OverlapRigidity

namespace CNNA.InvariantPlanes

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => OmegaOrientedEdge o
local notation "P" => omegaParent o
local notation "S" => omegaStep o
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "U" => r163EdgeUnit
local notation "W" => r173MarkingB
local notation "T" => omegaHaarCompletion_scale
local notation "M" => r173MarkingMember
local notation "L" => r164MarkedShellReciprocal
local notation "G" => MarkSpan.mark
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (p v : N) (c : TreeN)

def extra (k : TreeN) : r173Marking c :=
    ⟨[c,s c],(G c k).right,
      ⟨(by rintro (he|he); exact TreeN.ne_of_lt (TreeN.lt_succ_self c) he; exact nomatch he),
        ⟨(fun h => nomatch h),True.intro⟩⟩,
      (G c k).right_nodup,Or.inl rfl,TreeN.zero_lt_succ _,(G c k).right_pos⟩

def strips (H : V p → V p) :=
    ∀ (u : N) (d k : TreeN), M p u d (G d k) (H (W p u d (G d k))) ∧
        M p u d (extra d k) (H (W p u d (G d k)))

def invariant (H : V p → V p) :=
    ∀ (u : N) (d : TreeN) (m : r173Marking d) (x : V p), M p u d m x → M p u d m (H x)

theorem restrict (H : V p → V p) (h : invariant p H) : strips p H := by
    intro u d k
    exact ⟨h u d (G d k) _ ⟨𝟘,𝟙,(r169Frame_second p _ _).symm⟩,
           h u d (extra d k) _ ⟨𝟘,𝟙,(r169Frame_second p _ _).symm⟩⟩

theorem on_mode (H : V p → V p) (h : strips p H) (k : TreeN) :
    ∃ t, H (W p v c (G c k)) = T p t (W p v c (G c k)) := by
    let m := G c k
    let n := extra c k
    have hs : ∀ i, InL i m.left → InL i n.left := by
        rintro i (he|he)
        · exact Or.inl he
        · exact nomatch he
    have hi := r171MarkedLeft_intersection p v c _ _ _ m.left_nodup m.right_nodup
      n.left_nodup m.marked hs (TreeN.ne_of_lt (TreeN.lt_succ_self (s o))) m.left_pos
      m.right_pos n.left_pos (H (W p v c m))
    apply hi.mp
    exact ⟨(r173FrameMember_residual p _ _ _ _).mp (h v c k).1,
           (r173FrameMember_residual p _ _ _ _).mp (h v c k).2⟩

theorem nested (k : TreeN) :
    B p (W p v c (G c o)) (W p v c (G c k)) ≠ 𝟘 := by
    have hs : ∀ j, InL j (G c o).right → InL j (G c k).right := by
        intro j hj
        have h₀ := (omegaSelectedChildIndices_mem_iff o j).mp hj
        exact (omegaSelectedChildIndices_mem_iff k j).mpr
          (TreeN.lt_of_lt_of_le h₀ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le k)))
    have hh := r169MarkedShell_nestedMode_pair p (S v c) _ _ (G c o).right_nodup
        (G c k).right_nodup hs (v,c) (r167MarkedShell_incoming_mem _ _ _)
    exact hh.symm ▸ (r171MarkedWeight_ne_zero _ (G c o).right_pos)

theorem family (H : V p → V p) (h : strips p H) (hp : preserves p H) :
    ∃ t, t*t = 𝟙 ∧ ∀ k, H (W p v c (G c k)) = T p t (W p v c (G c k)) := by
    obtain ⟨t,ht⟩ := on_mode p v c H h o
    have hs (k : TreeN) (b : K) (hb : H (W p v c (G c k)) = T p b (W p v c (G c k))) : t*b=𝟙 := by
        have h₁ := hp (W p v c (G c o)) (W p v c (G c k))
        rw [ht,hb,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
            ← mul_assoc,mul_comm (t*b)] at h₁
        exact TreeR.mul_left_cancel_of_ne (nested p v c k) (h₁.trans (mul_one _).symm)
    have hu := hs o t ht
    refine ⟨t,hu,fun k => ?_⟩
    obtain ⟨b,hb⟩ := on_mode p v c H h k
    rw [hb,TreeR.mul_left_cancel_of_apart (TreeR.apart_of_mul_eq_one hu) ((hs k b hb).trans hu.symm)]

theorem edge (H : V p → V p) (h : strips p H) (hp : preserves p H) :
    ∃ t, t*t = 𝟙 ∧ eigen p H (v,c) t ∧ ∀ k, H (W p v c (G c k)) = T p t (W p v c (G c k)) := by
    obtain ⟨t,ht,hu⟩ := family p v c H h hp
    let f := fun k => W p v c (G c k)
    have hw (k : TreeN) : H (f k) = T p t (f k) :=
        hu k
    have hs := continuous p H hp f _ (MarkSpan.edge_limit p v c)
    rw [funext hw] at hs
    exact ⟨t,ht,omegaHaarCompletion_limit_unique p _ _ _ hs
      (MarkSpan.scaled_limit p f _ (MarkSpan.edge_limit p v c) t),hw⟩

theorem adjacent (H : V p → V p) (h : strips p H) (hp : preserves p H)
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


theorem propagate (H : V p → V p) (h : strips p H) (hp : preserves p H)
    (u w : N) (hr : OmegaReach o u w) (a b : K) :
    eigen p H (OverlapRigidity.incoming u) a → eigen p H (OverlapRigidity.incoming w) b → a = b := by
    induction hr generalizing a b with
    | refl => exact edge_unique p H _ a b
    | forward u d =>
        intro ha hb
        unfold OverlapRigidity.incoming at ha hb
        rw [omegaChildStar_parentEdge] at hb
        have h₁ := adjacent p (P u) (omegaIncoming o u) H h hp d a b ha
        rw [omegaStep_parent] at h₁
        exact h₁ hb
    | reverse _ ih => exact fun ha hb => (ih b a hb ha).symm
    | @trans x y z _ _ ih₁ ih₂ =>
        intro ha hb
        obtain ⟨t,_,he,_⟩ := edge p (P y) (omegaIncoming o y) H h hp
        exact (ih₁ a t ha he).trans (ih₂ t b he hb)

theorem global_scalar (H : V p → V p) (h : strips p H) (hp : preserves p H) :
    ∃ t, t*t = 𝟙 ∧ ∀ x, H x = T p t x := by
    obtain ⟨a,ha,he,_⟩ := edge p (P p) (omegaIncoming o p) H h hp
    refine ⟨a,ha,fun x => ?_⟩
    apply r164EdgeCoord_ext p
    rintro ⟨v,c⟩
    obtain ⟨b,_,hb,_⟩ := edge p v c H h hp
    have hu := propagate p H h hp p (S v c) (omega_primitive_connected _ _) a b he
    unfold OverlapRigidity.incoming at hu
    rw [omegaChildStar_parentEdge] at hu
    have hab := hu hb
    subst b
    have hc := hp x (U p (v,c))
    unfold eigen at hb
    rw [hb,omegaHaarCompletion_pair_scale_right] at hc
    unfold r164EdgeCoord
    rw [omegaHaarCompletion_pair_scale_left,← hc,← mul_assoc,ha,one_mul]

theorem rigidity (H : V p → V p) (h : strips p H) (hp : preserves p H) :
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

theorem invariant_rigidity (H : V p → V p) (h : invariant p H) (hp : preserves p H) :
    H = id ∨ H = omegaHaarCompletion_neg p :=
    rigidity p H (restrict p H h) hp

theorem scalar_invariant (a : K) : invariant p (T p a) := by
    rintro u d m x ⟨i,j,rfl⟩
    exact ⟨a*i,a*j,by rw [r169Frame,r169Frame,omegaHaarCompletion_scale_add,
      omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]⟩

theorem scalar_preserves (a : K) (ha : a*a=𝟙) : preserves p (T p a) := by
    intro x y
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        ← mul_assoc,ha,one_mul]

open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PortHolonomy CNNA.OrbitShift

variable (d : Ports) (b : TreeN) (t : K) (weak : Bool)

local notation "R" => Acts p d b t weak
local notation "X" => translate p d b t weak
local notation "Y" => MemoryLaw.inverse p d b t weak
local notation "r" => (cl104A b * cl104A b)

def extendsActs (q : r173RotationCoord) (H : V p → V p) :=
    ∀ x y, R q x y → H x = y

theorem phase_test (ht : (𝟙+r)*t=𝟙) (H : V p → V p) (h : strips p H)
    (hp : preserves p H) (q : r173RotationCoord)
    (he : H (X o o r173RotationOne) = X o o q) :
    q.2=𝟘 ∧ q.1*q.1=𝟙 ∧ H=T p q.1 := by
    obtain ⟨a,ha,hu⟩ := global_scalar p H h hp
    rw [hu] at he
    have hc (w : r173RotationCoord) :=
        congrArg (fun x => B p x (X o o w)) he
    have h₁ := hc r173RotationOne
    have h₂ := hc (𝟘,𝟙)
    rw [omegaHaarCompletion_pair_scale_left,wandering p d b t weak ht,wandering p d b t weak ht,
        ite_eq_left rfl,ite_eq_left rfl] at h₁ h₂
    simp only [r173RotationOne,mul_one,mul_zero,add_zero,zero_add] at h₁ h₂
    subst a
    exact ⟨h₂.symm,ha,funext hu⟩

theorem translated_real (ht : (𝟙+r)*t=𝟙) (a : K) (i j : TreeN) (w : r173RotationCoord) :
    T p a (X i j w) = X i j (r173RotationMul (a,𝟘) w) := by
    induction j using TreeN.induction with
    | h0 =>
        change T p a (PairedRadiation.write p d i w) = PairedRadiation.write p d i _
        simp only [PairedRadiation.write,r173RotationMul,zero_mul,zero_add,neg_zero,add_zero,
            omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul]
    | hs j ih =>
        change T p a (Y (X i j w)) = Y (X i j (r173RotationMul (a,𝟘) w))
        rw [← backwards_scale p d b t weak ht,ih]

theorem real_extension (ht : (𝟙+r)*t=𝟙) (a : K) :
    extendsActs p d b t weak (a,𝟘) (T p a) := by
    intro x y h
    induction h with
    | zero => exact omegaHaarCompletion_scale_zeroVector p a
    | mode i j w => exact translated_real p d b t weak ht a i j w
    | add _ _ h₁ h₂ => rw [omegaHaarCompletion_scale_add,h₁,h₂]
    | scale z _ ih => rw [← ih,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm a z]

theorem extension_iff (ht : (𝟙+r)*t=𝟙) (q : r173RotationCoord) :
    (∃ H, preserves p H ∧ invariant p H ∧ extendsActs p d b t weak q H) ↔
      q.2 = 𝟘 ∧ q.1*q.1=𝟙 := by
    constructor
    · rintro ⟨H,hp,h,he⟩
      have hh := he _ _ (.mode o o r173RotationOne)
      rw [r173Rotation_mul_one] at hh
      obtain ⟨h₁,h₂,_⟩ := phase_test p d b t weak ht H (restrict p H h) hp q hh
      exact ⟨h₁,h₂⟩
    · rintro ⟨h₁,h₂⟩
      refine ⟨T p q.1,scalar_preserves p q.1 h₂,scalar_invariant p q.1,?_⟩
      have hr := real_extension p d b t weak ht q.1
      rw [← h₁] at hr
      exact hr

end CNNA.InvariantPlanes
