import Phase3_0254.CR53d36368MovingSupport

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.MemoryGeometry CNNA.MemoryLaw

open CNNA.MovingSupport
namespace CNNA.ContactSupport

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "C" => OmegaHaarCompletionConverges
local notation "Idx" => OmegaHaarAnchorIndex
local notation "Mark" => r173Marking
local notation "Mem" => r173MarkingMember
local notation "Edges" => List (OmegaOrientedEdge o)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable (p : N) (a : Idx)

inductive Walk : V p → V p → Prop where
    | stay (x : V p) : Walk x x
    | outlet (f : FFLateralSite) (k : Child (r248Arity f.arity)) (b : TreeN) (x : V p)
        (ha : a = ⟨f.node,f.arity⟩) (hk : k.idx ≠ f.out.idx) : Walk x (ewBridgeOutletStep p f k b x)
    | leakStep (c : Ports) (b : TreeN) (x : V p) (ha : a = anchor c) : Walk x (leak p c b x)
    | turn (c : Ports) (b : TreeN) (t : K) (x : V p) (ha : a = anchor c)
        (ht : (𝟙+cl104A b * cl104A b)*t=𝟙) : Walk x (MemoryGeometry.flip p c b t x)
    | back {x y : V p} (h : Walk x y) : Walk y x
    | compose {x y z : V p} (h₁ : Walk x y) (h₂ : Walk y z) : Walk x z

def Trace (x y : V p) : Prop := B p y y = B p x x ∧ ∀ z, B p y (rest p a z) = B p x (rest p a z)

theorem trace_step (x : V p) (f : V p → V p) (hp : ∀ x y, B p (f x) (f y) = B p x y)
    (ho : ∀ z, f (rest p a z)=rest p a z) : Trace p a x (f x) :=
    ⟨hp x x, fun z => (congrArg (B p (f x)) (ho z).symm).trans (hp x _)⟩

theorem walk_trace {x y : V p} (hw : Walk p a x y) : Trace p a x y := by
    induction hw with
    | stay x => exact ⟨rfl,fun _ => rfl⟩
    | outlet f k b x ha hk =>
      rw [ha]
      exact trace_step p _ x _ (cl104_step_pair p f k hk b) (off_step p f k b)
    | leakStep c b x ha =>
      rw [ha]
      exact trace_step p _ x (leak p c b) (fun u v => ff_outlet_rank_pair p 𝟙 _ u v (leak_norm p c b))
        (fun z => ff_outlet_rank_pass p 𝟙 _ _ ((fixed_iff p (anchor c) _).mp (leak_fixed p c b) z))
    | turn c b t x ha ht =>
      rw [ha]
      exact trace_step p _ x (MemoryGeometry.flip p c b t)
        (fun u v => ff_outlet_rank_pair p t _ u v (flip_norm p c b t ht))
        (fun z => ff_outlet_rank_pass p t _ _ ((fixed_iff p (anchor c) _).mp (flip_fixed p c b) z))
    | back _ ih => exact ⟨ih.1.symm,fun z => (ih.2 z).symm⟩
    | compose _ _ ih₁ ih₂ => exact ⟨ih₂.1.trans ih₁.1,fun z => (ih₂.2 z).trans (ih₁.2 z)⟩

theorem walk_difference {x y : V p} (hw : Walk p a x y) : Fixed p a (D p y x) := by
    apply (fixed_iff p a _).mpr
    intro z
    rw [omegaHaarCompletion_pair_difference_left,(walk_trace p a hw).2 z,add_neg_cancel]

theorem finite_rigid {x y : V p} (hw : Walk p a x y) (hd : FiniteChange p x y) : y = x := by
    obtain ⟨e,he⟩ := hd
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp
      (r178Sector_finite_fixed_zero p a e _ he (walk_difference p a hw))

theorem marked_rigid {x y : V p} (hw : Walk p a x y)
    (v w : N) (k l : TreeN) (m : Mark k) (n : Mark l)
    (hx : Mem p v k m x) (hy : Mem p w l n y) : y = x :=
    finite_rigid p a hw ⟨_,finite_difference p _ _ _ _
      (p3bb_marking_member_support p w l n _ hy) (p3bb_marking_member_support p v k m _ hx)⟩

theorem walk_inv (f : FFLateralSite) (k : Child (r248Arity f.arity)) (hk : k.idx ≠ f.out.idx)
    (b : TreeN) (x : V p) : Walk p ⟨f.node,f.arity⟩ x (ewBridgeOutletInv p f k b x) := by
    have hh : Walk p ⟨f.node,f.arity⟩ _ _ := Walk.outlet f k b (ewBridgeOutletInv p f k b x) rfl hk
    rw [cl104_step_inv p f k hk] at hh
    exact .back hh

variable (c : Ports) (b : TreeN) (t : K)
local notation "Q" => anchor c
local notation "r" => (cl104A b * cl104A b)

theorem walk_run (x : V p) : Walk p Q x (run p c b x) :=
    .compose (.outlet c.g.first c.k b x rfl c.ko) (.outlet c.g.second c.k b _ rfl c.lo)

theorem walk_reverse (x : V p) : Walk p Q x (run p (swap c) b x) :=
    .compose (.outlet c.g.second c.k b x rfl c.lo) (.outlet c.g.first c.k b _ rfl c.ko)

theorem walk_select (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p) :
    Walk p Q x (MemoryLaw.select p c b t weak x) := by
    cases weak
    · exact .stay x
    · exact .turn c b t x rfl ht

theorem walk_forward (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p) :
    Walk p Q x (MemoryLaw.drive p c b t weak x) :=
    .compose (walk_run p c b x) (.compose (.leakStep c b _ rfl) (walk_select p c b t ht weak _))

theorem walk_backward (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p) :
    Walk p Q x (MemoryLaw.inverse p c b t weak x) :=
    .compose (walk_select p c b t ht weak x) (.compose (.leakStep c b _ rfl)
        (.compose (walk_inv p c.g.second c.k c.lo b _) (walk_inv p c.g.first c.k c.ko b _)))

theorem walk_moves_iff {x y : V p} (hw : Walk p a x y) : Moves p x y ↔ y = x := by
    constructor
    · exact fun hm => finite_rigid p a hw (moves_finite p hm)
    · intro he
      rw [he]
      exact .stay x

theorem compressed {x y : V p} (hw : Walk p a x y)
    (v w : N) (k l : TreeN) (m : Mark k) (n : Mark l) (hx : Mem p v k m x)
    (L T : V p) (hf : r170OrthonormalFrame p L T) (hl : Mem p w l n L) (hr : Mem p w l n T) :
    let z := r174PlaneProjection p L T y
    B p z z = B p x x → y = x ∧ z = x := by
    intro z he
    have hz : y = z := projection_exact p L T y hf (he.trans (walk_trace p a hw).1.symm)
    have hs := p3bb_frame_support p _ L T (p3bb_marking_member_support p w l n L hl)
      (p3bb_marking_member_support p w l n T hr) (B p y L) (B p y T)
    change r178FiniteSupported p _ z at hs
    rw [← hz] at hs
    have heq := finite_rigid p a hw ⟨_,finite_difference p y x _ _ hs
      (p3bb_marking_member_support p v k m x hx)⟩
    exact ⟨heq,hz.symm.trans heq⟩

theorem stationary (x : TreeN → V p) (hs : ∀ i, ∃ d : Idx, Walk p d (x i) (x (s i)))
    (hm : ∀ i, ∃ v k, ∃ m : Mark k, Mem p v k m (x i)) (j : TreeN) : x j = x o := by
    induction j with
    | nil => rfl
    | cons hd i ih =>
      cases hd
      obtain ⟨d,hw⟩ := hs i
      obtain ⟨v,k,m,hx⟩ := hm i
      obtain ⟨w,l,n,hy⟩ := hm (s i)
      exact (marked_rigid p d hw v w k l m n hx hy).trans ih

theorem contact_loop (v : N) (k : TreeN) (m : Mark k) (H : R165Endo p)
    (hH : r173Holonomy p v k m H) (x : V p) (hx : Mem p v k m x) :
    Walk p a x (H x) ↔ H x = x := by
    constructor
    · exact fun hw => marked_rigid p a hw v v k k m m hx (r173Holonomy_member p v k m H hH x hx)
    · intro he
      rw [he]
      exact .stay x

theorem translate (x y z : V p) : D p (D p y x) (D p z x) = D p y z := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
    rw [add_add_add_comm,neg_add_cancel,add_zero]

theorem limit_difference (x y : V p) (f : TreeN → V p)
    (hw : ∀ i, Walk p a x (f i)) (hf : C p f y) : Fixed p a (D p y x) := by
    apply fixed_limit p a (fun i => D p (f i) x) _ (fun i => walk_difference p a (hw i))
    apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro j
    obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hf j
    refine ⟨i,fun n hn => ?_⟩
    unfold r73HaarSqDist
    rw [translate]
    exact hi n hn

theorem limit_rigid (x y : V p) (f : TreeN → V p) (hw : ∀ i, Walk p a x (f i))
    (hf : C p f y) (hd : FiniteChange p x y) : y = x := by
    obtain ⟨e,he⟩ := hd
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp
      (r178Sector_finite_fixed_zero p a e _ he (limit_difference p a x y f hw hf))

theorem limit_loop (v : N) (k : TreeN) (m : Mark k) (H : R165Endo p)
    (hH : r173Holonomy p v k m H) (x : V p) (hx : Mem p v k m x) (f : TreeN → V p)
    (hw : ∀ i, Walk p a x (f i)) (hf : C p f (H x)) : H x = x :=
    limit_rigid p a x (H x) f hw hf ⟨_,finite_difference p _ _ _ _
      (p3bb_marking_member_support p v k m _ (r173Holonomy_member p v k m H hH x hx))
      (p3bb_marking_member_support p v k m _ hx)⟩

end CNNA.ContactSupport
