import Phase3_0253.CR5901637bMemoryIdentification
import Phase3_0052.CarrierTransport

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.MemoryGeometry CNNA.MemoryLaw

namespace CNNA.MovingSupport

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

def Fixed (x : V p) : Prop := P p a x = x

def rest (x : V p) := D p x (P p a x)

theorem marked_zero (v : N) (k : TreeN) (m : Mark k) (x : V p)
    (hx : Fixed p a x) (hm : Mem p v k m x) : x = Z p :=
    r178Sector_finite_fixed_zero p a _ x (p3bb_marking_member_support p v k m x hm) hx

theorem fixed_add {x y : V p} (hx : Fixed p a x) (hy : Fixed p a y) :
    Fixed p a (A p x y) := by
    unfold Fixed at *
    rw [omegaHaarCompletion_reminimize_add,hx,hy]

theorem fixed_scale (u : K) {x : V p} (hx : Fixed p a x) : Fixed p a (S p u x) := by
    unfold Fixed at *
    rw [omegaHaarCompletion_reminimize_scale,hx]

theorem fixed_difference {x y : V p} (hx : Fixed p a x) (hy : Fixed p a y) :
    Fixed p a (D p x y) := by
    unfold Fixed at *
    rw [omegaHaarCompletion_reminimize_difference,hx,hy]

theorem fixed_limit (x : TreeN → V p) (z : V p) (hx : ∀ i, Fixed p a (x i))
    (hz : C p x z) : Fixed p a z := by
    have e : (fun i => P p a (x i)) = x := funext hx
    have h := r73_reminimize_strongContinuous p a x z hz
    rw [e] at h
    exact omegaHaarCompletion_limit_unique p x _ _ h hz

theorem fixed_iff (x : V p) : Fixed p a x ↔ ∀ y, B p x (rest p a y) = 𝟘 := by
    constructor
    · intro hx y
      unfold Fixed at hx
      rw [rest,omegaHaarCompletion_pair_difference_right,← omegaHaarCompletion_reminimize_selfAdjoint,
          hx,add_neg_cancel]
    · intro h
      apply omegaHaarCompletion_pair_ext p
      intro y
      have hh := h y
      rw [rest,omegaHaarCompletion_pair_difference_right,← omegaHaarCompletion_reminimize_selfAdjoint] at hh
      rw [omegaHaarCompletion_pair_comm p y,omegaHaarCompletion_pair_comm p y]
      exact (eq_of_add_neg_eq_zero hh).symm

theorem fixes_iff (f : V p → V p) (hp : ∀ x y, B p (f x) (f y) = B p x y)
    (hs : ∀ y, f (rest p a y) = rest p a y) (x : V p) :
    Fixed p a (f x) ↔ Fixed p a x := by
    have e (y : V p) : B p (f x) (rest p a y) = B p x (rest p a y) :=
        (congrArg (B p (f x)) (hs y).symm).trans (hp x _)
    rw [fixed_iff,fixed_iff]
    exact ⟨fun h y => (e y).symm.trans (h y),fun h y => (e y).trans (h y)⟩

theorem buffer_fixed (v : N) (b : TreeN) (i : P3jrIndex b) :
    Fixed p ⟨v,b⟩ (ffBufferMode p v b i) := by
    unfold Fixed ffBufferMode p3jbBlock
    rw [← omegaHaarCompletion_reminimize_rebase,r249_eval_fixed]

theorem off_step (f : FFLateralSite) (k : Child (r248Arity f.arity)) (b : TreeN) (y : V p) :
    let z := rest p ⟨f.node,f.arity⟩ y
    ewBridgeOutletStep p f k b z = z := by
    intro z
    have he (u : Child (r248Arity f.arity)) (i : TreeN) : B p (mode p f u i) z = 𝟘 :=
        (fixed_iff p ⟨f.node,f.arity⟩ _).mp (buffer_fixed p f.node f.arity _) y
    rw [ewBridgeOutletStep,cl104_rot_spectator p f k b z (he k o) (he f.out o)]
    exact ff_lateral_limit_off_bank p f false z (fun i => ⟨he f.out i,he f.inlet i⟩)

variable (c : Ports) (b : TreeN) (t : K)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "r" => (cl104A b * cl104A b)
local notation "F" => MemoryLaw.drive p c b t
local notation "G" => MemoryLaw.inverse p c b t
local notation "M" => MemoryGeometry.ray p c b t
local notation "U" => cl104U p g c.k
local notation "W" => spare p c

def anchor := OmegaHaarAnchorIndex.mk (g).node (g).arity

local notation "Q" => anchor c
local notation "R" => Fixed p Q

theorem bank : R U := buffer_fixed p (g).node (g).arity (ffBufferWord (g).arity c.k o)

theorem second : R W := buffer_fixed p (g).node (g).arity (ffBufferWord (g).arity c.k (s o))

theorem out (j : TreeN) : R (ffLateralOut p g j) ∧ R (ffLateralOut p h j) :=
    ⟨buffer_fixed p (g).node (g).arity (ffBufferWord (g).arity (g).out j),
     buffer_fixed p (g).node (g).arity (ffBufferWord (g).arity (h).out j)⟩

theorem ray_fixed (d : Bool) : R (M d) := by
    cases d
    · exact bank p c
    · exact fixed_add p Q (fixed_scale p Q _ (bank p c)) (fixed_scale p Q _ (second p c))

theorem leak_fixed : R (normLeak p c b) :=
    fixed_add p Q (fixed_scale p Q _ (second p c))
        (fixed_add p Q (fixed_scale p Q _ (out p c (s o)).1) (fixed_scale p Q _ (out p c (s o)).2))

theorem flip_fixed : R (normFlip p c b) :=
    fixed_add p Q (fixed_scale p Q _ (bank p c)) (fixed_scale p Q _ (second p c))

theorem off_drive (weak : Bool) (y : V p) : F weak (rest p Q y) = rest p Q y := by
    have hl := ff_outlet_rank_pass p 𝟙 _ _ ((fixed_iff p Q _).mp (leak_fixed p c b) y)
    have hj := ff_outlet_rank_pass p t _ _ ((fixed_iff p Q _).mp (flip_fixed p c b) y)
    have h₀ : ewBridgeOutletStep p g c.k b (rest p Q y) = rest p Q y := off_step p g c.k b y
    have h₁ : ewBridgeOutletStep p h c.k b (rest p Q y) = rest p Q y := off_step p h c.k b y
    unfold MemoryLaw.drive correct run leak
    rw [h₀,h₁,hl]
    cases weak
    · rfl
    · exact hj

theorem drive_fixed (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p) : R (F weak x) ↔ R x :=
    fixes_iff p Q _ (MemoryLaw.pair p c b t ht weak) (off_drive p c b t weak) x

theorem inverse_fixed (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p) : R (G weak x) ↔ R x := by
    have h₀ := drive_fixed p c b t ht weak (G weak x)
    rw [(reversible p c b t ht weak x).2] at h₀
    exact h₀.symm

structure Closed (weak : Bool) (L : V p → Prop) : Prop where
    add : ∀ x y, L x → L y → L (A p x y)
    scale : ∀ u x, L x → L (S p u x)
    forward : ∀ x, L x → L (F weak x)
    backward : ∀ x, L x → L (G weak x)
    limit : ∀ f z, (∀ i, L (f i)) → C p f z → L z

def Cyclic (weak first : Bool) (x : V p) : Prop :=
    ∀ L, Closed p c b t weak L → L (M first) → L x

def Joint (weak : Bool) (x : V p) : Prop :=
    ∀ L, Closed p c b t weak L → (∀ d, L (M d)) → L x

theorem closed_sector (ht : (𝟙+r)*t=𝟙) (weak : Bool) : Closed p c b t weak R :=
    ⟨fun _ _ => fixed_add p Q,fun u _ => fixed_scale p Q u,
      fun x => (drive_fixed p c b t ht weak x).mpr,
      fun x => (inverse_fixed p c b t ht weak x).mpr,fixed_limit p Q⟩

theorem cyclic_joint (weak first : Bool) (x : V p) (hx : Cyclic p c b t weak first x) :
    Joint p c b t weak x := fun L hL h₀ => hx L hL (h₀ first)

theorem joint_fixed (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p) (hx : Joint p c b t weak x) : R x :=
    hx R (closed_sector p c b t ht weak) (ray_fixed p c b t)

theorem cyclic_fixed (ht : (𝟙+r)*t=𝟙) (weak first : Bool) (x : V p)
    (hx : Cyclic p c b t weak first x) : R x :=
    hx R (closed_sector p c b t ht weak) (ray_fixed p c b t first)

theorem joint_marked_zero (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p)
    (hx : Joint p c b t weak x) (v : N) (k : TreeN) (m : Mark k) (hm : Mem p v k m x) : x = Z p :=
    marked_zero p Q v k m x (joint_fixed p c b t ht weak x hx) hm

theorem cyclic_marked_zero (ht : (𝟙+r)*t=𝟙) (weak first : Bool) (x : V p)
    (hx : Cyclic p c b t weak first x) (v : N) (k : TreeN) (m : Mark k) (hm : Mem p v k m x) : x = Z p :=
    marked_zero p Q v k m x (cyclic_fixed p c b t ht weak first x hx) hm

theorem evolve_cyclic (weak first : Bool) (n : TreeN) :
    Cyclic p c b t weak first (evolve p c b t weak first n) := by
    intro L hL h₀
    induction n with
    | nil => exact h₀
    | cons hd n ih => exact hL.forward _ ih

theorem evolve_not_marked (ht : (𝟙+r)*t=𝟙) (weak first : Bool) (n : TreeN)
    (v : N) (k : TreeN) (m : Mark k) : ¬ Mem p v k m (evolve p c b t weak first n) := by
    intro hm
    have e := cyclic_marked_zero p c b t ht weak first _ (evolve_cyclic p c b t weak first n) v k m hm
    have hh := MemoryLaw.unit p c b t ht weak first n
    dsimp only at hh
    rw [e,omegaHaarCompletion_pair_zero_left] at hh
    exact r171Positive_ne_zero _ zero_lt_one hh.symm

theorem drive_difference (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p) : R (D p (F weak x) x) := by
    apply (fixed_iff p Q _).mpr
    intro y
    have hp := MemoryLaw.pair p c b t ht weak x (rest p Q y)
    rw [off_drive] at hp
    rw [omegaHaarCompletion_pair_difference_left,hp,add_neg_cancel]

theorem finite_difference (x y : V p) (e f : Edges) (hx : r178FiniteSupported p e x)
    (hy : r178FiniteSupported p f y) : r178FiniteSupported p (appL e f) (D p x y) := by
    intro i hi
    have hx' : B p x (r163EdgeUnit p i) = 𝟘 := hx i (fun he => hi (inL_appL_left _ he))
    have hy' : B p y (r163EdgeUnit p i) = 𝟘 := hy i (fun hf => hi (inL_appL_right _ hf))
    rw [r164EdgeCoord,omegaHaarCompletion_pair_difference_left,hx',hy',neg_zero,add_zero]

theorem drive_finite_rigid (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p) (e : Edges)
    (hd : r178FiniteSupported p e (D p (F weak x) x)) : F weak x = x :=
    (omegaHaarCompletion_difference_zero_iff p _ _).mp
      (r178Sector_finite_fixed_zero p Q e _ hd (drive_difference p c b t ht weak x))

theorem drive_marked_rigid (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p)
    (v w : N) (k l : TreeN) (m : Mark k) (n : Mark l)
    (hx : Mem p v k m x) (hy : Mem p w l n (F weak x)) : F weak x = x :=
    drive_finite_rigid p c b t ht weak x _ (finite_difference p _ _ _ _
      (p3bb_marking_member_support p w l n _ hy) (p3bb_marking_member_support p v k m _ hx))

theorem drive_marked_path (ht : (𝟙+r)*t=𝟙) (weak : Bool) (v : N) (k : TreeN)
    (m n : Mark k) (I : r173MarkingIso p v k m n) (x : V p) (hx : Mem p v k m x)
    (he : I.forward x = F weak x) : I.forward x = x := by
    have hy := I.forward_mem x hx
    rw [he] at hy ⊢
    exact drive_marked_rigid p c b t ht weak x v v k k m n hx hy

theorem iter_off (weak : Bool) (n : TreeN) (y : V p) :
    cnnaMemory_iter p (F weak) n (rest p Q y) = rest p Q y := by
    induction n with
    | nil => rfl
    | cons hd n ih =>
      cases hd
      change F weak (cnnaMemory_iter p (F weak) n (rest p Q y)) = _
      rw [ih,off_drive]

theorem iter_pair (ht : (𝟙+r)*t=𝟙) (weak : Bool) (n : TreeN) (x y : V p) :
    B p (cnnaMemory_iter p (F weak) n x) (cnnaMemory_iter p (F weak) n y) = B p x y := by
    induction n with
    | nil => rfl
    | cons hd n ih =>
      cases hd
      exact (MemoryLaw.pair p c b t ht weak _ _).trans ih

theorem iter_difference (ht : (𝟙+r)*t=𝟙) (weak : Bool) (n : TreeN) (x : V p) :
    R (D p (cnnaMemory_iter p (F weak) n x) x) := by
    apply (fixed_iff p Q _).mpr
    intro y
    have hp := iter_pair p c b t ht weak n x (rest p Q y)
    rw [iter_off] at hp
    rw [omegaHaarCompletion_pair_difference_left,hp,add_neg_cancel]

theorem iter_marked_rigid (ht : (𝟙+r)*t=𝟙) (weak : Bool) (i : TreeN) (x : V p)
    (v w : N) (k l : TreeN) (m : Mark k) (n : Mark l)
    (hx : Mem p v k m x) (hy : Mem p w l n (cnnaMemory_iter p (F weak) i x)) :
    cnnaMemory_iter p (F weak) i x = x :=
    (omegaHaarCompletion_difference_zero_iff p _ _).mp
      (r178Sector_finite_fixed_zero p Q _ _
        (finite_difference p _ _ _ _ (p3bb_marking_member_support p w l n _ hy)
          (p3bb_marking_member_support p v k m _ hx)) (iter_difference p c b t ht weak i x))

theorem iter_loop (ht : (𝟙+r)*t=𝟙) (weak : Bool) (i : TreeN) (v : N) (k : TreeN)
    (m : Mark k) (H : R165Endo p) (hH : r173Holonomy p v k m H)
    (he : ∀ x, Mem p v k m x → H x = cnnaMemory_iter p (F weak) i x) :
    ∀ x, Mem p v k m x → H x = x := by
    intro x hx
    have hy := r173Holonomy_member p v k m H hH x hx
    rw [he x hx] at hy ⊢
    exact iter_marked_rigid p c b t ht weak i x v v k k m m hx hy

theorem no_nonflat_power (ht : (𝟙+r)*t=𝟙) (weak : Bool) (v : N) (k : TreeN)
    (m : Mark k) (H : R165Endo p) (hH : r173Holonomy p v k m H) (x : V p)
    (hx : Mem p v k m x) (hne : H x ≠ x) (i : TreeN) :
    H x ≠ cnnaMemory_iter p (F weak) i x := by
    intro he
    have hy := r173Holonomy_member p v k m H hH x hx
    rw [he] at hy
    exact hne (he.trans (iter_marked_rigid p c b t ht weak i x v v k k m m hx hy))

def FiniteChange (x y : V p) : Prop := ∃ e : Edges, r178FiniteSupported p e (D p y x)

theorem finite_self (x : V p) : FiniteChange p x x := by
    refine ⟨[],fun i _ => ?_⟩
    rw [r164EdgeCoord,omegaHaarCompletion_pair_difference_left,add_neg_cancel]

theorem finite_join {x y z : V p} (h₁ : FiniteChange p x y) (h₂ : FiniteChange p y z) :
    FiniteChange p x z := by
    obtain ⟨e,he⟩ := h₁
    obtain ⟨f,hf⟩ := h₂
    refine ⟨appL e f,fun i hi => ?_⟩
    have he' := he i (fun h₀ => hi (inL_appL_left _ h₀))
    have hf' := hf i (fun h₀ => hi (inL_appL_right _ h₀))
    rw [r164EdgeCoord,omegaHaarCompletion_pair_difference_left] at he' hf' ⊢
    rw [eq_of_add_neg_eq_zero hf',eq_of_add_neg_eq_zero he',add_neg_cancel]

theorem finite_ambient (v : N) (k : TreeN) (m : Mark k) (L T x : V p)
    (hl : Mem p v k m L) (hr : Mem p v k m T) (q : r173RotationCoord) :
    FiniteChange p x (r174AmbientRotation p L T q x) :=
    ⟨_,p3bb_ambient_rotation_difference_support p _ L T x
      (p3bb_marking_member_support p v k m L hl) (p3bb_marking_member_support p v k m T hr) q⟩

inductive Moves : V p → V p → Prop where
    | stay (x : V p) : Moves x x
    | move (v : N) (k : TreeN) (m : Mark k) (L T x : V p)
        (hl : Mem p v k m L) (hr : Mem p v k m T) (q : r173RotationCoord) :
        Moves x (r174AmbientRotation p L T q x)
    | join {x y z : V p} (h₁ : Moves x y) (h₂ : Moves y z) : Moves x z

theorem moves_finite {x y : V p} (hm : Moves p x y) : FiniteChange p x y := by
    induction hm with
    | stay x => exact finite_self p x
    | move v k m L T x hl hr q => exact finite_ambient p v k m L T x hl hr q
    | join _ _ ih₁ ih₂ => exact finite_join p ih₁ ih₂

theorem moves_rigid {x y : V p} (hm : Moves p x y) (hx : Fixed p a x) (hy : Fixed p a y) :
    y = x := by
    obtain ⟨e,he⟩ := moves_finite p hm
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp
        (r178Sector_finite_fixed_zero p a e _ he (fixed_difference p a hy hx))

theorem moves_power_iff (ht : (𝟙+r)*t=𝟙) (weak : Bool) (i : TreeN) (x : V p) :
    Moves p x (cnnaMemory_iter p (F weak) i x) ↔ cnnaMemory_iter p (F weak) i x = x := by
    constructor
    · intro hm
      obtain ⟨e,he⟩ := moves_finite p hm
      exact (omegaHaarCompletion_difference_zero_iff p _ _).mp
          (r178Sector_finite_fixed_zero p Q e _ he (iter_difference p c b t ht weak i x))
    · intro he
      rw [he]
      exact .stay x

theorem compressed_moves_iff (x y : V p) (hm : Moves p x y) (hx : Fixed p a x)
    (he : B p y y = B p x x) : B p (P p a y) (P p a y) = B p x x ↔ y = x := by
    constructor
    · intro hz
      have hd := hz.trans he.symm
      rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at hd
      exact moves_rigid p a hm hx ((omegaHaarCompletion_reminimize_energy_eq_iff p a y).mp hd)
    · intro hxy
      unfold Fixed at hx
      rw [hxy,hx]

theorem projection_exact (L T x : V p) (hf : r170OrthonormalFrame p L T)
    (he : B p (r174PlaneProjection p L T x) (r174PlaneProjection p L T x) = B p x x) :
    x = r174PlaneProjection p L T x := by
    let y := r174PlaneProjection p L T x
    have ho : B p (D p x y) y = 𝟘 := r174Complement_frame p L T x hf _ _
    rw [omegaHaarCompletion_pair_difference_left] at ho
    have hk : B p x y = B p x x := (eq_of_add_neg_eq_zero ho).trans he
    apply (omegaHaarCompletion_difference_zero_iff p x y).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    have hj : B p y y = B p x x := he
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm p y x,
        hj,hk,add_neg_cancel]

theorem joint_projection_loss (ht : (𝟙+r)*t=𝟙) (weak : Bool) (x : V p)
    (hx : Joint p c b t weak x) (hne : x ≠ Z p) (v : N) (k : TreeN) (m : Mark k)
    (L T : V p) (hf : r170OrthonormalFrame p L T) (hl : Mem p v k m L) (hr : Mem p v k m T) :
    B p (r174PlaneProjection p L T x) (r174PlaneProjection p L T x) ≠ B p x x := by
    intro he
    have h₀ := projection_exact p L T x hf he
    have hs := p3bb_frame_support p _ L T (p3bb_marking_member_support p v k m L hl)
      (p3bb_marking_member_support p v k m T hr) (B p x L) (B p x T)
    unfold r174PlaneProjection at h₀
    rw [← h₀] at hs
    exact hne (r178Sector_finite_fixed_zero p Q _ _ hs (joint_fixed p c b t ht weak x hx))

theorem compressed_iter (ht : (𝟙+r)*t=𝟙) (weak : Bool) (i : TreeN) (x : V p)
    (v w : N) (k l : TreeN) (m : Mark k) (n : Mark l) (hx : Mem p v k m x)
    (L T : V p) (hf : r170OrthonormalFrame p L T) (hl : Mem p w l n L) (hr : Mem p w l n T) :
    let y := cnnaMemory_iter p (F weak) i x
    let z := r174PlaneProjection p L T y
    B p z z = B p x x → y = x ∧ z = x := by
    intro y z he
    have hy : B p y y = B p x x := iter_pair p c b t ht weak i x x
    have hz : y = z := projection_exact p L T y hf (he.trans hy.symm)
    have hs := p3bb_frame_support p _ L T (p3bb_marking_member_support p w l n L hl)
      (p3bb_marking_member_support p w l n T hr) (B p y L) (B p y T)
    change r178FiniteSupported p _ z at hs
    rw [← hz] at hs
    have heq : y = x := (omegaHaarCompletion_difference_zero_iff p y x).mp
        (r178Sector_finite_fixed_zero p Q _ _ (finite_difference p y x _ _ hs
          (p3bb_marking_member_support p v k m x hx)) (iter_difference p c b t ht weak i x))
    exact ⟨heq,hz.symm.trans heq⟩

end CNNA.MovingSupport
