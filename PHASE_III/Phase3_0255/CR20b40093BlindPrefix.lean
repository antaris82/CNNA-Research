import Phase3_0254.CR53d36368MovingFrame
import Phase3_0254.CR53d36368SingleOrbit
import Phase3_0254.CR53d36368PhasePackets

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PairedRadiation CNNA.MemoryLaw CNNA.OrbitShift

namespace CNNA.BlindPrefix

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "R" => r173RotationNorm
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "I" => UnaryPath.iterate
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "T" => translate p c b t weak
local notation "J" => MovingSupport.Joint p c b t weak
local notation "W" => write p c
local notation "O" => atOut p c

def sample (x : V p) (n i : TreeN) : C := O (I F n x) i

local notation "L" => sample p c b t weak

theorem read (ht : (𝟙+r)*t=𝟙) (m n i : TreeN) (w : C) :
    L (T o m w) n i = if n = m+i then w else (𝟘,𝟘) := by
    have test (u : C) :
        u.1*(L (T o m w) n i).1 + u.2*(L (T o m w) n i).2 =
        if n = m+i then u.1*w.1 + u.2*w.2 else 𝟘 := by
        unfold sample
        rw [← read_pair,translated p c b t weak ht,TreeN.add_zero]
        change B p (T i o u) _ = _
        rw [wandering p c b t weak ht,TreeN.zero_add]
        by_cases h : n = m+i
        · rw [ite_eq_left h.symm,ite_eq_left h]
        · rw [ite_eq_right (Ne.symm h),ite_eq_right h]
    have hx := test (𝟙,𝟘)
    have hy := test (𝟘,𝟙)
    simp only [one_mul,zero_mul,add_zero,zero_add] at hx hy
    by_cases h : n = m+i
    · rw [ite_eq_left h] at hx hy ⊢
      exact Prod.ext hx hy
    · rw [ite_eq_right h] at hx hy ⊢
      exact Prod.ext hx hy

theorem delayed (ht : (𝟙+r)*t=𝟙) (m : TreeN) (w : C) (x : V p) :
    B p (T o m w) x = w.1*(L x m o).1 + w.2*(L x m o).2 := by
    rw [← cl104_iterate_pair p F (MemoryLaw.pair p c b t ht weak) m,
        OrbitShift.translate,cancel p F (MemoryLaw.inverse p c b t weak)
          (fun y => (reversible p c b t ht weak y).2) m,read_pair]
    rfl

def clear (x : V p) (m : TreeN) := A p x (S p (-𝟙) (T o m (L x m o)))
def edit (x : V p) (m : TreeN) (w : C) := A p (clear p c b t weak x m) (T o m w)
local notation "D" => clear p c b t weak
local notation "E" => edit p c b t weak

theorem in_joint (ht : (𝟙+r)*t=𝟙) (x : V p) (hx : J x) (m : TreeN) (w : C) :
    J (E x m w) := by
    have hh (u : C) : J (T o m u) :=
        (SingleOrbit.joint_iff p c b t weak _).mpr (inside p c b t weak ht o m u)
    intro P hP hm
    exact hP.add _ _ (hP.add _ _ (hx _ hP hm)
        (hP.scale _ _ (hh _ _ hP hm))) (hh _ _ hP hm)

theorem shifted (ht : (𝟙+r)*t=𝟙) (x : V p) (m i : TreeN) :
    L x (i+m) i = L x m o := by
    induction i with
    | nil =>
        change L x (o+m) o = _
        rw [TreeN.zero_add]
    | cons d i ih =>
        cases d
        change L x (s i + m) (s i) = _
        rw [TreeN.succ_add]
        exact (MovingFrame.stream p c b t weak ht (I F (i+m) x) i).trans ih

theorem read_edit (ht : (𝟙+r)*t=𝟙) (x : V p) (m n i : TreeN) (w : C) :
    L (E x m w) n i = if n = m+i then w else L x n i := by
    have hroll (u : C) :
        (L (T o m u) n i) = if n = m+i then u else (𝟘,𝟘) := read p c b t weak ht m n i u
    have h : L (E x m w) n i =
        ((L x n i).1 + -(L (T o m (L x m o)) n i).1 + (L (T o m w) n i).1,
         (L x n i).2 + -(L (T o m (L x m o)) n i).2 + (L (T o m w) n i).2) := by
        simp only [sample,edit,clear,cl104_iterate_add p F (linear_add p c b t weak),
            cl104_iterate_scale p F (linear_scale p c b t weak),atOut,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    rw [h,hroll,hroll]
    by_cases he : n = m+i
    · have hshift : L x n i = L x m o := by
        rw [he,TreeN.add_comm,shifted p c b t weak ht]
      rw [ite_eq_left he,ite_eq_left he,ite_eq_left he,hshift]
      simp only [add_neg_cancel,zero_add]
    · rw [ite_eq_right he,ite_eq_right he,ite_eq_right he]
      simp only [neg_zero,add_zero]

theorem fresh (ht : (𝟙+r)*t=𝟙) (x : V p) (m : TreeN) (w : C) :
    L (E x m w) m o = w := by
    rw [read_edit p c b t weak ht,TreeN.add_zero,ite_eq_left rfl]

theorem before (ht : (𝟙+r)*t=𝟙) (x : V p) (m n : TreeN)
    (hn : TreeN.PathLT n m) (i : TreeN) (w : C) : L (E x m w) n i = L x n i := by
    rw [read_edit p c b t weak ht,ite_eq_right
        (TreeN.ne_of_lt (TreeN.lt_of_lt_of_le hn (TreeN.le_add m i)))]

theorem clear_zero (ht : (𝟙+r)*t=𝟙) (x : V p) (m : TreeN) :
    L (D x m) m o = (𝟘,𝟘) := by
    have e : L (T o m (L x m o)) m o = L x m o := by
        rw [read p c b t weak ht,TreeN.add_zero,ite_eq_left rfl]
    have h : L (D x m) m o =
        ((L x m o).1 + -(L (T o m (L x m o)) m o).1,
         (L x m o).2 + -(L (T o m (L x m o)) m o).2) := by
        simp only [sample,clear,cl104_iterate_add p F (linear_add p c b t weak),
            cl104_iterate_scale p F (linear_scale p c b t weak),atOut,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    rw [h,e,add_neg_cancel,add_neg_cancel]

theorem recovered (x : V p) (m : TreeN) : E x m (L x m o) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [edit,clear,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,add_assoc,neg_add_cancel,add_zero]

theorem split (ht : (𝟙+r)*t=𝟙) (x : V p) (m : TreeN) (w : C) :
    B p (E x m w) (E x m w) = B p (D x m) (D x m) + R w := by
    have ho : B p (D x m) (T o m w) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm, delayed p c b t weak ht,clear_zero p c b t weak ht]
        simp only [mul_zero,add_zero]
    rw [edit,PhasePackets.orthogonal_add p _ _ ho,wandering p c b t weak ht,ite_eq_left rfl]
    rfl

theorem balance (ht : (𝟙+r)*t=𝟙) (x : V p) (m : TreeN) (w : C) :
    B p (E x m w) (E x m w) + R (L x m o) = B p x x + R w := by
    have h := split p c b t weak ht x m (L x m o)
    rw [recovered] at h
    rw [split p c b t weak ht,h,add_assoc,add_assoc,add_comm (R w)]

theorem ambiguity (ht : (𝟙+r)*t=𝟙) (x : V p) (hx : J x) (m : TreeN)
    (u v : C) (hne : u ≠ v) (he : R u = R v) :
    ∃ y z, J y ∧ J z ∧ y ≠ z ∧ B p y y = B p z z ∧
        B p y y + R (L x (s m) o) = B p x x + R u ∧
        (∀ n, TreeN.PathLE n m → ∀ i, L y n i = L x n i ∧ L z n i = L x n i) ∧
        L y (s m) o = u ∧ L z (s m) o = v := by
    refine ⟨E x (s m) u,E x (s m) v,in_joint p c b t weak ht x hx _ _,
        in_joint p c b t weak ht x hx _ _,?_,?_,balance p c b t weak ht x _ _,?_,
        fresh p c b t weak ht x _ _,fresh p c b t weak ht x _ _⟩
    · intro hy
      have hh := congrArg (fun y => L y (s m) o) hy
      rw [fresh p c b t weak ht,fresh p c b t weak ht] at hh
      exact hne hh
    · rw [split p c b t weak ht,split p c b t weak ht,he]
    · intro n hn i
      exact ⟨before p c b t weak ht x _ _ (TreeN.lt_succ_of_le hn) i _,
          before p c b t weak ht x _ _ (TreeN.lt_succ_of_le hn) i _⟩

local notation "M" => MemoryGeometry.ray p c b t

theorem pulse_asymmetry (ht : (𝟙+r)*t=𝟙) (first : Bool) (m : TreeN) :
    (L (M first) (s m) o).1 ≠ (L (M first) (s m) o).2 := by
    have hr : 𝟘 < cl104Pow r m := by
        induction m with
        | nil => exact zero_lt_one
        | cons d n ih =>
          cases d
          change 𝟘 < cl104Pow r (s n)
          rw [cl104_pow_succ]
          exact TreeR.mul_pos (PaperFNativeSampling.native_outlet_survival_interval b).1 ih
    rw [sample,forward_ray]
    change (MemorySpectrum.pulse p c b t weak first m).1 ≠
        (MemorySpectrum.pulse p c b t weak first m).2
    rw [MemorySpectrum.pulse_shape p c b t ht,PaperFNativeSampling.creal_scale]
    intro he
    have hu := TreeR.mul_left_cancel_of_apart (Or.inr hr) he
    have hh := IntrinsicOrder.unequal_components b _ (cl104_beta_ne_zero b)
    cases h : FeedbackLaw.orders weak first m
    · rw [h] at hu
      exact hh hu
    · rw [h] at hu
      exact hh hu.symm

theorem ray_counterpart (ht : (𝟙+r)*t=𝟙) (first : Bool) (m : TreeN) :
    let x := M first
    ∃ y, J y ∧ B p y y = 𝟙 ∧ y ≠ x ∧
        (∀ n i, n ≠ s m+i → L y n i = L x n i) ∧
        (∀ n i, R (L y n i) = R (L x n i)) ∧
        L y (s m) o = ((L x (s m) o).2,(L x (s m) o).1) ∧
        L y (s m) o ≠ L x (s m) o := by
    let x := M first
    let u := L x (s m) o
    let v : C := (u.2,u.1)
    have hne : v ≠ u := fun h => pulse_asymmetry p c b t weak ht first m (congrArg Prod.fst h.symm)
    have he : R v = R u := add_comm _ _
    have hx : J x := fun _ _ h => h first
    let y := E x (s m) v
    have hf : L y (s m) o = v := fresh p c b t weak ht _ _ _
    have hd : L y (s m) o ≠ u := fun h => hne (hf.symm.trans h)
    refine ⟨y,in_joint p c b t weak ht x hx _ _,?_,?_,?_,?_,hf,hd⟩
    · have h := balance p c b t weak ht x (s m) v
      rw [he,ray_unit p c b t ht] at h
      exact add_right_cancel h
    · exact fun h => hd (congrArg (fun z => L z (s m) o) h)
    · intro n i hn
      rw [show y = E x (s m) v from rfl,read_edit p c b t weak ht,ite_eq_right hn]
    · intro n i
      rw [show y = E x (s m) v from rfl,read_edit p c b t weak ht]
      by_cases hn : n = s m+i
      · rw [ite_eq_left hn,hn,TreeN.add_comm,shifted p c b t weak ht]
        exact he
      · rw [ite_eq_right hn]

theorem first_injective (x y : V p) (hx : MovingFrame.member p c b t weak o x)
    (hy : MovingFrame.member p c b t weak o y) (hf : L x (s o) o = L y (s o) o) : x = y := by
    obtain ⟨u,v,ex⟩ := hx
    obtain ⟨g,h,ey⟩ := hy
    have xx : x = MovingFrame.embed p c b t weak o (u,v) := ex
    have yy : y = MovingFrame.embed p c b t weak o (g,h) := ey
    rw [xx,yy] at hf ⊢
    change O (F (MovingFrame.embed p c b t weak o (u,v))) o =
        O (F (MovingFrame.embed p c b t weak o (g,h))) o at hf
    rw [MovingFrame.transport,MovingFrame.transport,MovingFrame.fresh,MovingFrame.fresh] at hf
    have hn : ((cl104Beta b,cl104A b * cl104Beta b) : C) ≠ (𝟘,𝟘) :=
        fun e => cl104_beta_ne_zero b (congrArg Prod.fst e)
    rw [r173Rotation_mul_comm,r173Rotation_mul_comm _ (g,h)] at hf
    exact congrArg _ (LoopCharacters.cancel_sample _ _ _ hn hf)

local notation "Diff" => omegaHaarCompletion_difference

def against (x y z : V p) :=
    ∀ n i, B p (Diff p (I F n x) (I F n y)) (I F i z) = 𝟘

theorem against_invariant (ht : (𝟙+r)*t=𝟙) (x y : V p) :
    Invariant p c b t weak (against p c b t weak x y) := by
    constructor
    · intro n i
      have hh := cl104_iterate_scale p F (linear_scale p c b t weak) i 𝟘 x
      rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at hh
      rw [hh,omegaHaarCompletion_pair_zero_right]
    · intro z w hz hw n i
      rw [cl104_iterate_add p F (linear_add p c b t weak),omegaHaarCompletion_pair_add_right,
          hz n i,hw n i,add_zero]
    · intro u z hz n i
      rw [cl104_iterate_scale p F (linear_scale p c b t weak),omegaHaarCompletion_pair_scale_right,
          hz n i,mul_zero]
    · intro z hz n i
      rw [← OrbitShift.shift p F]
      exact hz n (s i)
    · intro z hz n i
      cases i with
      | nil =>
        let G := MemoryLaw.inverse p c b t weak
        change B p _ (G z) = _
        rw [omegaHaarCompletion_pair_difference_left,← MemoryLaw.pair p c b t ht weak _ _,
            ← MemoryLaw.pair p c b t ht weak (I F n y) _,show F (G z) = z from
              (reversible p c b t ht weak z).2,← omegaHaarCompletion_pair_difference_left]
        exact hz (s n) o
      | cons d i =>
        cases d
        change B p _ (I F (s i) _) = _
        rw [OrbitShift.shift p F,(reversible p c b t ht weak z).2]
        exact hz n i
    · intro f z hf hz n i
      have hh : OmegaHaarCompletionConverges p (fun m => I F i (f m)) (I F i z) := by
        apply (r73_haarConverges_iff_sqDist p _ _).mpr
        intro k
        obtain ⟨u,hu⟩ := (r73_haarConverges_iff_sqDist p f z).mp hz k
        refine ⟨u,fun m hm => ?_⟩
        change r73HaarSqDist p (I F i z) (I F i (f m)) ≤ _
        rw [StrongProduct.distance p _ (cl104_iterate_pair p F (MemoryLaw.pair p c b t ht weak) i)]
        exact hu m hm
      exact p3f_pair_zero_of_strong_limit p _ _ _ hh (fun m => hf m n i)

theorem complete (ht : (𝟙+r)*t=𝟙) (x y : V p) (hx : J x) (hy : J y)
    (he : ∀ n i, L x n i = L y n i) : x = y := by
    have test (z : V p) (hz : J z) : B p (Diff p x y) z = 𝟘 := by
        have hW (u : V p) (hu : ∃ w, u = W o w) : against p c b t weak x y u := by
            obtain ⟨w,rfl⟩ := hu
            intro n i
            rw [forward_write,omegaHaarCompletion_pair_difference_left,
                omegaHaarCompletion_pair_comm p _ (W i w),
                omegaHaarCompletion_pair_comm p _ (W i w),read_pair,read_pair]
            have ha := he n i
            unfold sample at ha
            rw [ha,add_neg_cancel]
        exact ((SingleOrbit.joint_pulses p c b t weak ht z).mp hz _
            (against_invariant p c b t weak ht x y) hW) o o
    apply (omegaHaarCompletion_difference_zero_iff p x y).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    rw [omegaHaarCompletion_pair_difference_right,test x hx,test y hy,neg_zero,add_zero]

theorem from_boundary (ht : (𝟙+r)*t=𝟙) (x y : V p) (hx : J x) (hy : J y)
    (hi : ∀ i, O x i = O y i) (hf : ∀ n, L x (s n) o = L y (s n) o) : x = y := by
    apply complete p c b t weak ht x y hx hy
    intro n i
    induction n generalizing i with
    | nil => exact hi i
    | cons d n ih =>
      cases d
      cases i with
      | nil => exact hf n
      | cons e i =>
        cases e
        change O (F (I F n x)) (s i) = O (F (I F n y)) (s i)
        rw [MovingFrame.stream p c b t weak ht,MovingFrame.stream p c b t weak ht]
        exact ih i

theorem no_prefix_recognizer (ht : (𝟙+r)*t=𝟙) (first : Bool) (m : TreeN)
    (decideRay : V p → Prop) (recognizes : ∀ x, J x → B p x x = 𝟙 →
      (decideRay x ↔ x = M first))
    (prefix_only : ∀ x y, J x → J y → B p x x = B p y y →
        (∀ n i, R (L x n i) = R (L y n i)) →
        (∀ n, TreeN.PathLE n m → ∀ i, L x n i = L y n i) → decideRay x → decideRay y) :
    False := by
    obtain ⟨y,hy,hu,hn,hs,hr,_⟩ := ray_counterpart p c b t weak ht first m
    have hx : J (M first) := fun _ _ h => h first
    have hx' := ray_unit p c b t ht first
    apply hn
    apply (recognizes y hy hu).mp
    apply prefix_only _ _ hx hy (hx'.trans hu.symm) (fun n i => (hr n i).symm)
    · intro n h i
      exact (hs n i (TreeN.ne_of_lt
        (TreeN.lt_of_lt_of_le (TreeN.lt_succ_of_le h) (TreeN.le_add (s m) i)))).symm
    · exact (recognizes _ hx hx').mpr rfl

end CNNA.BlindPrefix
