import Phase3_0255.CR20b40093BlindPrefix

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.MemoryGeometry
open CNNA.WeightedPair (shape)
open CNNA.PairedRadiation CNNA.MemoryLaw CNNA.OrbitShift CNNA.BlindPrefix

namespace CNNA.PrefixRadius

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "Q" => r73HaarSqDist
local notation "I" => UnaryPath.iterate
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak first : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "J" => MovingSupport.Joint p c b t weak
local notation "M" => ray p c b t first
local notation "L" => sample p c b t weak
local notation "P" => partialTrain p c b t weak first
local notation "R" => cl104Pow r

def Known (m : TreeN) (x : V p) : Prop :=
    ∀ n, TreeN.PathLE n m → ∀ i, L x n i = L M n i

theorem center_known (ht : (𝟙+r)*t=𝟙) (m : TreeN) : Known p c b t weak first m (P m) := by
    intro n hn
    obtain ⟨k,rfl⟩ := (TreeN.le_iff_exists_add n m).1 hn
    have later (x : V p) (j i : TreeN) : L x (n+j) (i+j) = L x n i := by
      induction j with
      | nil => change L x (n+o) (i+o) = _; rw [TreeN.add_zero,TreeN.add_zero]
      | cons d j ih =>
        cases d
        change L x (n+s j) (i+s j) = _
        rw [TreeN.add_succ,TreeN.add_succ]
        exact (MovingFrame.stream p c b t weak ht (I F (n+j) x) (i+j)).trans ih
    intro i
    rw [← later (P (n+k)) k i,← later M k i,sample,sample,partialTrain,
        cancel p F G (fun y => (reversible p c b t ht weak y).2),
        forward_ray,unrolled p c b t ht,drop_ray]

theorem center_late (ht : (𝟙+r)*t=𝟙) (m n i : TreeN) (hn : TreeN.PathLT (m+i) n) :
    L (P m) n i = (𝟘,𝟘) := by
    induction m with
    | nil =>
      have hz := cl104_iterate_scale p F (linear_scale p c b t weak) n 𝟘 M
      rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at hz
      change atOut p c (I F n (Z p)) i = _
      rw [hz]
      simp only [atOut,omegaHaarCompletion_pair_zero_right]
    | cons d m ih =>
      cases d
      have hh := TreeN.lt_of_le_of_lt (TreeN.add_le_add_right i (TreeN.le_succ m)) hn
      change TreeN.PathLT (s m+i) n at hn
      change L (P (s m)) n i = _
      have h := ih hh
      have e := BlindPrefix.read p c b t weak ht (s m) n i
          (shape b (FeedbackLaw.orders weak first m))
      rw [ite_eq_right (Ne.symm (TreeN.ne_of_lt hn))] at e
      rw [partial_step p c b t weak ht]
      simp only [sample,atOut] at e h
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      dsimp only at e₁ e₂
      simp only [sample,atOut,cl104_iterate_add p F (linear_add p c b t weak),
          cl104_iterate_scale p F (linear_scale p c b t weak),
          omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          e₁,e₂,
          mul_zero,zero_add]
      exact h

theorem center_early (ht : (𝟙+r)*t=𝟙) (m n i : TreeN) (hn : TreeN.PathLE n (m+i)) :
    L (P m) n i = L M n i := by
    rcases TreeN.le_or_lt n m with h|h
    · exact center_known p c b t weak first ht m n h i
    obtain ⟨k,hk⟩ := (TreeN.le_iff_exists_add m n).1 (TreeN.le_of_lt h)
    subst n
    have hi : TreeN.PathLE k i := by
      obtain ⟨l,hl⟩ := (TreeN.le_iff_exists_add (m+k) (m+i)).1 hn
      rw [TreeN.add_assoc] at hl
      exact (TreeN.le_iff_exists_add k i).2 ⟨l,TreeN.add_left_cancel hl⟩
    obtain ⟨l,hl⟩ := (TreeN.le_iff_exists_add k i).1 hi
    rw [hl,TreeN.add_comm k l]
    clear h hn hi hl
    induction k with
    | nil =>
      change L (P m) (m+o) (l+o) = L M (m+o) (l+o)
      rw [TreeN.add_zero]
      exact center_known p c b t weak first ht m m (TreeN.le_refl _) _
    | cons d k ih =>
      cases d
      change L (P m) (m+s k) (l+s k) = L M (m+s k) (l+s k)
      rw [TreeN.add_succ,TreeN.add_succ]
      exact (MovingFrame.stream p c b t weak ht (I F (m+k) (P m)) (l+k)).trans
        (ih.trans (MovingFrame.stream p c b t weak ht (I F (m+k) M) (l+k)).symm)

theorem center_pair (ht : (𝟙+r)*t=𝟙) (m : TreeN) (x : V p)
    (hx : Known p c b t weak first m x) : B p (P m) x = B p (P m) M := by
    induction m with
    | nil => exact (omegaHaarCompletion_pair_zero_left p x).trans
                     (omegaHaarCompletion_pair_zero_left p M).symm
    | cons d m ih =>
      cases d
      have he := ih (fun n hn => hx n (TreeN.le_trans hn (TreeN.le_succ _)))
      change B p (P (s m)) x = B p (P (s m)) M
      rw [partial_step p c b t weak ht]
      simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        delayed p c b t weak ht,he,hx (s m) (TreeN.le_refl (s m)) o]

theorem radius (ht : (𝟙+r)*t=𝟙) (m : TreeN) (x : V p)
    (hx : Known p c b t weak first m x) (hu : B p x x = 𝟙) :
    Q p x (P m) = R m * R m := by
    rw [← tail_energy p c b t weak ht first m]
    simp only [r73HaarSqDist,← omegaHaarCompletion_pair_self,
      omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      hu,ray_unit p c b t ht,omegaHaarCompletion_pair_comm p x (P m),
      omegaHaarCompletion_pair_comm p M (P m),center_pair p c b t weak first ht m x hx]

def four (v : K) := (v+v)+(v+v)

theorem chord (x y u : V p) (e : K) (hx : Q p x u = e) (hy : Q p y u = e) :
    Q p x y + B p (A p (D p x u) (D p y u)) (A p (D p x u) (D p y u)) = four e := by
    have hh : D p x y = D p (D p x u) (D p y u) := by
      apply omegaHaarCompletion_pair_ext p
      intro z
      simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
      rw [add_add_add_comm,neg_add_cancel,add_zero]
    rw [r73HaarSqDist,hh,← omegaHaarCompletion_pair_self]
    rw [r73HaarSqDist,← omegaHaarCompletion_pair_self] at hx hy
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right p _ (D p x u) (D p y u),
        omegaHaarCompletion_pair_difference_right p _ (D p x u) (D p y u),
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hx,hy]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    exact polyCheck_sound (lookup [e,B p (D p x u) (D p y u),B p (D p y u) (D p x u)])
        (show polyCheck ((i + -j + -(k + -i)) + (i+j+(k+i))) ((i+i)+(i+i)) = true
          from by decide +kernel)

theorem diameter_bound (ht : (𝟙+r)*t=𝟙) (m : TreeN) (x y : V p)
    (hx : Known p c b t weak first m x) (hu : B p x x = 𝟙)
    (hy : Known p c b t weak first m y) (hv : B p y y = 𝟙) :
    Q p x y ≤ four (R m * R m) := by
    have h := chord p x y (P m) _
        (radius p c b t weak first ht m x hx hu) (radius p c b t weak first ht m y hy hv)
    rw [← h]
    have ha := TreeR.add_le_add_left (Q p x y)
      (omegaHaarCompletion_pair_nonneg p (A p (D p x (P m)) (D p y (P m))))
    rw [add_zero] at ha
    exact ha

def opposite (m : TreeN) := A p (P m) (D p (P m) M)
local notation "Y" => opposite p c b t weak first

theorem in_space (ht : (𝟙+r)*t=𝟙) (m : TreeN) : J (Y m) := by
    have h : J (P m) := by
      induction m with
      | nil =>
        intro L₀ hL h
        have h₀ := hL.scale 𝟘 _ (h first)
        rw [omegaHaarCompletion_scale_zero] at h₀
        exact h₀
      | cons d m ih =>
        cases d
        change J (P (s m))
        rw [partial_step p c b t weak ht]
        have hw (w : C) : J (OrbitShift.translate p c b t weak o (s m) w) :=
          (SingleOrbit.joint_iff p c b t weak _).mpr (inside p c b t weak ht o (s m) w)
        exact fun L₀ hL hh => hL.add _ _ (hL.scale _ _ (hw _ _ hL hh)) (ih _ hL hh)
    have h₁ : D p (P m) M = A p (P m) (omegaHaarCompletion_scale p (-𝟙) M) := by
      apply omegaHaarCompletion_pair_ext p
      intro w
      rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    rw [opposite,h₁]
    exact fun L₀ hL hh => hL.add _ _ (h _ hL hh) (hL.add _ _ (h _ hL hh) (hL.scale _ _ (hh first)))

theorem opposite_unit (ht : (𝟙+r)*t=𝟙) (m : TreeN) : B p (Y m) (Y m) = 𝟙 := by
    have h := center_pair p c b t weak first ht m (P m) (center_known p c b t weak first ht m)
    simp only [opposite,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,h,
      omegaHaarCompletion_pair_comm p M (P m),ray_unit p c b t ht,add_neg_cancel,add_zero]
    let i := PE.var o
    exact polyCheck_sound (lookup [B p (P m) M]) (show polyCheck
      (i+(i + -(i+(i + -PE.one)))) PE.one = true from by decide +kernel)

theorem opposite_read (m n i : TreeN) :
    L (Y m) n i =
      ((L (P m) n i).1 + ((L (P m) n i).1 + -(L M n i).1),
       (L (P m) n i).2 + ((L (P m) n i).2 + -(L M n i).2)) := by
    have h : D p (P m) M = A p (P m) (omegaHaarCompletion_scale p (-𝟙) M) := by
      apply omegaHaarCompletion_pair_ext p
      intro w
      rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    simp only [sample,opposite,h,cl104_iterate_add p F (linear_add p c b t weak),
      cl104_iterate_scale p F (linear_scale p c b t weak),atOut,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

theorem same (ht : (𝟙+r)*t=𝟙) (m n i : TreeN) (hn : TreeN.PathLE n (m+i)) :
    L (Y m) n i = L M n i := by
    rw [opposite_read,center_early p c b t weak first ht m n i hn,
        add_neg_cancel,add_zero,add_neg_cancel,add_zero]

theorem flipped (ht : (𝟙+r)*t=𝟙) (m n i : TreeN) (hn : TreeN.PathLT (m+i) n) :
    L (Y m) n i = (-(L M n i).1,-(L M n i).2) := by
    rw [opposite_read,center_late p c b t weak first ht m n i hn]
    simp only [zero_add]

theorem same_record (ht : (𝟙+r)*t=𝟙) (m : TreeN) :
    Known p c b t weak first m (Y m) :=
    fun n hn i => same p c b t weak first ht m n i (TreeN.le_trans hn (TreeN.le_add m i))

def intensity (v : C) : C := (v.1*v.1,v.2*v.2)

theorem all_powers (ht : (𝟙+r)*t=𝟙) (m n i : TreeN) :
    intensity (L (Y m) n i) = intensity (L M n i) := by
    rcases TreeN.le_or_lt n (m+i) with he|hl
    · rw [same p c b t weak first ht m n i he]
    · rw [flipped p c b t weak first ht m n i hl]
      simp only [intensity,neg_mul_neg]

theorem attained (ht : (𝟙+r)*t=𝟙) (m : TreeN) :
    Q p M (Y m) = four (R m * R m) := by
    have h := chord p M (Y m) (P m) _
      (tail_energy p c b t weak ht first m)
      (radius p c b t weak first ht m (Y m) (same_record p c b t weak first ht m)
        (opposite_unit p c b t weak first ht m))
    have hz : A p (D p M (P m)) (D p (Y m) (P m)) = Z p := by
      apply omegaHaarCompletion_pair_ext p
      intro v
      rw [opposite,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right]
      let i := PE.var o
      let j := PE.var (s o)
      exact polyCheck_sound (lookup [B p v M,B p v (P m)]) (show polyCheck
        ((i + -j) + (j + (j + -i) + -j)) PE.zero = true from by decide +kernel)
    rw [hz,omegaHaarCompletion_pair_zero_right,add_zero] at h
    exact h

theorem sharp (ht : (𝟙+r)*t=𝟙) (m : TreeN) :
    let fits := fun x => J x ∧ B p x x = 𝟙 ∧ Known p c b t weak first m x ∧
        ∀ n i, intensity (L x n i) = intensity (L M n i)
    (∀ x y, fits x → fits y → Q p x y ≤ four (R m * R m)) ∧
    (∃ x, fits M ∧ fits x ∧ Q p M x = four (R m * R m) ∧
        ∀ n i, TreeN.PathLT (m+i) n → L x n i = (-(L M n i).1,-(L M n i).2)) := by
    refine ⟨fun x y hx hy =>
        diameter_bound p c b t weak first ht m x y hx.2.2.1 hx.2.1 hy.2.2.1 hy.2.1,?_⟩
    exact ⟨Y m,⟨fun _ _ h => h first,ray_unit p c b t ht _,fun _ _ _ => rfl,fun _ _ => rfl⟩,
      ⟨in_space p c b t weak first ht m,opposite_unit p c b t weak first ht m,
        same_record p c b t weak first ht m,all_powers p c b t weak first ht m⟩,
      attained p c b t weak first ht m,flipped p c b t weak first ht m⟩

theorem shrinking :
    ConvergesTo (fun m => four (R m * R m)) 𝟘 := by
    have h := PaperFOutletLimit.fixed_tail_limit b
    have h₂ := TreeR.converges_mul h h
    have h₃ := TreeR.converges_add h₂ h₂
    have h₄ := TreeR.converges_add h₃ h₃
    rw [mul_zero,add_zero,add_zero] at h₄
    exact h₄

end CNNA.PrefixRadius
