import Phase3_0254.CR53d36368PortHolonomy

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.OrbitShift

namespace CNNA.FiniteTurns

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "bar" => r173RotationInv
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "a" => cl104A b
local notation "r" => (a*a)
local notation "T" => translate p c b t weak
local notation "D" => omegaHaarCompletion_difference
local notation "L" => ((𝟙,𝟘) : C)
local notation "H" => ((𝟘,𝟙) : C)

theorem frame (ht : (𝟙+r)*t=𝟙) (i j : TreeN) :
    r170OrthonormalFrame p (T i j L) (T i j H) := by
    simp only [r170OrthonormalFrame,wandering p c b t weak ht,ite_true,
        one_mul,zero_mul,zero_add,add_zero,and_self]

theorem as_frame (ht : (𝟙+r)*t=𝟙) (i j : TreeN) (v : C) :
    T i j v = r169Frame p (T i j L) (T i j H) v.1 v.2 := by
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        r169Frame_pair_left,r169Frame_pair_right,wandering p c b t weak ht,ite_true,
        one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero,add_neg_cancel,neg_zero]

def spin (q : C) (i j : TreeN) (x : V p) : V p :=
    r174AmbientRotation p (T i j L) (T i j H) q x

local notation "U" => spin p c b t weak

theorem on_mode (ht : (𝟙+r)*t=𝟙) (q : C) (i j : TreeN) (v : C) :
    U q i j (T i j v) = T i j (P q v) := by
    have hf := frame p c b t weak ht i j
    have hc := r174Frame_coord p _ _ hf v.1 v.2
    rw [as_frame p c b t weak ht i j v,spin,r174AmbientRotation_onFrame p _ _ hf,
        as_frame p c b t weak ht i j (P q v),r173RotationAction,hc.1,hc.2]
    rfl

theorem off_mode (ht : (𝟙+r)*t=𝟙) (q : C) (i j k : TreeN) (v : C)
    (h : i ≠ k) : U q k j (T i j v) = T i j v := by
    have he : j+i ≠ j+k := fun e => h (TreeN.add_left_cancel e)
    apply r174AmbientRotation_fixed_of_orthogonal
    · rw [wandering p c b t weak ht,ite_eq_right he]
    · rw [wandering p c b t weak ht,ite_eq_right he]

def sweep (q : C) (j : TreeN) : TreeN → V p → V p
    | [], x => x
    | _ :: m, x => U q m j (sweep q j m x)

local notation "W" => sweep p c b t weak

theorem beyond (ht : (𝟙+r)*t=𝟙) (q : C) (i j m : TreeN) (v : C)
    (h : TreeN.PathLE m i) : W q j m (T i j v) = T i j v := by
    induction m with
    | nil => rfl
    | cons hd m ih =>
        cases hd
        have hmi := TreeN.lt_of_succ_le h
        rw [sweep,ih (TreeN.le_of_lt hmi),off_mode p c b t weak ht q i j m v
            (Ne.symm (TreeN.ne_of_lt hmi))]

theorem within (ht : (𝟙+r)*t=𝟙) (q : C) (i j m : TreeN) (v : C)
    (h : TreeN.PathLT i m) : W q j m (T i j v) = T i j (P q v) := by
    induction m with
    | nil => exact (TreeN.not_lt_zero i h).elim
    | cons hd m ih =>
        cases hd
        rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ h) with e|e
        · subst i
          rw [sweep,beyond p c b t weak ht q m j m v (TreeN.le_refl m),
              on_mode p c b t weak ht]
        · rw [sweep,ih e,off_mode p c b t weak ht q i j m _ (TreeN.ne_of_lt e)]

theorem sweep_pair (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (j m : TreeN) (x y : V p) : B p (W q j m x) (W q j m y) = B p x y := by
    induction m with
    | nil => rfl
    | cons hd m ih =>
        rw [sweep,sweep,spin,spin,r174AmbientRotation_pair p _ _ _ _
            (frame p c b t weak ht m j) q hq,ih]

theorem pullback (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (j m : TreeN) (z : V p) : ∃ w, ∀ x, B p z (W q j m x) = B p w x := by
    induction m generalizing z with
    | nil => exact ⟨z,fun _ => rfl⟩
    | cons hd m ih =>
        obtain ⟨w,hw⟩ := ih (U (bar q) m j z)
        have hf := frame p c b t weak ht m j
        refine ⟨w,fun x => ?_⟩
        rw [sweep,← hw,spin,spin,← r174AmbientRotation_pair p _ _ z _ hf
            (bar q) (r173Rotation_inv_unit q hq),
            r174AmbientRotation_inverse p _ _ _ hf q hq]

theorem sweep_add (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (j m : TreeN) (x y : V p) : W q j m (A p x y) = A p (W q j m x) (W q j m y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    obtain ⟨w,hw⟩ := pullback p c b t weak ht q hq j m z
    rw [hw,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hw,hw]

theorem sweep_difference (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (j m : TreeN) (x y : V p) : W q j m (D p x y) = D p (W q j m x) (W q j m y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    obtain ⟨w,hw⟩ := pullback p c b t weak ht q hq j m z
    rw [hw,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,hw,hw]

theorem sweep_scale (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (j m : TreeN) (k : K) (x : V p) : W q j m (S p k x) = S p k (W q j m x) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    obtain ⟨w,hw⟩ := pullback p c b t weak ht q hq j m z
    rw [hw,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,hw]

theorem commute (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q) (d : C)
    (j m : TreeN) (x : V p) : W q j m (U d m j x) = U d m j (W q j m x) := by
    have hf := beyond p c b t weak ht q m j m
    have hb (v : C) : B p (W q j m x) (T m j v) = B p x (T m j v) := by
        rw [← sweep_pair p c b t weak ht q hq j m x (T m j v),hf v (TreeN.le_refl _)]
    unfold spin r174AmbientRotation r174PlaneComplement r174PlaneProjection r173RotationAction r169Frame
    simp only [sweep_add p c b t weak ht q hq,sweep_difference p c b t weak ht q hq,
        sweep_scale p c b t weak ht q hq,hf L (TreeN.le_refl _),hf H (TreeN.le_refl _),hb]

theorem sweep_product (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q) (d : C)
    (j m : TreeN) (x : V p) : W q j m (W d j m x) = W (P q d) j m x := by
    induction m with
    | nil => rfl
    | cons hd m ih =>
        rw [sweep,sweep,sweep,commute p c b t weak ht q hq,ih]
        exact r174AmbientRotation_comp p _ _ _ (frame p c b t weak ht m j) q d

def turn (q : C) (n : TreeN) (x : V p) : V p := W q n (s (n+n)) x

local notation "R" => turn p c b t weak

theorem pair (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (n : TreeN) (x y : V p) : B p (R q n x) (R q n y) = B p x y :=
    sweep_pair p c b t weak ht q hq n (s (n+n)) x y

theorem add (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (n : TreeN) (x y : V p) : R q n (A p x y) = A p (R q n x) (R q n y) :=
    sweep_add p c b t weak ht q hq n (s (n+n)) x y

theorem scale (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (n : TreeN) (k : K) (x : V p) : R q n (S p k x) = S p k (R q n x) :=
    sweep_scale p c b t weak ht q hq n (s (n+n)) k x

theorem product (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q) (d : C)
    (n : TreeN) (x : V p) : R q n (R d n x) = R (P q d) n x :=
    sweep_product p c b t weak ht q hq d n (s (n+n)) x

theorem identity (n : TreeN) (x : V p) : R r173RotationOne n x = x := by
    have h (m : TreeN) : W r173RotationOne n m x = x := by
        induction m with
        | nil => rfl
        | cons hd m ih => rw [sweep,ih,spin,r174AmbientRotation_one]
    exact h (s (n+n))

theorem inverse (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (n : TreeN) (x : V p) : R (bar q) n (R q n x) = x := by
    rw [product p c b t weak ht (bar q) (r173Rotation_inv_unit q hq),
        r173Rotation_mul_comm,r173Rotation_mul_inv q hq,identity]

theorem fixed_normal (q : C) (n : TreeN) (x : V p)
    (h : ∀ i j v, B p x (T i j v) = 𝟘) : R q n x = x := by
    have e (m : TreeN) : W q n m x = x := by
        induction m with
        | nil => rfl
        | cons hd m ih =>
            rw [sweep,ih]
            exact r174AmbientRotation_fixed_of_orthogonal p _ _ x q (h m n L) (h m n H)
    exact e (s (n+n))

theorem orbit (ht : (𝟙+r)*t=𝟙) (q : C) (i j n : TreeN)
    (hi : TreeN.PathLE i n) (hj : TreeN.PathLE j n) (v : C) :
    R q n (T i j v) = T i j (P q v) := by
    obtain ⟨k,hk⟩ := TreeN.exists_of_le (TreeN.le_trans hj (TreeN.le_add n i))
    rw [same_index p c b t weak ht i j k n v hk,
        same_index p c b t weak ht i j k n (P q v) hk]
    apply within p c b t weak ht q
    apply TreeN.lt_succ_of_le
    apply TreeN.le_trans _ (TreeN.add_le_add_left n hi)
    rw [hk,TreeN.add_comm j k]
    exact TreeN.le_add _ _

theorem eventual (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    {x y : V p} (h : PortHolonomy.Acts p c b t weak q x y) :
    ∃ k, ∀ n, TreeN.PathLE k n → R q n x = y := by
    induction h with
    | zero =>
        exact ⟨o,fun n _ => fixed_normal p c b t weak q n _
            (fun _ _ _ => omegaHaarCompletion_pair_zero_left p _)⟩
    | mode i j v =>
        exact ⟨TreeN.maxN i j,fun n hn => orbit p c b t weak ht q i j n
            (TreeN.le_trans (TreeN.le_maxN_left _ _) hn)
            (TreeN.le_trans (TreeN.le_maxN_right _ _) hn) v⟩
    | add _ _ h₁ h₂ =>
        obtain ⟨i,hi⟩ := h₁
        obtain ⟨j,hj⟩ := h₂
        refine ⟨TreeN.maxN i j,fun n hn => ?_⟩
        rw [add p c b t weak ht q hq,hi n (TreeN.le_trans (TreeN.le_maxN_left _ _) hn),
            hj n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)]
    | scale k _ ih =>
        obtain ⟨i,hi⟩ := ih
        refine ⟨i,fun n hn => ?_⟩
        rw [scale p c b t weak ht q hq,hi n hn]

end CNNA.FiniteTurns
