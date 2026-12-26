import Phase3_0262.CR03c95fa5Preparation
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.MemoryGeometry CNNA.SourcePreparation

namespace CNNA.BankExtraction

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports)
local notation "U" => cl104U p c.g.first c.k
local notation "W" => spare p c
local notation "P" => r174PlaneProjection p U W
local notation "Q" => r174PlaneComplement p U W

private theorem basis : r170OrthonormalFrame p U W :=
  ⟨cl104_gUU p c.g.first c.k, spare_unit p c, spare_bank p c⟩

def route (x y : V p) := A p (Q y) (P x)

theorem split_id (x : V p) : route p c x x = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [route,r174PlaneComplement,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_difference_right,LocalStar.sub_add_cancel']

theorem perpendicular (x y : V p) : B p (Q x) (P y) = 𝟘 :=
    r174Complement_frame p U W x (basis p c) _ _

theorem route_pair (x y u v : V p) :
    B p (route p c x y) (route p c u v) = B p (Q y) (Q v) + B p (P x) (P u) := by
    rw [route,route,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,perpendicular,omegaHaarCompletion_pair_comm p (P x) (Q v),
        perpendicular,add_zero,zero_add]

theorem decomposition (x y : V p) : B p x y = B p (Q x) (Q y) + B p (P x) (P y) := by
    have h := route_pair p c x x y y
    rw [split_id,split_id] at h
    exact h

theorem route_bank (x y : V p) : P (route p c x y) = P x := by
    obtain ⟨h₁,h₂⟩ := r174Complement_coord p U W y (basis p c)
    obtain ⟨h₃,h₄⟩ := r174Frame_coord p U W (basis p c) (B p x U) (B p x W)
    unfold route r174PlaneProjection
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,h₁,h₂,h₃,h₄,zero_add,zero_add]

theorem route_complement (x y : V p) : Q (route p c x y) = Q y := by
    change D p (route p c x y) (P (route p c x y)) = Q y
    rw [route_bank]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,route,omegaHaarCompletion_pair_add_right,
        add_assoc,add_neg_cancel,add_zero]

def swap (z : V p × V p) := (route p c z.1 z.2,route p c z.2 z.1)

theorem involution (z : V p × V p) : swap p c (swap p c z) = z := by
    have h (x y : V p) : route p c (route p c x y) (route p c y x) = x := by
        change A p (Q (route p c y x)) (P (route p c x y)) = x
        rw [route_complement,route_bank]
        exact split_id p c x
    exact Prod.ext (h _ _) (h _ _)

def pairing (z w : V p × V p) := B p z.1 w.1 + B p z.2 w.2

theorem conservative (z w : V p × V p) :
    pairing p (swap p c z) (swap p c w) = pairing p z w := by
    simp only [pairing,swap,route_pair]
    rw [decomposition p c z.1 w.1,decomposition p c z.2 w.2]
    rw [add_assoc, ← add_assoc (B p (P z.1) (P w.1)),add_comm (B p (P z.1) (P w.1)),
        ← add_assoc,add_comm (B p (Q z.2) (Q w.2)),add_assoc]

theorem clean (x : V p) : swap p c (x,Z p) = (P x,Q x) := by
    have hz : P (Z p) = Z p := by
        simp only [r174PlaneProjection,omegaHaarCompletion_pair_zero_left,r169Frame,
            omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    have hq : Q (Z p) = Z p :=
        (omegaHaarCompletion_difference_zero_iff p _ _).mpr hz.symm
    simp only [swap,route,hz,hq,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

variable (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "I" => UnaryPath.iterate
local notation "L" => BlindPrefix.sample p c b t weak
local notation "M" => MemoryGeometry.ray p c b t
local notation "J" => MovingFrame.member p c b t weak o
local notation "H" => Recognized p c b t weak
local notation "Y" => residual p c b t weak

theorem prepared (x : V p) : J (P x) := ⟨B p x U,B p x W,rfl⟩

theorem fixed_iff (x : V p) : J x ↔ P x = x := by
    constructor
    · rintro ⟨l,k,hk⟩
      change x = r169Frame p U W l k at hk
      obtain ⟨hl,hr⟩ := r174Frame_coord p U W (basis p c) l k
      rw [hk,r174PlaneProjection,hl,hr]
    · intro he
      exact he ▸ prepared p c b t weak x

theorem complement_iff (x : V p) : J x ↔ Q x = Z p := by
    rw [fixed_iff,r174PlaneComplement,omegaHaarCompletion_difference_zero_iff]
    exact eq_comm

theorem auxiliary_iff (x y : V p) : J (route p c x y) ↔ J y := by
    rw [complement_iff,route_complement,complement_iff]

theorem auxiliary_error (x y : V p) :
    r73HaarSqDist p (route p c x y) (P x) = B p (Q y) (Q y) := by
    have he := route_complement p c x y
    change D p (route p c x y) (P (route p c x y)) = Q y at he
    rw [route_bank] at he
    rw [r73HaarSqDist,he,omegaHaarCompletion_pair_self]

def advance (z : V p × V p) := (F z.1,F z.2)
def step (z : V p × V p) := swap p c (advance p c b t weak (swap p c z))
def undo (z : V p × V p) := swap p c (G (swap p c z).1,G (swap p c z).2)
local notation "T" => step p c b t weak
local notation "Tinv" => undo p c b t weak

theorem reversible (ht : (𝟙+r)*t=𝟙) (z : V p × V p) :
    Tinv (T z) = z ∧ T (Tinv z) = z := by
    have h₁ (x : V p) := (MemoryLaw.reversible p c b t ht weak x).1
    have h₂ (x : V p) := (MemoryLaw.reversible p c b t ht weak x).2
    simp only [step,undo,advance,involution,h₁,h₂,and_self]
    exact involution p c z

theorem step_pair (ht : (𝟙+r)*t=𝟙) (z w : V p × V p) :
    pairing p (T z) (T w) = pairing p z w := by
    rw [step,step,conservative]
    change B p (F (swap p c z).1) (F (swap p c w).1) +
        B p (F (swap p c z).2) (F (swap p c w).2) = _
    rw [MemoryLaw.pair p c b t ht,MemoryLaw.pair p c b t ht]
    exact conservative p c z w

theorem channels (z : V p × V p) (n : TreeN) :
    swap p c (I T n z) = (I F n (swap p c z).1,I F n (swap p c z).2) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change swap p c (T (I T n z)) = (F (I F n (swap p c z).1),F (I F n (swap p c z).2))
        rw [step,involution,ih]
        rfl

theorem transport (x : V p) (n : TreeN) :
    swap p c (I T n (x,Z p)) = (I F n (P x),I F n (Q x)) := by
    rw [channels,clean]

theorem transport_budget (ht : (𝟙+r)*t=𝟙) (x : V p) (n : TreeN) :
    B p (I F n (Q x)) (I F n (P x)) = 𝟘 ∧
    B p (I F n (Q x)) (I F n (Q x)) + B p (I F n (P x)) (I F n (P x)) = B p x x := by
    simp only [cl104_iterate_pair p F (MemoryLaw.pair p c b t ht weak)]
    exact ⟨perpendicular p c x x,(decomposition p c x x).symm⟩

def output (x : V p) (n i : TreeN) :=
    PairedRadiation.atOut p c (swap p c (I T n (x,Z p))).1 i
local notation "O" => output p c b t weak

theorem actual (x : V p) (n i : TreeN) : O x n i = L (P x) n i := by
    rw [output,transport]
    rfl

theorem certificate (x : V p) (d : Bool) :
    O x (s o) o = L (M d) (s o) o ↔ P x = M d := by
    rw [actual]
    exact recognized_iff p c b t weak d (P x) (prepared p c b t weak x)

theorem normalized_iff (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool) (hx : B p x x = 𝟙) :
    O x (s o) o = L (M d) (s o) o ↔ x = M d := by
    rw [certificate]
    constructor
    · intro he
      have hh : B p (P x) (P x) = B p x x := by
          rw [he,hx,MemoryLaw.ray_unit p c b t ht d]
      exact (MovingSupport.projection_exact p U W x (basis p c) hh).trans he
    · intro he
      subst x
      apply (fixed_iff p c b t weak _).mp
      cases d
      · exact ⟨𝟙,𝟘,(r169Frame_first p U W).symm⟩
      · exact ⟨t*(cl104A b+cl104A b),t*(cl104Beta b*cl104Beta b),rfl⟩

theorem protected_use (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool)
    (h : O x (s o) o = L (M d) (s o) o) :
    (∀ k, O x (k+s o) k = L (M d) (s o) o) ∧
    (∀ m, B p (Y (P x) d m) (Y (P x) d m) = cl104Pow r m * cl104Pow r m ∧
        𝟘 < B p (Y (P x) d m) (Y (P x) d m) ∧
        L (Y (P x) d m) (s m) o = O x (s m) o ∧ O x (s m) o ≠ (𝟘,𝟘)) := by
    rw [actual] at h
    obtain ⟨ha,hb⟩ := recognized_with_use p c b t weak ht (P x) d (prepared p c b t weak x) h
    refine ⟨fun k => (actual p c b t weak x _ _).trans (ha k),?_⟩
    intro m
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hb m
    rw [actual]
    exact ⟨h₁,h₂,h₃,h₃ ▸ h₄⟩

local notation "S" => omegaHaarCompletion_scale
local notation "R" => PairedRadiation.atOut p c
local notation "Dpow" => cl104Pow r
local notation "ord" => FeedbackLaw.orders weak
local notation "tr" => MemoryLaw.train p c b

def run (x : V p) (n : TreeN) := I T n (P x,Z p)
local notation "runAt" => run p c b t weak

private theorem fixed_bank (x : V p) : P (P x) = P x :=
    (fixed_iff p c o 𝟘 false _).mp (prepared p c o 𝟘 false _)

private theorem blank_bank (x : V p) : Q (P x) = Z p :=
    (complement_iff p c o 𝟘 false _).mp (prepared p c o 𝟘 false _)

theorem run_split (x : V p) (n : TreeN) :
    runAt x n = (P (I F n (P x)), Q (I F n (P x))) := by
    have hz : I F n (Z p) = Z p := by
        induction n with
        | nil => rfl
        | cons e n ih =>
          cases e
          change F (I F n (Z p)) = Z p
          rw [ih,MemoryLaw.linear_zero]
    have h := transport p c b t weak (P x) n
    rw [fixed_bank,blank_bank,hz] at h
    have hh := congrArg (swap p c) h
    rw [involution,clean] at hh
    exact hh

theorem three_budget (ht : (𝟙+r)*t=𝟙) (x : V p) (n : TreeN) :
    B p (I F n (Q x)) (I F n (Q x)) +
      (B p (runAt x n).2 (runAt x n).2 + B p (runAt x n).1 (runAt x n).1) = B p x x := by
    rw [run_split]
    exact (congrArg (fun u => B p (I F n (Q x)) (I F n (Q x)) + u)
        (decomposition p c (I F n (P x)) (I F n (P x))).symm).trans
        (transport_budget p c b t weak ht x n).2

theorem record_exact (x : V p) (n j : TreeN) : R (runAt x n).2 j = O x n j := by
    rw [run_split,actual,BlindPrefix.sample]
    let z := I F n (P x)
    change R (Q z) j = R z j
    have h : R (P z) j = (𝟘,𝟘) :=
        MovingFrame.silent p c b t weak j (B p z U,B p z W)
    have h₁ : B p (ffLateralOut p c.g.first (s j)) (P z) = 𝟘 := congrArg Prod.fst h
    have h₂ : B p (ffLateralOut p c.g.second (s j)) (P z) = 𝟘 := congrArg Prod.snd h
    simp only [PairedRadiation.atOut,r174PlaneComplement,omegaHaarCompletion_pair_difference_right,
        h₁,h₂,neg_zero,add_zero]

theorem record_shift (ht : (𝟙+r)*t=𝟙) (x : V p) (m i : TreeN) :
    R (runAt x (i+m)).2 i = R (runAt x m).2 o := by
    rw [record_exact,record_exact,actual,actual,BlindPrefix.shifted p c b t weak ht]

private theorem bank_scaled (d : Bool) (u : K) : P (S p u (M d)) = S p u (M d) := by
    apply (fixed_iff p c b t false _).mp
    cases d
    · refine ⟨u,𝟘,?_⟩
      change S p u U = r169Frame p U W u 𝟘
      rw [r169Frame,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    · refine ⟨u*(t*(cl104A b+cl104A b)),u*(t*(cl104Beta b*cl104Beta b)),?_⟩
      change S p u (r169Frame p U W _ _) = r169Frame p U W _ _
      rw [r169Frame,omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,
          omegaHaarCompletion_scale_mul,r169Frame]

private theorem train_split (z : V p) (hz : P z = z) (d : TreeN → Bool) (n : TreeN) :
    P (A p z (tr d n o)) = z ∧ Q (A p z (tr d n o)) = tr d n o := by
    obtain ⟨h₁,h₂⟩ := MemoryLaw.disjoint p c b d n o
    have hp : P (A p z (tr d n o)) = z := by
        unfold r174PlaneProjection
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_comm p (tr d n o) U,
            omegaHaarCompletion_pair_comm p (tr d n o) W,h₁,h₂,add_zero,add_zero]
        exact hz
    refine ⟨hp,?_⟩
    rw [r174PlaneComplement,hp]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_comm (B p w z),add_assoc,add_neg_cancel,add_zero]

theorem actual_ports (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool)
    (h : R (runAt x (s o)).2 o = L (M d) (s o) o) (n : TreeN) :
    runAt x n = (S p (Dpow n) (M (ord d n)),tr (ord d) n o) := by
    rw [record_exact,certificate] at h
    rw [run_split,h,OrbitShift.forward_ray,MemoryLaw.unrolled p c b t ht]
    have hh := train_split p c b _ (bank_scaled p c b t (ord d n) (Dpow n)) (ord d) n
    exact Prod.ext hh.1 hh.2

theorem reusable_energy (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool)
    (h : R (runAt x (s o)).2 o = L (M d) (s o) o) (n : TreeN) :
    B p (runAt x n).1 (runAt x n).1 = Dpow n * Dpow n ∧
        𝟘 < B p (runAt x n).1 (runAt x n).1 := by
    have hh : B p (runAt x n).1 (runAt x n).1 = Dpow n * Dpow n := by
        rw [actual_ports p c b t weak ht x d h]
        change B p (S p (Dpow n) _) (S p (Dpow n) _) = _
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
            MemoryLaw.ray_unit p c b t ht,mul_one]
    rw [hh]
    have hp := residual_positive p c b t weak ht d n
    rw [residual_energy p c b t weak ht] at hp
    exact ⟨rfl,hp⟩

theorem next_pulse (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool)
    (h : R (runAt x (s o)).2 o = L (M d) (s o) o) (n : TreeN) :
    R (F (runAt x n).1) o = R (runAt x (s n)).2 o ∧
        R (F (runAt x n).1) o ≠ (𝟘,𝟘) := by
    have he : O x (s o) o = L (M d) (s o) o := (record_exact p c b t weak x _ _).symm.trans h
    have hp := ((protected_use p c b t weak ht x d he).2 n).2.2.2
    rw [record_exact,actual_ports p c b t weak ht x d h]
    suffices h₁ : R (F (S p (Dpow n) (M (ord d n)))) o = O x (s n) o from
        ⟨h₁,fun hz => hp (h₁.symm.trans hz)⟩
    rw [actual,(certificate p c b t weak x d).mp he,BlindPrefix.sample,
        OrbitShift.forward_ray]
    change R (F (S p (Dpow n) (M (ord d n)))) o = MemorySpectrum.pulse p c b t weak d n
    rw [MemoryLaw.linear_scale,MemorySpectrum.pulse_shape p c b t ht,PaperFNativeSampling.creal_scale,
        ← BankPath.fresh p c b t ht weak (ord d n)]
    simp only [PairedRadiation.atOut,omegaHaarCompletion_pair_scale_right]

    rfl

theorem unprepared_orbit :
    ∃ x : V p, B p x x = 𝟙 ∧ ∀ n : TreeN, ¬ J (I F n x) := by
    refine ⟨PairedRadiation.write p c o (𝟙,𝟘),?_,?_⟩
    · rw [PairedRadiation.read_pair,PairedRadiation.read_write]
      exact (congrArg (fun y : K => 𝟙*𝟙 + y) (zero_mul 𝟘)).trans
        ((add_zero _).trans (one_mul _))
    intro n h
    rw [OrbitShift.forward_write] at h
    obtain ⟨u,v,hv⟩ := h
    have hh := MovingFrame.silent p c b t weak n (u,v)
    change R (r169Frame p U W u v) n = (𝟘,𝟘) at hh
    change PairedRadiation.write p c n (𝟙,𝟘) = r169Frame p U W u v at hv
    rw [← hv,PairedRadiation.read_write] at hh
    exact r171Positive_ne_zero _ zero_lt_one (congrArg Prod.fst hh)

theorem delayed_edit_rejected (ht : (𝟙+r)*t=𝟙) (d : Bool) (k : TreeN) :
    ∃ x : V p, B p x x = 𝟙 ∧ MovingSupport.Joint p c b t weak x ∧
        (∀ n, TreeN.PathLE n (s k) → ∀ i, L x n i = L (M d) n i) ∧
        (∀ n i, r173RotationNorm (L x n i) = r173RotationNorm (L (M d) n i)) ∧
        L x (s (s k)) o ≠ L (M d) (s (s k)) o ∧
        R (runAt x (s o)).2 o ≠ L (M d) (s o) o := by
    obtain ⟨x,_,hu,hj,hp,ha,hl⟩ := admitted_excludes_delayed_edit p c b t weak ht d k
    refine ⟨x,hu,hj,hp,ha,hl,?_⟩
    intro he
    rw [record_exact,normalized_iff p c b t weak ht x d hu] at he
    exact hl (congrArg (fun z => L z (s (s k)) o) he)

private theorem projected_pair (x y : V p) : B p (P x) y = B p x (P y) := by
    have h₁ := perpendicular p c x y
    have h₂ := perpendicular p c y x
    rw [r174PlaneComplement,omegaHaarCompletion_pair_difference_left] at h₁ h₂
    exact (omegaHaarCompletion_pair_comm p (P x) y).trans
        ((eq_of_add_neg_eq_zero h₂).trans ((omegaHaarCompletion_pair_comm p (P y) (P x)).trans
        (eq_of_add_neg_eq_zero h₁).symm))

private theorem order_gram (ht : (𝟙+r)*t=𝟙) (n : TreeN) (d e : Bool) :
    B p (M (ord d n)) (M (ord e n)) = B p (M d) (M e) := by
    have h (i j : Bool) :
        B p (M (FeedbackLaw.follow weak i)) (M (FeedbackLaw.follow weak j)) = B p (M i) (M j) := by
        cases weak
        · rfl
        cases i <;> cases j
        · exact (MemoryLaw.ray_unit p c b t ht true).trans (MemoryLaw.ray_unit p c b t ht false).symm
        · exact omegaHaarCompletion_pair_comm p _ _
        · exact omegaHaarCompletion_pair_comm p _ _
        · exact (MemoryLaw.ray_unit p c b t ht false).trans (MemoryLaw.ray_unit p c b t ht true).symm
    induction n with
    | nil => rfl
    | cons hd n ih =>
        cases hd
        exact (h (ord d n) (ord e n)).trans ih

private def gramAt (n : TreeN) (x y : V p) := B p (P (I F n x)) (P (I F n y))
local notation "gAt" => gramAt p c b t weak

private theorem ray_gram (ht : (𝟙+r)*t=𝟙) (n : TreeN) (d e : Bool) :
    gAt n (M d) (M e) = (Dpow n * Dpow n) * B p (M d) (M e) := by
    have h (i : Bool) : P (I F n (M i)) = S p (Dpow n) (M (ord i n)) := by
        rw [OrbitShift.forward_ray,MemoryLaw.unrolled p c b t ht]
        exact (train_split p c b _ (bank_scaled p c b t (ord i n) (Dpow n)) (ord i) n).1
    rw [gramAt,h d,h e,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        order_gram p c b t weak ht,mul_assoc]

private theorem linear_gram (n : TreeN) (l k : K) (y : V p) :
    gAt n (r169Frame p U W l k) y = l*gAt n U y + k*gAt n W y := by
    unfold gramAt
    rw [projected_pair,projected_pair p c (I F n U),projected_pair p c (I F n W),r169Frame,
        cl104_iterate_add p F (MemoryLaw.linear_add p c b t weak),
        cl104_iterate_scale p F (MemoryLaw.linear_scale p c b t weak),
        cl104_iterate_scale p F (MemoryLaw.linear_scale p c b t weak),
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left]

private theorem extend_gram (ht : (𝟙+r)*t=𝟙) (n : TreeN) (x y : V p)
    (h : ∀ d, gAt n (M d) y = (Dpow n * Dpow n) * B p (M d) y) :
    gAt n (P x) y = (Dpow n * Dpow n) * B p (P x) y := by
    let a := Dpow n * Dpow n
    let l := t*(cl104A b + cl104A b)
    let k := t*(cl104Beta b * cl104Beta b)
    have hu : gAt n U y = a * B p U y := h false
    have hframe (u v : K) :
        a * B p (r169Frame p U W u v) y = u * (a * B p U y) + v * (a * B p W y) := by
        rw [r169Frame_pair_left,left_distrib,← mul_assoc,← mul_assoc a v,
            mul_comm a u,mul_comm a v,mul_assoc,mul_assoc v]
    have hw : gAt n W y = a * B p W y := by
        have hh : gAt n (r169Frame p U W l k) y = a * B p (r169Frame p U W l k) y := h true
        rw [linear_gram,hframe,hu] at hh
        exact TreeR.mul_left_cancel_of_ne (BankPath.sine_ne b t ht) (add_left_cancel hh)
    change gAt n (P x) y = a * B p (P x) y
    rw [r174PlaneProjection,linear_gram,hframe,hu,hw]

theorem all_directions (ht : (𝟙+r)*t=𝟙) (x y : V p) (n : TreeN) :
    B p (runAt x n).1 (runAt y n).1 = (Dpow n * Dpow n) * B p (P x) (P y) := by
    rw [run_split,run_split]
    apply extend_gram p c b t weak ht n x (P y)
    intro d
    rw [omegaHaarCompletion_pair_comm p (M d) (P y),gramAt,omegaHaarCompletion_pair_comm]
    exact extend_gram p c b t weak ht n y (M d) (fun e => ray_gram p c b t weak ht n e d)

theorem positive_iff (ht : (𝟙+r)*t=𝟙) (x : V p) (n : TreeN) :
    𝟘 < B p (runAt x n).1 (runAt x n).1 ↔ 𝟘 < B p (P x) (P x) := by
    have hp := residual_positive p c b t weak ht false n
    rw [residual_energy p c b t weak ht] at hp
    rw [all_directions p c b t weak ht]
    constructor
    · intro h
      rcases TreeR.apart_of_apart_mul_right (Or.inr h : RApart (Dpow n * Dpow n * B p (P x) (P x)) 𝟘) with hneg|hpos
      · exact False.elim (TreeR.not_lt_of_le (omegaHaarCompletion_pair_nonneg p _) hneg)
      · exact hpos
    · exact TreeR.mul_pos hp

local notation "q" => cl104Beta b
local notation "a" => cl104A b
local notation "ρ" => r173RotationNorm
local notation "κ" => (q*q + (a*q)*(a*q))

theorem first_energy (x : V p) :
    ρ (R (runAt x (s o)).2 o) = κ * B p (P x) (P x) := by
    let u : r173RotationCoord := (B p x U,B p x W)
    have h : F (P x) = MovingFrame.embed p c b t weak (s o) u :=
        MovingFrame.transport p c b t weak o u
    have e : B p (P x) (P x) = ρ u := by
        have hf := basis p c
        rw [r174PlaneProjection,r169Frame_pair p U W 𝟙 𝟙 hf.1 hf.2.1 hf.2.2,one_mul,one_mul]
        rfl
    rw [record_exact,actual]
    change ρ (R (F (P x)) o) = _
    rw [h,MovingFrame.fresh,r173Rotation_norm_mul,e]
    rfl

theorem early_budget (ht : (𝟙+r)*t=𝟙) (x : V p) (n : TreeN) :
    κ * B p (runAt x n).1 (runAt x n).1 = (Dpow n * Dpow n) * ρ (R (runAt x (s o)).2 o) := by
    rw [first_energy,all_directions p c b t weak ht,← mul_assoc κ,
        mul_comm κ (Dpow n * Dpow n),mul_assoc (Dpow n * Dpow n) κ]

theorem early_positive_iff (ht : (𝟙+r)*t=𝟙) (x : V p) (n : TreeN) :
    𝟘 < ρ (R (runAt x (s o)).2 o) ↔ 𝟘 < B p (runAt x n).1 (runAt x n).1 := by
    rw [positive_iff p c b t weak ht,first_energy]
    constructor
    · intro h
      rcases TreeR.apart_of_apart_mul_right (Or.inr h : RApart (κ * B p (P x) (P x)) 𝟘) with hneg|hpos
      · exact False.elim (TreeR.not_lt_of_le (omegaHaarCompletion_pair_nonneg p _) hneg)
      · exact hpos
    · exact TreeR.mul_pos (PairSpectrum.shape_pos b)

theorem record_budget (ht : (𝟙+r)*t=𝟙) (x : V p) (n : TreeN) :
    B p (runAt x n).2 (runAt x n).2 + (Dpow n * Dpow n) * B p (P x) (P x) = B p (P x) (P x) := by
    rw [← all_directions p c b t weak ht x x n,run_split]
    exact (decomposition p c (I F n (P x)) (I F n (P x))).symm.trans
        (cl104_iterate_pair p F (MemoryLaw.pair p c b t ht weak) n _ _)

end CNNA.BankExtraction
