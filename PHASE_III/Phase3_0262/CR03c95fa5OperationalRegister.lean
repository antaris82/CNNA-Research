import Phase3_0262.CR03c95fa5Preparation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PairedRadiation CNNA.OrbitShift CNNA.MemoryLaw CNNA.SourcePreparation

namespace CNNA.OperationalRegister

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "R" => r173RotationNorm
local notation "I" => UnaryPath.iterate
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "L" => BlindPrefix.sample p c b t weak
local notation "M" => MemoryGeometry.ray p c b t
local notation "J" => MovingFrame.member p c b t weak o
local notation "O" => atOut p c
local notation "W" => write p c
local notation "Z" => ((𝟘,𝟘) : C)

def replace (x : V p) (u : C) : V p :=
    A p (A p x (S p (-𝟙) (W o (O x o)))) (W o u)

def exchange (z : V p × C) : V p × C := (replace p c z.1 z.2, O z.1 o)

def gram (z w : V p × C) : K := B p z.1 w.1 + (z.2.1*w.2.1 + z.2.2*w.2.2)

local notation "X" => exchange p c

theorem read_replace (x : V p) (u : C) : O (replace p c x u) o = u := by
    have ha (z w : V p) : O (A p z w) o = ((O z o).1+(O w o).1,(O z o).2+(O w o).2) := by
        simp only [atOut,omegaHaarCompletion_pair_add_right]
    have hn (z : V p) : O (S p (-𝟙) z) o = (-(O z o).1,-(O z o).2) := by
        simp only [atOut,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    rw [replace,ha,ha,hn,read_write,read_write]
    simp only [add_neg_cancel,zero_add]

theorem exchange_twice (z : V p × C) : X (X z) = z := by
    rcases z with ⟨x,u⟩
    refine Prod.ext ?_ (read_replace p c x u)
    change replace p c (replace p c x u) (O x o) = x
    rw [replace,read_replace]
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [replace,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        neg_mul,one_mul,add_assoc,add_neg_cancel,neg_add_cancel,add_zero]

theorem exchange_pair (z w : V p × C) : gram p (X z) (X w) = gram p z w := by
    have h (x y : V p) (u : C) : B p (replace p c x u) y =
        B p x y + -((O x o).1*(O y o).1+(O x o).2*(O y o).2) +
          (u.1*(O y o).1+u.2*(O y o).2) := by
        rw [replace,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_scale_left,neg_mul,one_mul,read_pair,read_pair]
    have mid (a b d e : K) : a + -b + d + -d + e + b = a + e := by
        rw [add_assoc (a + -b) d (-d),add_neg_cancel,add_zero,add_assoc (a + -b) e b,
            add_comm e b,← add_assoc,add_assoc a (-b) b,neg_add_cancel,add_zero]
    rcases z with ⟨x,u⟩
    rcases w with ⟨y,v⟩
    change B p (replace p c x u) (replace p c y v) +
        ((O x o).1*(O y o).1+(O x o).2*(O y o).2) = B p x y + (u.1*v.1+u.2*v.2)
    rw [h,read_replace,omegaHaarCompletion_pair_comm p x,h,omegaHaarCompletion_pair_comm p y x,
        mul_comm (O y o).1,mul_comm (O y o).2,mul_comm v.1,mul_comm v.2,
        mid]

theorem on_outputs (ht : (𝟙+r)*t=𝟙) (x : V p) (u : C) (k i : TreeN) :
    L (replace p c x u) k i = if k = i then u else L x k i := by
    have h := BlindPrefix.read_edit p c b t weak ht x o k i u
    rw [TreeN.zero_add] at h
    exact h

theorem on_bank (x : V p) (u : C) (k : TreeN) :
    BankPath.readBank p c (I F k (replace p c x u)) = BankPath.readBank p c (I F k x) := by
    simp only [replace,cl104_iterate_add p F (linear_add p c b t weak),
        cl104_iterate_scale p F (linear_scale p c b t weak),forward_write,
        BankPath.readBank,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        (bank_write p c k _).1,(bank_write p c k _).2,mul_zero,add_zero]



abbrev Clock := Sum TreeN TreeN
abbrev System := Clock × (V p × C)

def free (z : V p × C) : V p × C := (F z.1,z.2)
def back (z : V p × C) : V p × C := (G z.1,z.2)

local notation "U" => free p c b t weak
local notation "D" => back p c b t weak

def tick : System p → System p
    | (.inl [],z) => (.inr o,X (U z))
    | (.inl (_::n),z) => (.inl n,U z)
    | (.inr n,z) => (.inr (s n),U z)

def untick : System p → System p
    | (.inr [],z) => (.inl o,D (X z))
    | (.inr (_::n),z) => (.inr n,D z)
    | (.inl n,z) => (.inl (s n),D z)

local notation "T" => tick p c b t weak
local notation "H" => untick p c b t weak

theorem reversible_clock (ht : (𝟙+r)*t=𝟙) (w : System p) :
    H (T w) = w ∧ T (H w) = w := by
    have hu (z : V p × C) : D (U z) = z := Prod.ext (reversible p c b t ht weak z.1).1 rfl
    have hd (z : V p × C) : U (D z) = z := Prod.ext (reversible p c b t ht weak z.1).2 rfl
    rcases w with ⟨j,z⟩
    cases j with
    | inl n =>
      cases n with
      | nil =>
        change (Sum.inl o,D (X (X (U z)))) = (Sum.inl o,z) ∧ (Sum.inl o,U (D z)) = (Sum.inl o,z)
        rw [exchange_twice,hu,hd]
        exact ⟨rfl,rfl⟩
      | cons h n =>
        cases h
        exact ⟨congrArg (fun y => (Sum.inl (s n),y)) (hu z),congrArg (fun y => (Sum.inl (s n),y)) (hd z)⟩
    | inr n =>
      cases n with
      | nil =>
        change (Sum.inr o,D (U z)) = (Sum.inr o,z) ∧ (Sum.inr o,X (U (D (X z)))) = (Sum.inr o,z)
        rw [hu,hd,exchange_twice]
        exact ⟨rfl,rfl⟩
      | cons h n =>
        cases h
        exact ⟨congrArg (fun y => (Sum.inr (s n),y)) (hu z),congrArg (fun y => (Sum.inr (s n),y)) (hd z)⟩

theorem common_clock_pair (ht : (𝟙+r)*t=𝟙) (j : Clock) (z w : V p × C) :
    gram p (T (j,z)).2 (T (j,w)).2 = gram p z w := by
    have h : gram p (U z) (U w) = gram p z w := by
        change B p (F z.1) (F w.1) + _ = _
        rw [MemoryLaw.pair p c b t ht]
        rfl
    cases j with
    | inl n =>
        cases n with
        | nil => exact (exchange_pair p c (U z) (U w)).trans h
        | cons => exact h
    | inr => exact h

def arm (x : V p) (u : C) : System p := (.inl o,x,u)
def run (x : V p) (u : C) (k : TreeN) := (I T (s k) (arm p x u)).2
local notation "Y" => run p c b t weak

theorem trajectory (x : V p) (u : C) (k : TreeN) :
    I T (s k) (arm p x u) = (Sum.inr k,I F k (replace p c (F x) u),L x (s o) o) := by
    induction k with
    | nil => rfl
    | cons h k ih =>
        cases h
        exact congrArg T ih

theorem run_eq (x : V p) (u : C) (k : TreeN) :
    Y x u k = (I F k (replace p c (F x) u),L x (s o) o) :=
    congrArg Prod.snd (trajectory p c b t weak x u k)

theorem retained (x : V p) (u : C) (k : TreeN) : (Y x u k).2 = L x (s o) o :=
    congrArg Prod.snd (run_eq p c b t weak x u k)

theorem pairing (ht : (𝟙+r)*t=𝟙) (x y : V p) (u v : C) (k : TreeN) :
    gram p (Y x u k) (Y y v k) = gram p (x,u) (y,v) := by
    induction k with
    | nil => exact common_clock_pair p c b t weak ht (.inl o) (x,u) (y,v)
    | cons h k ih =>
        cases h
        change gram p (T (I T (s k) (arm p x u))).2 (T (I T (s k) (arm p y v))).2 = _
        rw [trajectory,trajectory,common_clock_pair p c b t weak ht]
        rw [run_eq,run_eq] at ih
        exact ih

theorem balance (ht : (𝟙+r)*t=𝟙) (x : V p) (k : TreeN) :
    B p (Y x Z k).1 (Y x Z k).1 + R (Y x Z k).2 = B p x x := by
    have h := pairing p c b t weak ht x x Z Z k
    change gram p (Y x Z k) (Y x Z k) = _
    rw [h]
    change B p x x + (𝟘 * 𝟘 + 𝟘 * 𝟘) = _
    rw [mul_zero,add_zero,add_zero]

theorem output (ht : (𝟙+r)*t=𝟙) (x : V p) (u : C) (k i : TreeN) :
    O (Y x u k).1 i = if k = i then u else L x (s k) i := by
    rw [run_eq]
    change L (replace p c (F x) u) k i = _
    rw [on_outputs p c b t weak ht,BlindPrefix.sample,BlindPrefix.sample,shift]

theorem bank_unchanged (x : V p) (u : C) (k : TreeN) :
    BankPath.readBank p c (Y x u k).1 = BankPath.readBank p c (I F (s k) x) := by
    rw [run_eq,shift]
    exact on_bank p c b t weak (F x) u k

theorem later (ht : (𝟙+r)*t=𝟙) (x : V p) (u : C) (k : TreeN) :
    O (Y x u (s k)).1 o = L x (s (s k)) o := by
    rw [output p c b t weak ht,ite_eq_right (TreeN.succ_ne_zero k)]

theorem identifies (ht : (𝟙+r)*t=𝟙) (x : V p) (hx : J x) (d : Bool) (k : TreeN) :
    (Y x Z k).2 = WeightedPair.shape b d ↔ x = M d := by
    rw [retained,← BankPath.fresh p c b t ht weak d]
    exact recognized_iff p c b t weak d x hx

theorem ray_body (ht : (𝟙+r)*t=𝟙) (d : Bool) :
    replace p c (F (M d)) Z = S p r (M (FeedbackLaw.follow weak d)) := by
    rw [replace,BankPath.fresh p c b t ht,on_ray p c b t ht]
    have hz : W o Z = omegaHaarCompletion_zero p := by
        simp only [write,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    rw [hz,omegaHaarCompletion_add_zero]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,add_assoc,
        add_neg_cancel,add_zero]

theorem ray_budget (ht : (𝟙+r)*t=𝟙) (d : Bool) (k : TreeN) :
    B p (Y (M d) Z k).1 (Y (M d) Z k).1 = r*r ∧ 𝟘 < r*r ∧
    r*r + R (Y (M d) Z k).2 = 𝟙 := by
    have h : B p (Y (M d) Z k).1 (Y (M d) Z k).1 = r*r := by
        rw [run_eq,ray_body p c b t weak ht]
        dsimp only
        rw [cl104_iterate_pair p F (MemoryLaw.pair p c b t ht weak),
            omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
            ray_unit p c b t ht,mul_one]
    have hp := (PaperFNativeSampling.native_outlet_survival_interval b).1
    exact ⟨h,TreeR.mul_pos hp hp,by rw [← h,balance p c b t weak ht,ray_unit p c b t ht]⟩

theorem usable (ht : (𝟙+r)*t=𝟙) (d : Bool) (k : TreeN) :
    O (Y (M d) Z (s k)).1 o = L (M d) (s (s k)) o ∧ O (Y (M d) Z (s k)).1 o ≠ Z := by
    rw [later p c b t weak ht]
    exact ⟨rfl,fun hz => BlindPrefix.pulse_asymmetry p c b t weak ht d (s k) (by rw [hz])⟩

theorem false_positive (ht : (𝟙+r)*t=𝟙) (d : Bool) (k : TreeN) :
    ∃ x : V p, ¬ J x ∧ B p x x = 𝟙 ∧ MovingSupport.Joint p c b t weak x ∧
        (∀ j, (Y x Z j).2 = WeightedPair.shape b d) ∧
        O (Y x Z (s k)).1 o ≠ O (Y (M d) Z (s k)).1 o := by
    obtain ⟨x,hx,he,hj,hp,_,hd⟩ := admitted_excludes_delayed_edit p c b t weak ht d k
    refine ⟨x,hx,he,hj,?_,by rw [later p c b t weak ht,later p c b t weak ht]; exact hd⟩
    intro j
    have hl := TreeN.le_add (s o) k
    rw [TreeN.succ_add,TreeN.zero_add] at hl
    rw [retained,hp _ hl]
    exact BankPath.fresh p c b t ht weak d

end CNNA.OperationalRegister
