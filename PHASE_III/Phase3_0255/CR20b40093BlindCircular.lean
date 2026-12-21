import Phase3_0255.CR20b40093BlindPrefix
import Phase3_0254.CR53d36368HelicityTest

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.LoopCharacters CNNA.PhasePackets CNNA.BlindPrefix

namespace CNNA.BlindCircular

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
local notation "O" => ((𝟘,𝟘) : C)
local notation "h" => c109Half
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "T" => OrbitShift.translate p c b t weak
local notation "J" => MovingSupport.Joint p c b t weak
local notation "L" => sample p c b t weak
local notation "E" => edit p c b t weak

def spin (d : Bool) : Plane := ((h,𝟘),(𝟘,if d then h else -h))
def pilot : Plane := ((h,h),O)

theorem spin_is (d : Bool) : spin d = times (h,𝟘) (circular d) := by
    cases d <;> simp only [spin,circular,times,ite_true,Bool.false_eq_true,ite_false,
        mul_zero,neg_zero,mul_neg,mul_one,zero_add,add_zero]

theorem spin_channels (d : Bool) :
    channels (spin d) = if d then (O,r173RotationOne) else (r173RotationOne,O) := by
    cases d <;> simp only [spin,channels,ite_true,Bool.false_eq_true,ite_false,neg_neg,
        r173RotationOne,neg_zero,add_zero,c109_half_double,add_neg_cancel]

theorem spin_hand (d : Bool) : handed d (spin d) ∧ ¬ handed (!d) (spin d) := by
    have hn : r173RotationOne ≠ O := fun e => r171Positive_ne_zero _ zero_lt_one (congrArg Prod.fst e)
    cases d <;> simp only [handed,spin_channels,ite_true,Bool.false_eq_true,ite_false,hn,
        Bool.not_true,Bool.not_false,not_false_eq_true,and_self]

theorem spin_action (d : Bool) (q : C) :
    rotate q (spin d) = times (PortHolonomy.orient d q) (spin d) := by
    cases d
    · exact plus_eigen _ _ (spin_hand false).1
    · exact minus_eigen _ _ (spin_hand true).1

theorem half_sq : h*h+h*h=h := by rw [← left_distrib,c109_half_double,mul_one]

theorem spin_size (d : Bool) : size (spin d) = h := by
    cases d <;> simp only [spin,size,r173RotationNorm,ite_true,Bool.false_eq_true,
        ite_false,neg_mul_neg,mul_zero,zero_add,add_zero,half_sq]

theorem pilot_size : size pilot = h := by
    simp only [pilot,size,r173RotationNorm,mul_zero,add_zero,half_sq]

def power (z : Plane) (u v : C) :=
    R (u.1*z.1.1 + u.2*z.1.2 + -(v.1*z.2.1 + v.2*z.2.2),
       v.1*z.1.1 + v.2*z.1.2 + (u.1*z.2.1 + u.2*z.2.2))

theorem expand (x y : K) :
    (x+y)*(x+y) = (x*x+y*y) + (x*y+x*y) := by
    rw [right_distrib,left_distrib,left_distrib,mul_comm y x,add_comm (x*y) (y*y),add_add_add_comm]

theorem polarized (x y : K) :
    (x+y)*(x+y) + -((x + -y)*(x + -y)) = (x*y+x*y)+(x*y+x*y) := by
    rw [expand,expand,neg_mul_neg,mul_neg,← neg_add,neg_add,neg_neg,add_add_add_comm,
        add_neg_cancel,zero_add]

theorem equality (a b' d e : K) :
    R (a+e,d + -b') = R (a + -e,d+b') ↔ a*e = d*b' := by
    have hh : ∀ x y z w : K, x+y = z+w ↔ x + -z = w + -y := by
        intro x y z w
        constructor
        · intro hx
          apply (add_right_cancel (c := z+y))
          rw [add_add_add_comm x (-z) z y,add_add_add_comm w (-y) z y,neg_add_cancel,add_zero]
          rw [add_assoc x,← add_assoc z,add_neg_cancel,zero_add,hx,add_comm w z]
        · intro hx
          apply (add_right_cancel (c := -z + -y))
          rw [add_add_add_comm x y (-z) (-y),add_neg_cancel,add_zero,
              add_add_add_comm z w (-z) (-y),add_neg_cancel,zero_add,hx]
    rw [r173RotationNorm,r173RotationNorm,hh,polarized,polarized]
    constructor
    · intro he
      have hh' := congrArg (fun x : K => TreeR.ofQ omegaHalfQ * x) he
      rw [half_double,half_double] at hh'
      have hi := congrArg (fun x : K => TreeR.ofQ omegaHalfQ * x) hh'
      rw [half_double,half_double] at hi
      exact hi
    · intro he
      rw [he]

theorem distinguishes (u v : C) :
    power (spin false) u v = power (spin true) u v ↔ u.1*v.2 = v.1*u.2 := by
    have hh : h ≠ 𝟘 := r171Positive_ne_zero _ c109_half_pos
    simp only [power,spin,ite_true,Bool.false_eq_true,ite_false,mul_zero,
        add_zero,zero_add,mul_neg,neg_neg]
    have hm (x y : K) : x*h*(y*h) = h*h*(x*y) := by
        rw [mul_comm x h,mul_comm y h,mul_assoc,mul_left_comm x,← mul_assoc h]
    rw [equality,hm,hm]
    constructor
    · exact TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' hh hh)
    · intro he
      rw [he]

theorem even (u : C) : power (spin false) u O = power (spin true) u O :=
    (distinguishes u O).mpr (by rw [show O.2 = 𝟘 from rfl,show O.1 = 𝟘 from rfl,mul_zero,zero_mul])

theorem analyzer :
    power (spin false) (𝟙,𝟘) (𝟘,𝟙) = 𝟙 ∧ power (spin true) (𝟙,𝟘) (𝟘,𝟙) = 𝟘 := by
    simp only [power,spin,r173RotationNorm,ite_true,Bool.false_eq_true,ite_false,
        zero_mul,mul_zero,one_mul,add_zero,zero_add,neg_neg,add_neg_cancel,
        c109_half_double,and_self]

def view (x : Space p) (n i : TreeN) : Plane := (L x.1 n i,L x.2 n i)
def prepare (x : Space p) (m : TreeN) (d : Bool) : Space p :=
    (E x.1 (s m) (spin d).1,E x.2 (s m) (spin d).2)
def joint (x : Space p) := J x.1 ∧ J x.2

local notation "Q" => view p c b t weak
local notation "Y" => prepare p c b t weak
local notation "H" => joint p c b t weak

theorem prepare_joint (ht : (𝟙+r)*t=𝟙) (x : Space p) (hx : H x) (m : TreeN) (d : Bool) :
    H (Y x m d) := ⟨in_joint p c b t weak ht _ hx.1 _ _,in_joint p c b t weak ht _ hx.2 _ _⟩

theorem exact (ht : (𝟙+r)*t=𝟙) (x : Space p) (m : TreeN) (d : Bool) (n i : TreeN) :
    Q (Y x m d) n i = if n = s m+i then spin d else Q x n i := by
    unfold view prepare
    dsimp only
    rw [read_edit p c b t weak ht,read_edit p c b t weak ht]
    by_cases hn : n = s m+i
    · rw [ite_eq_left hn,ite_eq_left hn,ite_eq_left hn]
    · rw [ite_eq_right hn,ite_eq_right hn,ite_eq_right hn]

theorem budget (ht : (𝟙+r)*t=𝟙) (x : Space p) (m : TreeN) (d : Bool) :
    mass p (Y x m d) + size (Q x (s m) o) = mass p x + h := by
    have hr := balance p c b t weak ht x.1 (s m) (spin d).1
    have hi := balance p c b t weak ht x.2 (s m) (spin d).2
    rw [← spin_size d,mass,size,prepare,view,mass,size]
    dsimp only
    rw [add_add_add_comm,hr,hi,add_add_add_comm]

theorem same_mass (ht : (𝟙+r)*t=𝟙) (x : Space p) (m : TreeN) :
    mass p (Y x m false) = mass p (Y x m true) :=
    add_right_cancel ((budget p c b t weak ht x m false).trans
        (budget p c b t weak ht x m true).symm)

theorem identical (ht : (𝟙+r)*t=𝟙) (x : Space p) (m n : TreeN) (hn : TreeN.PathLE n m)
    (i : TreeN) (d : Bool) : Q (Y x m d) n i = Q x n i := by
    rw [exact p c b t weak ht,ite_eq_right (TreeN.ne_of_lt
        (TreeN.lt_of_lt_of_le (TreeN.lt_succ_of_le hn) (TreeN.le_add (s m) i)))]

theorem restricted_analyzer (ht : (𝟙+r)*t=𝟙) (x : Space p) (m : TreeN) (u v : C) :
    (∀ n i, power (Q (Y x m false) n i) u v = power (Q (Y x m true) n i) u v)
       ↔ u.1*v.2 = v.1*u.2 := by
    constructor
    · intro h'
      have hs := h' (s m) o
      rw [exact p c b t weak ht,exact p c b t weak ht,TreeN.add_zero,
          ite_eq_left rfl,ite_eq_left rfl] at hs
      exact (distinguishes u v).mp hs
    · intro he n i
      rw [exact p c b t weak ht,exact p c b t weak ht]
      by_cases hn : n = s m+i
      · rw [ite_eq_left hn,ite_eq_left hn]
        exact (distinguishes u v).mpr he
      · rw [ite_eq_right hn,ite_eq_right hn]

theorem all_real (ht : (𝟙+r)*t=𝟙) (x : Space p) (m n i : TreeN) (u : C) :
    power (Q (Y x m false) n i) u O = power (Q (Y x m true) n i) u O :=
    (restricted_analyzer p c b t weak ht x m u O).mpr ((distinguishes _ _).mp (even u)) n i

theorem at_front (ht : (𝟙+r)*t=𝟙) (x : Space p) (m i : TreeN) (d : Bool) :
    Q (Y x m d) (s m+i) i = spin d := by
    rw [exact p c b t weak ht,ite_eq_left rfl]

theorem separated (ht : (𝟙+r)*t=𝟙) (x : Space p) (m : TreeN) :
    power (Q (Y x m false) (s m) o) (𝟙,𝟘) (𝟘,𝟙) = 𝟙 ∧
    power (Q (Y x m true) (s m) o) (𝟙,𝟘) (𝟘,𝟙) = 𝟘 := by
    rw [exact p c b t weak ht,exact p c b t weak ht,TreeN.add_zero,
        ite_eq_left rfl,ite_eq_left rfl]
    exact analyzer

theorem distinct (ht : (𝟙+r)*t=𝟙) (x : Space p) (m : TreeN) :
    Y x m false ≠ Y x m true := by
    intro he
    obtain ⟨hl,hr⟩ := separated p c b t weak ht x m
    rw [he,hr] at hl
    exact r171Positive_ne_zero _ zero_lt_one hl.symm

def seed (k : TreeN) : Space p := (T o k pilot.1,T o k pilot.2)
local notation "X" => seed p c b t weak

theorem seed_joint (ht : (𝟙+r)*t=𝟙) (k : TreeN) : H (X k) := by
    have hh (w : C) : J (T o k w) :=
        (SingleOrbit.joint_iff p c b t weak _).mpr (OrbitShift.inside p c b t weak ht _ _ w)
    exact ⟨hh _,hh _⟩

theorem seed_mass (ht : (𝟙+r)*t=𝟙) (k : TreeN) : mass p (X k) = h := by
    unfold mass seed
    dsimp only
    rw [OrbitShift.wandering p c b t weak ht,OrbitShift.wandering p c b t weak ht,
        ite_eq_left rfl,ite_eq_left rfl]
    exact pilot_size

theorem seed_view (ht : (𝟙+r)*t=𝟙) (k n i : TreeN) :
    Q (X k) n i = if n = k+i then pilot else (O,O) := by
    simp only [view,seed,BlindPrefix.read p c b t weak ht]
    by_cases hn : n = k+i
    · rw [ite_eq_left hn,ite_eq_left hn,ite_eq_left hn]
    · rw [ite_eq_right hn,ite_eq_right hn,ite_eq_right hn]

theorem normalized (ht : (𝟙+r)*t=𝟙) (m k : TreeN) (hk : TreeN.PathLE k m) (d : Bool) :
    mass p (Y (X k) m d) = 𝟙 := by
    have he := budget p c b t weak ht (X k) m d
    rw [seed_mass p c b t weak ht,seed_view p c b t weak ht,TreeN.add_zero,
        ite_eq_right (Ne.symm (TreeN.ne_of_lt (TreeN.lt_succ_of_le hk))),c109_half_double] at he
    simp only [size,r173RotationNorm,mul_zero,add_zero] at he
    exact he

theorem twin_sources (ht : (𝟙+r)*t=𝟙) (m k : TreeN) (hk : TreeN.PathLE k m) :
    ∃ x : Bool → Space p, (∀ d, H (x d) ∧ mass p (x d) = 𝟙) ∧
        x false ≠ x true ∧
        (∀ n, TreeN.PathLE n m → ∀ i, Q (x false) n i = Q (x true) n i) ∧
        (∀ d, Q (x d) k o = pilot ∧ 𝟘 < size (Q (x d) k o)) ∧
        (∀ d i, Q (x d) (s m+i) i = spin d ∧
          handed d (Q (x d) (s m+i) i) ∧ ¬handed (!d) (Q (x d) (s m+i) i)) ∧
        (∀ u v, (∀ n i, power (Q (x false) n i) u v = power (Q (x true) n i) u v)
            ↔ u.1*v.2 = v.1*u.2) ∧
        power (Q (x false) (s m) o) (𝟙,𝟘) (𝟘,𝟙) = 𝟙 ∧
        power (Q (x true) (s m) o) (𝟙,𝟘) (𝟘,𝟙) = 𝟘 := by
    refine ⟨Y (X k) m,fun d =>
        ⟨prepare_joint p c b t weak ht _ (seed_joint p c b t weak ht k) m d,
        normalized p c b t weak ht m k hk d⟩,
        distinct p c b t weak ht (X k) m,?_,?_,?_,
        restricted_analyzer p c b t weak ht (X k) m,separated p c b t weak ht (X k) m⟩
    · intro n hn i
      rw [identical p c b t weak ht _ _ _ hn,identical p c b t weak ht _ _ _ hn]
    · intro d
      rw [identical p c b t weak ht _ _ _ hk,seed_view p c b t weak ht,TreeN.add_zero,
          ite_eq_left rfl,pilot_size]
      exact ⟨rfl,c109_half_pos⟩
    · intro d i
      rw [at_front p c b t weak ht]
      exact ⟨rfl,spin_hand d⟩

end CNNA.BlindCircular
