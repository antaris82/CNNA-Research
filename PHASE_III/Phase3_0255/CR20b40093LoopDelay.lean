import Phase3_0254.CR53d36368HelicityTest

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PairedRadiation CNNA.LoopCharacters CNNA.PhasePackets
open CNNA.PortHolonomy CNNA.HelicityTest

namespace CNNA.LoopDelay

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "bar" => r173RotationInv
local notation "B" => omegaHaarCompletion_pair
local notation "h2" => (TreeR.ofQ omegaHalfQ)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)

def cov (x y : Space p) : K := B p x.1 y.1 + B p x.2 y.2

theorem cov_comm (x y : Space p) : cov p x y = cov p y x := by
    unfold cov
    rw [omegaHaarCompletion_pair_comm p x.1,omegaHaarCompletion_pair_comm p x.2]

theorem cov_left (x y w : Space p) :
    cov p (plus p x y) w = cov p x w + cov p y w := by
    simp only [cov,plus,omegaHaarCompletion_pair_add_left]
    rw [add_add_add_comm]

theorem cov_right (x y w : Space p) :
    cov p x (plus p y w) = cov p x y + cov p x w := by
    rw [cov_comm,cov_left,cov_comm p y,cov_comm p w]

theorem cov_mul (x : Space p) (q : C) :
    cov p x (mulC p q x) = q.1 * mass p x := by
    simp only [cov,mulC,mass,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul]
    rw [omegaHaarCompletion_pair_comm p x.2 x.1,add_comm (q.2*_),
        add_add_add_comm,neg_add_cancel,add_zero,left_distrib]

theorem compose_time (q z : C) (v : Plane) :
    times q (times z v) = times (P q z) v := by
    apply channels_injective
    simp only [channels_times,r173Rotation_mul_assoc]

theorem phase_times (q z : C) (v : Plane) (n : TreeN) :
    phase z (times q v) n = times q (phase z v n) := by
    induction n with
    | nil => rfl
    | cons h n ih => rw [phase,ih,phase,compose_time,r173Rotation_mul_comm,compose_time]

theorem rotate_packet (q z : C) (v : Plane) (j n : TreeN) :
    mulC p q (packet p c z v j n) = packet p c z (times q v) j n := by
    induction n generalizing j with
    | nil => simp only [packet,mulC,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
    | cons h n ih => rw [packet,mulC_plus,mulC_put,ih,packet,phase_times]

theorem vanishes (z : C) (v u : Plane) (j n : TreeN) :
    cov p (put p c j u) (packet p c z v (s j) n) = 𝟘 := by
    obtain ⟨hl,hr⟩ := before p c z v u j (s j) n (TreeN.lt_succ_self j)
    rw [cov,hl,hr,zero_add]

theorem adjacent (q z : C) (hz : r173RotationUnit z) (v : Plane) (j n : TreeN) :
    cov p (packet p c z v j n) (packet p c z (times q v) j (s n)) =
      natR n * ((P q z).1 * size v) := by
    induction n generalizing j with
    | nil =>
      change cov p (omegaHaarCompletion_zero p,omegaHaarCompletion_zero p) _ =
          ofQ (𝟘 : QStar) * _
      rw [cov_comm]
      simp only [cov,omegaHaarCompletion_pair_zero_right,zero_add,ofQ_zero,zero_mul]
    | cons e n ih =>
      cases e
      have h : (natR (s n) : K) = 𝟙 + natR n := by
          rw [show s n = TreeN.one + n from by rw [show TreeN.one = s o from rfl,
              TreeN.succ_add,TreeN.zero_add],natR_add,natR_one]
      change cov p (packet p c z v j (s n)) (packet p c z (times q v) j (s (s n))) =
          natR (s n) * _
      rw [packet_succ,packet_succ p c z _ j (s n),cov_left,cov_right,vanishes,add_zero,
          cov_right,cov_comm p (packet p c z v (s j) n) (put p c j _),vanishes,zero_add,ih (s j),
          phase_times,phase_succ,compose_time,← mulC_put,cov_mul,mass_put,size_phase z hz,
          h,right_distrib,one_mul]

theorem delayed (q z : C) (hz : r173RotationUnit z) (v : Plane) (j n : TreeN) :
    let x := packet p c z v j (s n)
    cov p x (step p c b t weak (mulC p q x)) = natR n * ((P q z).1 * size v) := by
    dsimp only
    rw [rotate_packet,step_packet,packet_succ,cov_left,vanishes,zero_add,adjacent p c q z hz]

def bright (x y : Space p) :=
    (omegaHaarCompletion_scale p h2 (plus p x y).1,omegaHaarCompletion_scale p h2 (plus p x y).2)
def dark (x y : Space p) :=
    (omegaHaarCompletion_scale p h2 (sub p x y).1,omegaHaarCompletion_scale p h2 (sub p x y).2)
def contrast (x y : Space p) := mass p (bright p x y) + -mass p (dark p x y)

theorem split (x y : Space p) (e : mass p x = mass p y) :
    mass p (bright p x y) + mass p (dark p x y) = mass p x ∧
    contrast p x y = cov p x y := by
    have d (w : Space p) : mass p (omegaHaarCompletion_scale p h2 w.1,
        omegaHaarCompletion_scale p h2 w.2) = h2 * (h2 * mass p w) := by
      simp only [mass,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
          left_distrib]
    have a (w u v : Space p) : cov p (sub p w u) v = cov p w v + -cov p u v := by
      simp only [cov,sub,omegaHaarCompletion_pair_difference_left,neg_add]
      rw [add_add_add_comm]
    have g (w u v : Space p) : cov p w (sub p u v) = cov p w u + -cov p w v := by
      rw [cov_comm,a,cov_comm p u,cov_comm p v]
    have ey : cov p y y = cov p x x := e.symm
    have ha : mass p (plus p x y) = (mass p x + cov p x y)+(mass p x + cov p x y) := by
      change cov p (plus p x y) (plus p x y) = _
      rw [cov_left,cov_right,cov_right,ey,cov_comm p y x,add_comm (cov p x y)]
      rfl
    have hb : mass p (sub p x y) = (mass p x + -cov p x y)+(mass p x + -cov p x y) := by
      change cov p (sub p x y) (sub p x y) = _
      rw [a,g,g,ey,cov_comm p y x,neg_add,neg_neg,add_comm (-cov p x y) (cov p x x)]
      rfl
    unfold contrast bright dark
    rw [d,d,ha,hb,half_double,half_double,← left_distrib,avg,← mul_neg,← left_distrib,diff]
    exact ⟨rfl,rfl⟩

def input (z : C) (d : Bool) (n : TreeN) := packet p c z (circular d) o (s n)
def arm (q z : C) (d : Bool) (n : TreeN) :=
    mulC p (orient d q) (input p c z d n)
def signal (q z : C) (d : Bool) (n : TreeN) :=
    contrast p (input p c z d n) (step p c b t weak (arm p c q z d n))

theorem interferometer (q z : C) (hq : r173RotationUnit q) (hz : r173RotationUnit z)
    (d : Bool) (n : TreeN) :
    let x := input p c z d n
    let y := arm p c q z d n
    let w := step p c b t weak y
    lifted p c b t weak q x y ∧
    mass p (bright p x w) + mass p (dark p x w) = mass p x ∧
    signal p c b t weak q z d n = natR n * ((P (orient d q) z).1 * (𝟙+𝟙)) := by
    have e : mass p (input p c z d n) = mass p (step p c b t weak (arm p c q z d n)) := by
      unfold arm input
      rw [rotate_packet,step_packet,mass_packet p c z hz,mass_packet p c z hz,
          size_times _ (orient_unit d q hq)]
    obtain ⟨a,g⟩ := split p _ _ e
    refine ⟨packet_character p c b t weak q z d o (s n),a,?_⟩
    rw [signal,g,arm,input,delayed p c b t weak _ z hz,circular_size]

theorem same_iff (q z : C) (hq : r173RotationUnit q) (hz : r173RotationUnit z)
    (n : TreeN) :
    signal p c b t weak q z false (s n) = signal p c b t weak q z true (s n) ↔
      q.2*z.2 = 𝟘 := by
    rw [(interferometer p c b t weak q z hq hz false (s n)).2.2,
        (interferometer p c b t weak q z hq hz true (s n)).2.2]
    simp only [orient,Bool.false_eq_true,ite_false,ite_true,r173RotationMul,r173RotationInv,
        neg_mul,neg_neg]
    constructor
    · intro he
      have hw := TreeR.mul_left_cancel_of_apart (Or.inr (positive_length n)) he
      rw [left_distrib,left_distrib,mul_one,mul_one] at hw
      have h := congrArg (fun x : K => h2 * x) hw
      rw [half_double,half_double] at h
      exact TimeDensity.double_zero _ (add_left_cancel h).symm
    · intro he
      rw [he,neg_zero]

theorem mirrored (q z : C) (hq : r173RotationUnit q) (hz : r173RotationUnit z)
    (d : Bool) (n : TreeN) :
    signal p c b t weak (bar q) z d n = signal p c b t weak q z (!d) n ∧
    signal p c b t weak q (bar z) d n = signal p c b t weak q z (!d) n := by
    have hu : r173RotationUnit (bar q) := orient_unit true q hq
    have hv : r173RotationUnit (bar z) := orient_unit true z hz
    rw [(interferometer p c b t weak _ _ hu hz d n).2.2,
        (interferometer p c b t weak _ _ hq hv d n).2.2,
        (interferometer p c b t weak _ _ hq hz (!d) n).2.2]
    cases d <;> simp only [orient,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
        r173RotationMul,r173RotationInv,neg_mul,mul_neg,neg_neg,and_self]

def readings (q u z : C) (d : Bool) (n : TreeN) :=
    (signal p c b t weak q z d n,signal p c b t weak u z d n)

theorem distinct (q u z : C) (hq : r173RotationUnit q) (hu : r173RotationUnit u)
    (hz : r173RotationUnit z) (hne : (q,u) ≠ (bar q,bar u)) (hi : z.2 ≠ 𝟘) (n : TreeN) :
    readings p c b t weak q u z false (s n) ≠ readings p c b t weak q u z true (s n) := by
    intro he
    have aux (w : C) (hw : r173RotationUnit w)
        (eq : signal p c b t weak w z false (s n) = signal p c b t weak w z true (s n)) :
        w = bar w := by
      have hm := (same_iff p c b t weak w z hw hz n).mp eq
      rw [mul_comm] at hm
      have h : w.2 = 𝟘 := TreeR.mul_left_cancel_of_ne hi (hm.trans (mul_zero _).symm)
      exact Prod.ext rfl (show w.2 = -w.2 from by rw [h,neg_zero])
    exact hne (Prod.ext (aux q hq (congrArg Prod.fst he)) (aux u hu (congrArg Prod.snd he)))

local notation "r" => (cl104A b * cl104A b)

theorem marked_readout (ht : (𝟙+r)*t=𝟙) (v : N) (k : TreeN) (m : r173Marking k) :
    ∃ (L D : OmegaHaarNamedEnergyCompletion p) (H G : R165Endo p) (q u : C)
        (hq : r173RotationUnit q) (hu : r173RotationUnit u),
        r170OrthonormalFrame p L D ∧
        (∀ x, r171FrameMember p L D x ↔ r173MarkingMember p v k m x) ∧
        r173Holonomy p v k m H ∧ r173Holonomy p v k m G ∧
        LoopScreenBridge.Matches p L D H q hq ∧ LoopScreenBridge.Matches p L D G u hu ∧
        (∀ f, Transfer p c b t weak L D H f (orient f q) ∧
              Transfer p c b t weak L D G f (orient f u)) ∧
        ∀ z, r173RotationUnit z → z.2 ≠ 𝟘 → ∀ n,
          readings p c b t weak q u z false (s n) ≠ readings p c b t weak q u z true (s n) := by
    obtain ⟨L,D,H,G,q,u,hq,hu,hf,hm,hh,hg,ha,hb,hx,he,_⟩ :=
        marked_comparison p c b t weak ht v k m
    exact ⟨L,D,H,G,q,u,hq,hu,hf,hm,hh,hg,ha,hb,hx,
        fun z hz hi n => distinct p c b t weak q u z hq hu hz he hi n⟩

end CNNA.LoopDelay
