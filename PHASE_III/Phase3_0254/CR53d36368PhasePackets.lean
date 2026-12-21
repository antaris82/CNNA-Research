import Phase3_0253.CR5901637bMemoryLaw

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PairedRadiation CNNA.MemoryLaw CNNA.LoopCharacters

namespace CNNA.PhasePackets

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => r173RotationCoord
local notation "R" => r173RotationNorm
local notation "P" => r173RotationMul
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)

abbrev Space (h : N) := V h × V h

def size (v : Plane) := R v.1 + R v.2
def mass (x : Space p) := B p x.1 x.1 + B p x.2 x.2
def plus (x y : Space p) : Space p := (A p x.1 y.1,A p x.2 y.2)
def sub (x y : Space p) : Space p := (D p x.1 y.1,D p x.2 y.2)
def mulC (z : C) (x : Space p) : Space p :=
    (A p (S p z.1 x.1) (S p (-z.2) x.2), A p (S p z.2 x.1) (S p z.1 x.2))
def step (x : Space p) : Space p :=
    (drive p c b t weak x.1,drive p c b t weak x.2)
def put (j : TreeN) (v : Plane) : Space p := (write p c j v.1,write p c j v.2)

def phase (z : C) (v : Plane) : TreeN → Plane
    | [] => v
    | _ :: n => times z (phase z v n)

def packet (z : C) (v : Plane) : TreeN → TreeN → Space p
    | _, [] => (Z p,Z p)
    | j, _ :: n => plus p (put p c j (phase z v n)) (packet z v (s j) n)

theorem size_times (z : C) (hz : r173RotationUnit z) (v : Plane) :
    size (times z v) = size v := by
    have e (x y : K) : R (P z (x,y)) = R (x,y) := by
        rw [r173Rotation_norm_mul,hz,one_mul]
    have h := congr (congrArg (fun x y : K => x+y) (e v.1.1 v.2.1)) (e v.1.2 v.2.2)
    dsimp only [r173RotationNorm,r173RotationMul] at h
    dsimp only [size,times,r173RotationNorm]
    rw [add_add_add_comm,add_add_add_comm (v.1.1*v.1.1)]
    exact h

theorem size_phase (z : C) (hz : r173RotationUnit z) (v : Plane) (n : TreeN) :
    size (phase z v n) = size v := by
    induction n with
    | nil => rfl
    | cons h n ih => rw [phase,size_times z hz,ih]

theorem mass_put (j : TreeN) (v : Plane) : mass p (put p c j v) = size v := by
    simp only [mass,put,gram,size,r173RotationNorm]

theorem shift_put (j : TreeN) (v : Plane) :
    step p c b t weak (put p c j v) = put p c (s j) v := by
    simp only [step,put,fly]

theorem step_plus (x y : Space p) :
    step p c b t weak (plus p x y) = plus p (step p c b t weak x) (step p c b t weak y) := by
    simp only [step,plus,linear_add]

theorem step_packet (z : C) (v : Plane) (j n : TreeN) :
    step p c b t weak (packet p c z v j n) = packet p c z v (s j) n := by
    induction n generalizing j with
    | nil => simp only [packet,step,linear_zero]
    | cons h n ih => rw [packet,step_plus,shift_put,ih,packet]

theorem before (z : C) (v u : Plane) (i j n : TreeN) (h : TreeN.PathLT i j) :
    B p (put p c i u).1 (packet p c z v j n).1 = 𝟘 ∧
    B p (put p c i u).2 (packet p c z v j n).2 = 𝟘 := by
    induction n generalizing j with
    | nil => simp only [packet,omegaHaarCompletion_pair_zero_right,and_self]
    | cons e n ih =>
        obtain ⟨hl,hr⟩ := ih (s j) (TreeN.lt_trans h (TreeN.lt_succ_self _))
        rw [packet,plus]
        dsimp only
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hl,hr,
            add_zero,add_zero]
        exact ⟨cross_time p c (TreeN.ne_of_lt h) _ _,cross_time p c (TreeN.ne_of_lt h) _ _⟩

theorem orthogonal_add (x y : V p) (h : B p x y = 𝟘) :
    B p (A p x y) (A p x y) = B p x x + B p y y := by
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p y x,h,zero_add,add_zero]

theorem mass_plus (x y : Space p) (h : B p x.1 y.1 = 𝟘 ∧ B p x.2 y.2 = 𝟘) :
    mass p (plus p x y) = mass p x + mass p y := by
    dsimp only [mass,plus]
    rw [orthogonal_add p _ _ h.1,orthogonal_add p _ _ h.2,add_add_add_comm]

theorem mass_packet (z : C) (hz : r173RotationUnit z) (v : Plane) (j n : TreeN) :
    mass p (packet p c z v j n) = natR n * size v := by
    induction n generalizing j with
    | nil =>
        change mass p (Z p,Z p) = ofQ (𝟘 : QStar) * size v
        simp only [mass,omegaHaarCompletion_pair_zero_right,zero_add,ofQ_zero,zero_mul]
    | cons e n ih =>
        cases e
        have h : (natR (UnitChild.only :: n) : K) = 𝟙 + natR n := by
            change (natR (s n) : K) = _
            rw [show s n = TreeN.one + n from by rw [show TreeN.one = s o from rfl,TreeN.succ_add,TreeN.zero_add],
                natR_add,natR_one]
        rw [packet,mass_plus p _ _ (before p c z v _ _ _ n (TreeN.lt_succ_self j)),
            mass_put,size_phase z hz,ih,h,right_distrib,one_mul]

theorem mulC_put (j : TreeN) (z : C) (v : Plane) :
    mulC p z (put p c j v) = put p c j (times z v) := by
    apply Prod.ext <;> apply omegaHaarCompletion_pair_ext p <;> intro x
    · simp only [mulC,put,times,write,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_scale_right,left_distrib,right_distrib,
          mul_assoc,neg_mul]
      rw [add_add_add_comm]
    · simp only [mulC,put,times,write,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_scale_right,left_distrib,right_distrib,mul_assoc]
      rw [add_add_add_comm]

theorem mulC_plus (z : C) (x y : Space p) :
    mulC p z (plus p x y) = plus p (mulC p z x) (mulC p z y) := by
    apply Prod.ext <;> apply omegaHaarCompletion_pair_ext p <;> intro u <;>
      simp only [mulC,plus,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_scale_right,left_distrib] <;> rw [add_add_add_comm]

theorem plus_assoc (x y w : Space p) :
    plus p (plus p x y) w = plus p x (plus p y w) := by
    simp only [plus,omegaHaarCompletion_add_assoc]

theorem plus_comm (x y : Space p) :
    plus p x y = plus p y x :=
    Prod.ext (omegaHaarCompletion_add_comm p _ _) (omegaHaarCompletion_add_comm p _ _)

theorem sub_shared (x y w : Space p) :
    sub p (plus p w x) (plus p w y) = sub p x y := by
    apply Prod.ext <;> apply omegaHaarCompletion_pair_ext p <;> intro u <;>
      simp only [sub,plus,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_add_right,neg_add] <;>
      rw [add_add_add_comm,add_neg_cancel,zero_add]

theorem packet_succ (z : C) (v : Plane) (j n : TreeN) :
    packet p c z v j (s n) = plus p (put p c j (phase z v n)) (packet p c z v (s j) n) := rfl

theorem phase_succ (z : C) (v : Plane) (n : TreeN) :
    phase z v (s n) = times z (phase z v n) := rfl

theorem extend_packet (z : C) (v : Plane) (j n : TreeN) :
    packet p c z v j (s n) =
        plus p (mulC p z (packet p c z v j n)) (put p c (n+j) v) := by
    induction n generalizing j with
    | nil =>
        rw [packet_succ]
        apply Prod.ext <;> apply omegaHaarCompletion_pair_ext p <;> intro u <;>
          simp only [packet,plus,mulC,phase,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,
            mul_zero,add_zero,zero_add] <;> rfl
    | cons h n ih =>
        cases h
        change packet p c z v j (s (s n)) =
            plus p (mulC p z (packet p c z v j (s n))) (put p c (s n+j) v)
        rw [packet_succ,ih (s j),packet_succ p c z v j,mulC_plus,mulC_put,phase_succ,
            plus_assoc,TreeN.succ_add,TreeN.add_succ]

theorem residual (z : C) (v : Plane) (n : TreeN) :
    let x := packet p c z v o (s n)
    sub p (step p c b t weak x) (mulC p z x) =
        sub p (put p c (s n) v) (put p c o (phase z v (s n))) := by
    dsimp only
    rw [step_packet,extend_packet p c z v (s o) n,TreeN.add_succ,TreeN.add_zero,
        packet_succ p c z v o n,mulC_plus,mulC_put,plus_comm p (put p c o _),sub_shared]
    rfl

theorem orthogonal_sub (x y : V p) (h : B p x y = 𝟘) :
    B p (D p x y) (D p x y) = B p x x + B p y y := by
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm p y x,
        h,neg_zero,add_zero,zero_add,neg_neg]

theorem mass_sub (x y : Space p) (h : B p x.1 y.1 = 𝟘 ∧ B p x.2 y.2 = 𝟘) :
    mass p (sub p x y) = mass p x + mass p y := by
    dsimp only [mass,sub]
    rw [orthogonal_sub p _ _ h.1,orthogonal_sub p _ _ h.2,add_add_add_comm]

theorem residual_mass (z : C) (hz : r173RotationUnit z) (v : Plane) (n : TreeN) :
    let x := packet p c z v o (s n)
    mass p (sub p (step p c b t weak x) (mulC p z x)) = size v + size v := by
    dsimp only
    rw [residual,mass_sub,mass_put,mass_put,size_phase z hz]
    exact ⟨cross_time p c (TreeN.succ_ne_zero n) _ _,cross_time p c (TreeN.succ_ne_zero n) _ _⟩

local notation "O" => ((𝟘,𝟘) : C)

def circular (minus : Bool) : Plane :=
    ((𝟙,𝟘),(𝟘,if minus then 𝟙 else -𝟙))

def handed (minus : Bool) (x : Plane) : Prop :=
    (if minus then (channels x).1 else (channels x).2) = O

def observe (x : Space p) (j : TreeN) : Plane :=
    (atOut p c x.1 j,atOut p c x.2 j)

theorem circular_size (minus : Bool) : size (circular minus) = 𝟙+𝟙 := by
    cases minus <;> simp only [size,r173RotationNorm,circular,ite_true,Bool.false_eq_true,ite_false,
        mul_one,mul_zero,neg_mul_neg,zero_add,add_zero]

theorem circular_pos (minus : Bool) : 𝟘 < size (circular minus) := by
    have h := TreeR.add_lt_add_right (𝟙 : K) zero_lt_one
    rw [zero_add] at h
    rw [circular_size]
    exact TreeR.lt_trans zero_lt_one h

theorem circular_handed (minus : Bool) : handed minus (circular minus) := by
    cases minus <;> simp only [handed,channels,circular,ite_true,Bool.false_eq_true,ite_false,
        neg_zero,add_zero,add_neg_cancel]

theorem handed_phase (minus : Bool) (z : C) (v : Plane) (hv : handed minus v)
    (n : TreeN) : handed minus (phase z v n) := by
    induction n with
    | nil => exact hv
    | cons h n ih =>
        rw [phase,handed,channels_times]
        cases minus <;> simp only [handed,ite_true,Bool.false_eq_true,ite_false] at ih ⊢
        all_goals rw [ih]; simp only [r173RotationMul,mul_zero,neg_zero,add_zero]

def mix (v w : Plane) : Plane :=
    ((v.1.1 + w.1.1,v.1.2 + w.1.2),(v.2.1 + w.2.1,v.2.2 + w.2.2))

theorem handed_mix (minus : Bool) (v w : Plane) (hv : handed minus v) (hw : handed minus w) :
    handed minus (mix v w) := by
    have he : channels (mix v w) = mix (channels v) (channels w) := by
        apply Prod.ext <;> apply Prod.ext <;>
            simp only [channels,mix,neg_add] <;> rw [add_add_add_comm]
    unfold handed
    rw [he]
    cases minus <;> simp only [handed,ite_true,Bool.false_eq_true,ite_false] at hv hw ⊢
    all_goals simp only [mix,hv,hw,add_zero]

theorem observe_plus (x y : Space p) (j : TreeN) :
    observe p c (plus p x y) j = mix (observe p c x j) (observe p c y j) := by
    simp only [observe,plus,mix,atOut,omegaHaarCompletion_pair_add_right]

theorem observe_put (v : Plane) (i j : TreeN) :
    observe p c (put p c j v) i = if i = j then v else (O,O) := by
    by_cases h : i = j
    · subst i
      simp only [observe,put,read_write,ite_true]
    · simp only [observe,put,read_other p c h,ite_false,h]

theorem zero_handed (minus : Bool) : handed minus (O,O) := by
    simp only [handed,channels,neg_zero,add_zero,ite_self]

theorem observe_handed (z : C) (v : Plane) (minus : Bool) (hv : handed minus v)
    (i j n : TreeN) : handed minus (observe p c (packet p c z v j n) i) := by
    induction n generalizing j with
    | nil =>
        simp only [packet,observe,atOut,omegaHaarCompletion_pair_zero_right]
        exact zero_handed minus
    | cons e n ih =>
        rw [packet,observe_plus,observe_put]
        refine handed_mix _ _ _ ?_ (ih (s j))
        by_cases h : i = j
        · rw [ite_eq_left h]
          exact handed_phase _ _ _ hv n
        · rw [ite_eq_right h]
          exact zero_handed _

theorem observe_before (z : C) (v : Plane) (i j n : TreeN) (hi : TreeN.PathLT i j) :
    observe p c (packet p c z v j n) i = (O,O) := by
    induction n generalizing j with
    | nil => simp only [packet,observe,atOut,omegaHaarCompletion_pair_zero_right]
    | cons e n ih =>
        rw [packet,observe_plus,observe_put,ite_eq_right (TreeN.ne_of_lt hi),
            ih (s j) (TreeN.lt_trans hi (TreeN.lt_succ_self _))]
        simp only [mix,add_zero]

theorem observe_head (z : C) (v : Plane) (j n : TreeN) :
    observe p c (packet p c z v j (s n)) j = phase z v n := by
    rw [packet_succ,observe_plus,observe_put,ite_eq_left rfl,
        observe_before p c _ _ _ _ _ (TreeN.lt_succ_self j)]
    simp only [mix,add_zero]

theorem observe_head_mass (z : C) (hz : r173RotationUnit z) (v : Plane) (j n : TreeN) :
    size (observe p c (packet p c z v j (s n)) j) = size v := by
    rw [observe_head,size_phase z hz]

theorem positive_length (n : TreeN) : (𝟘 : K) < natR (s n) := by
    rw [← ofQ_zero,natR]
    exact TreeR.ofQ_lt_ofQ (TOField.natCast_lt (TreeN.zero_lt_succ n))

theorem relative_target (e : K) (he : 𝟘 < e) :
    ∃ n : TreeN, 𝟙 + 𝟙 < e * natR (s n) := by
    obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (Or.inr he : RApart e 𝟘)
    obtain ⟨n,hn⟩ := TreeR.archimedean (u*(𝟙+𝟙))
    have hg : (natR n : K) < natR (s n) :=
        TreeR.ofQ_lt_ofQ (TOField.natCast_lt (TreeN.lt_succ_self n))
    have hm := TreeR.mul_lt_mul_of_pos_left he (TreeR.lt_trans hn hg)
    rw [← mul_assoc,hu,one_mul] at hm
    exact ⟨n,hm⟩

def near (z : C) (e : K) (x : Space p) : Prop :=
    𝟘 < mass p x ∧ mass p (sub p (step p c b t weak x) (mulC p z x)) < e * mass p x

theorem approximate (z : C) (hz : r173RotationUnit z) (e : K) (he : 𝟘 < e) :
    ∃ n : TreeN, ∀ v : Plane, 𝟘 < size v →
      near p c b t weak z e (packet p c z v o (s n)) := by
    obtain ⟨n,hn⟩ := relative_target e he
    refine ⟨n,fun v hv => ?_⟩
    unfold near
    rw [residual_mass p c b t weak z hz,mass_packet p c z hz]
    have hm := TreeR.mul_lt_mul_of_pos_left hv hn
    rw [left_distrib,mul_one,mul_comm (size v) (e * natR (s n)),mul_assoc] at hm
    exact ⟨TreeR.mul_pos (positive_length n) hv,hm⟩

theorem both_characters (z : C) (hz : r173RotationUnit z) (e : K) (he : 𝟘 < e) :
    ∃ n : TreeN, ∀ minus : Bool,
      let x := packet p c z (circular minus) o (s n)
      near p c b t weak z e x ∧ 𝟘 < size (observe p c x o) ∧
        ∀ j, handed minus (observe p c x j) := by
    obtain ⟨n,hn⟩ := approximate p c b t weak z hz e he
    refine ⟨n,fun minus => ⟨hn _ (circular_pos minus),?_,?_⟩⟩
    · rw [observe_head_mass p c z hz]
      exact circular_pos minus
    · exact fun j => observe_handed p c z _ _ (circular_handed minus) j o (s n)

end CNNA.PhasePackets
