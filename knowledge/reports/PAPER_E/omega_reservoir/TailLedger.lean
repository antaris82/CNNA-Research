import Phase3_0250.CL160ReturnDecay
import Phase3_0250.CL160TwoStepFloor
import Phase3_0206.FoilO6RewindBudget

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.ClosedReturn

namespace CNNA.TailLedger

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable (p : N) (c : Ports) (b : TreeN)

local notation "g" => c.g.second
local notation "W" => ffLateralIn p g
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "T" => round p c b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c
local notation "Y" => fresh p c
local notation "I" => slot p c
local notation "J" => emitted p c b
local notation "P" => prep p c

def incoming (z : V p) : TreeN → F
    | [] => 𝟘
    | _ :: n => incoming z n + I (U n z) * I (U n z)

theorem one_step (z : V p) :
    X (T z) + Y (T z) * Y (T z) = X z + I z * I z := by
    have e := phase_energy b (drive p c b z) (I z)
    rw [← (round_reads p c b z).2.2, ← (round_reads p c b z).2.1] at e
    rw [← drive_record_energy p c b z]
    unfold activeEnergy
    rw [add_right_comm _ _ (Y (T z) * Y (T z)), e, add_right_comm]

theorem balance (z : V p) (n : TreeN) :
    X (U n z) + J z n = X z + incoming p c b z n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        let w := U n z
        change X (T w) + (J z n + Y (T w) * Y (T w)) =
            X z + (incoming p c b z n + I w * I w)
        rw [add_comm (J z n), ← add_assoc, one_step, add_right_comm, ih, add_assoc]

theorem shifted_read (z : V p) (n j : TreeN) :
    B p (W j) (U n z) = B p (W (n+j)) z := by
    induction n generalizing j with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p (W j) (T (U n z)) = B p (W (s n + j)) z
        rw [right_inlet, ih, TreeN.add_succ, TreeN.succ_add]

theorem slot_read (z : V p) (n : TreeN) :
    I (U (s n) z) = B p (W n) z := by
    change I (T (U n z)) = _
    rw [right_slot, shifted_read, TreeN.add_zero]

theorem orbit_add (z w : V p) (n : TreeN) :
    U n (A p z w) = A p (U n z) (U n w) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change T (U n (A p z w)) = A p (T (U n z)) (T (U n w))
        rw [ih, round_add]

theorem orbit_scale (z : V p) (r : F) (n : TreeN) :
    U n (S p r z) = S p r (U n z) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change T (U n (S p r z)) = S p r (T (U n z))
        rw [ih, round_scale]

theorem output_add (z w : V p) (n : TreeN) :
    Y (U n (A p z w)) = Y (U n z) + Y (U n w) := by
    unfold fresh
    rw [orbit_add, omegaHaarCompletion_pair_add_right]

theorem common_inlet (z : V p) (x y : F) (n : TreeN) :
    I (U n (A p z (P x y))) = I (U n z) := by
    obtain ⟨_,_,hs,hi⟩ := prep_reads p c x y
    have h := (clean_orbit p c b (P x y) ⟨hs,hi⟩ n).1
    rw [orbit_add]
    unfold slot at h ⊢
    rw [omegaHaarCompletion_pair_add_right, h, add_zero]

def separation (z w : V p) : TreeN → F
    | [] => 𝟘
    | _ :: n =>
        let e := Y (U (s n) (A p z w)) + -(Y (U (s n) z))
        separation z w n + e * e

theorem separation_exact (z w : V p) (n : TreeN) :
    separation p c b z w n = J w n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        have h₁ : Y (U (s n) (A p z w)) + -(Y (U (s n) z)) = Y (U (s n) w) := by
            rw [output_add, add_right_comm, add_neg_cancel, zero_add]
        rw [separation, emitted, ih, h₁]

theorem separation_budget (z : V p) (x y : F) (n : TreeN) :
    X (U n (P x y)) + separation p c b z (P x y) n = x*x + y*y := by
    obtain ⟨hu,hr,hs,hi⟩ := prep_reads p c x y
    rw [separation_exact, orbit_ledger p c b (P x y) ⟨hs,hi⟩ n, activeEnergy, hu, hr]

theorem separation_limit (z : V p) (x y : F) :
    ConvergesTo (separation p c b z (P x y)) (x*x + y*y) := by
    obtain ⟨hu,hr,hs,hi⟩ := prep_reads p c x y
    have h := total_emitted p c b (P x y) ⟨hs,hi⟩
    rw [activeEnergy, hu, hr] at h
    rw [show separation p c b z (P x y) = J (P x y) from
        funext (separation_exact p c b z (P x y))]
    exact h

theorem dark_prefix (z w : V p) (n : TreeN)
    (hz : ∀ j, TreeN.PathLT j n → Y (U (s j) z) = 𝟘) :
    J (A p z w) n = J w n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        have hh := hz n (TreeN.lt_succ_self n)
        have hi := ih (fun j hj => hz j (TreeN.lt_trans hj (TreeN.lt_succ_self n)))
        rw [emitted, emitted, hi, output_add, hh, zero_add]

theorem dark_bound (z : V p) (x y : F) (n : TreeN)
    (hz : ∀ j, TreeN.PathLT j n → Y (U (s j) z) = 𝟘) :
    J (A p z (P x y)) n ≤ x*x + y*y := by
    have h := TreeR.add_le_add_right (J (P x y) n) (active_nonnegative p c (U n (P x y)))
    have e := separation_budget p c b z x y n
    rw [separation_exact] at e
    rw [zero_add, e] at h
    rw [dark_prefix p c b z (P x y) n hz]
    exact h

private theorem signs (u v : F) :
    (u+v)*(u+v) + (u+ -v)*(u+ -v) = (u*u + u*u) + (v*v + v*v) := by
    rw [left_distrib, left_distrib (u+ -v),
        right_distrib, right_distrib, right_distrib, right_distrib,
        neg_mul, mul_neg, neg_mul_neg, add_add_add_comm (u*u + v*u),
        add_add_add_comm (u*u) (v*u) (u*u), add_neg_cancel, add_zero,
        add_add_add_comm (u*v) (v*v), add_neg_cancel, zero_add]

theorem opposite_signs (z w : V p) (n : TreeN) :
    J (A p z w) n + J (A p z (S p (-𝟙) w)) n =
    (J z n + J z n) + (J w n + J w n) := by
    induction n with
    | nil => rw [emitted, emitted, emitted, emitted, add_zero, add_zero]
    | cons h n ih =>
        cases h
        have hv : Y (U (s n) (S p (-𝟙) w)) = -(Y (U (s n) w)) := by
            unfold fresh
            rw [orbit_scale, omegaHaarCompletion_pair_scale_right, neg_mul, one_mul]
        rw [emitted, emitted, emitted, emitted,
            output_add, output_add, hv, add_add_add_comm, ih, signs,
            add_add_add_comm (J z n) _ (J z n), add_add_add_comm (J w n) _ (J w n),
            add_add_add_comm (J z n + J z n)]

def hidden (t : F) (n : TreeN) : V p :=
    A p (W (s n)) (S p t (W n))

local notation "H" => hidden p c

theorem hidden_rewind (t : F) (n : TreeN) :
    cnnaMemory_iter p (ffLateralLimit p g true) (s n + s n) (ffO6CutoffPacket p g t n) =
        H t n :=
    ff_o6_rewind_inlet_packet p g t n n

theorem hidden_dark (t : F) (n : TreeN) :
    ffO6AgePrefix p g (s o) (H t n) = omegaHaarCompletion_zero p := by
    rw [← hidden_rewind]
    exact ff_o6_rewind_root_late_dark p g t (s n + s n) n (TreeN.lt_add_succ _ _)

theorem hidden_energy (t : F) (n : TreeN) :
    B p (H t n) (H t n) = 𝟙 + t*t := by
    have hn : n ≠ s n :=
        fun h => TreeN.lt_irrefl n ((congrArg (TreeN.PathLT n) h).mpr (TreeN.lt_succ_self n))
    simp only [hidden,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        cl104_gWW,cl104_gWWne p g n (s n) hn,cl104_gWWne p g (s n) n (Ne.symm hn),
        mul_one,mul_zero,zero_add,add_zero]

theorem independent_load (t : F) (n : TreeN) :
    H t n = A p (H 𝟘 n) (S p t (W n)) ∧ B p (W (s n)) (H t n) = 𝟙 ∧
        B p (H 𝟘 n) (S p t (W n)) = 𝟘 ∧ B p (H 𝟘 n) (H 𝟘 n) = 𝟙 := by
    have hn : n ≠ s n :=
        fun h => TreeN.lt_irrefl n ((congrArg (TreeN.PathLT n) h).mpr (TreeN.lt_succ_self n))
    have he : H 𝟘 n = W (s n) := by
        rw [hidden,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    rw [he,hidden,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gWW,cl104_gWWne p g (s n) n (Ne.symm hn),mul_zero,add_zero]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem hidden_initial (t : F) (n : TreeN) :
    bank p c (H t n) = 𝟘 ∧ record p c (H t n) = 𝟘 ∧
        I (H t n) = 𝟘 ∧ Y (H t n) = 𝟘 := by
    have hu (j : TreeN) : B p (cl104U p c.g.first c.k) (W j) = 𝟘 :=
        cl104_gUW p g c.k c.li j
    have hr (j : TreeN) : B p (ffLateralOut p c.g.first (s o)) (W j) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondIn
            (fun h => c.g.outIn (congrArg Child.idx h)) (s o) j
    simp only [hidden,bank,record,slot,fresh,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,hu,hr,cl104_gVW,mul_zero,add_zero,true_and]

theorem hidden_slot_before (t : F) (n m : TreeN) (hm : TreeN.PathLE m n) :
    I (U m (H t n)) = 𝟘 := by
    cases m with
    | nil => exact (hidden_initial p c t n).2.2.1
    | cons h j =>
        cases h
        have hj := TreeN.lt_of_succ_le hm
        have hn : j ≠ n := fun e => TreeN.lt_irrefl _ (e ▸ hj)
        have hk : j ≠ s n := fun e =>
            TreeN.lt_irrefl _ (e ▸ TreeN.lt_trans hj (TreeN.lt_succ_self n))
        change I (U (s j) (H t n)) = 𝟘
        rw [slot_read,hidden,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,cl104_gWWne p g j (s n) hk,
            cl104_gWWne p g j n hn,mul_zero,add_zero]

theorem hidden_slot (t : F) (n : TreeN) :
    I (U (s n) (H t n)) = t := by
    have hn : n ≠ s n :=
        fun h => TreeN.lt_irrefl n ((congrArg (TreeN.PathLT n) h).mpr (TreeN.lt_succ_self n))
    rw [slot_read,hidden,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gWWne p g n (s n) hn,cl104_gWW,mul_one,zero_add]

theorem hidden_before (t : F) (n m : TreeN) (hm : TreeN.PathLE m (s n)) :
    bank p c (U m (H t n)) = 𝟘 ∧ record p c (U m (H t n)) = 𝟘 ∧
        Y (U m (H t n)) = 𝟘 := by
    induction m with
    | nil =>
        obtain ⟨hu,hr,_,hf⟩ := hidden_initial p c t n
        exact ⟨hu,hr,hf⟩
    | cons h j ih =>
        cases h
        have hj : TreeN.PathLE j n := TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hm)
        obtain ⟨hu,hr,_⟩ := ih (TreeN.le_of_lt (TreeN.lt_succ_of_le hj))
        let w := U j (H t n)
        obtain ⟨hu',hf',hb'⟩ := round_reads p c b w
        change bank p c (T w) = 𝟘 ∧ record p c (T w) = 𝟘 ∧ Y (T w) = 𝟘
        rw [hb',hu',hf']
        simp only [drive,w,hu,hr,hidden_slot_before p c b t n j hj,
            mul_zero,neg_zero,add_zero,true_and]

theorem invisible_prefix (z : V p) (t : F) (n m : TreeN) (hm : TreeN.PathLE m (s n)) :
    bank p c (U m (A p z (H t n))) = bank p c (U m z) ∧
    record p c (U m (A p z (H t n))) = record p c (U m z) ∧
    Y (U m (A p z (H t n))) = Y (U m z) := by
    obtain ⟨hu,hr,hf⟩ := hidden_before p c b t n m hm
    rw [output_add, hf, add_zero, orbit_add]
    unfold bank at hu ⊢
    unfold record at hr ⊢
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hu,hr,add_zero,add_zero]
    exact ⟨rfl,rfl,rfl⟩

theorem hidden_contact (t : F) (n : TreeN) :
    bank p c (U (s (s n)) (H t n)) = -(q*t) ∧
    record p c (U (s (s n)) (H t n)) = 𝟘 ∧ Y (U (s (s n)) (H t n)) = a*t := by
    let w := U (s n) (H t n)
    obtain ⟨hu,hr,_⟩ := hidden_before p c b t n (s n) (TreeN.le_refl _)
    obtain ⟨hu',hf',hb'⟩ := round_reads p c b w
    change bank p c (T w) = -(q*t) ∧ record p c (T w) = 𝟘 ∧ Y (T w) = a*t
    rw [hb',hu',hf']
    simp only [drive,w,hu,hr,hidden_slot p c b t n,mul_zero,neg_zero,add_zero,zero_add,true_and]

theorem delayed_contact (z : V p) (t : F) (n : TreeN) :
    let m := s (s n)
    bank p c (U m (A p z (H t n))) = bank p c (U m z) + -(q*t) ∧
    record p c (U m (A p z (H t n))) = record p c (U m z) ∧
    Y (U m (A p z (H t n))) = Y (U m z) + a*t := by
    dsimp only
    obtain ⟨hu,hr,hf⟩ := hidden_contact p c b t n
    rw [output_add, hf, orbit_add]
    unfold bank at hu ⊢
    unfold record at hr ⊢
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hu,hr,add_zero]
    exact ⟨rfl,rfl,rfl⟩

theorem back_action (z : V p) (t : F) (n : TreeN) :
    let m := s (s n)
    let u := bank p c (U m z)
    let v := Y (U m z)
    let l := q*t
    let r := a*t
    X (U m (A p z (H t n))) + (u*l + u*l) = X (U m z) + l*l ∧
    Y (U m (A p z (H t n))) * Y (U m (A p z (H t n))) =
        v*v + r*r + (v*r + v*r) := by
    dsimp only
    obtain ⟨hu,hr,hf⟩ := delayed_contact p c b z t n
    rw [activeEnergy,activeEnergy,hu,hr,hf]
    constructor
    · have h (u l : F) : (u+ -l)*(u+ -l) + (u*l + u*l) = u*u + l*l := by
          rw [left_distrib,right_distrib,right_distrib,neg_mul,mul_neg,neg_mul_neg,mul_comm l u,
              add_comm (-(u*l)) (l*l),add_add_add_comm (u*u),add_assoc (u*u + l*l),
              add_add_add_comm (-(u*l)),neg_add_cancel,add_zero,add_zero]
      rw [add_right_comm, h, add_right_comm]
    · rw [left_distrib,right_distrib,right_distrib,mul_comm (a*t),
          add_comm (_*(a*t)) ((a*t)*(a*t)),add_add_add_comm]

open LocalStar.PolyId CNNA.PaperFNativeSampling

theorem load_slot (t : F) (n : TreeN) :
    I (U (s (s n)) (H t n)) = 𝟙 := by
    have hn : n ≠ s n :=
        fun h => TreeN.lt_irrefl n ((congrArg (TreeN.PathLT n) h).mpr (TreeN.lt_succ_self n))
    rw [slot_read,hidden,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,cl104_gWW,cl104_gWWne p g (s n) n (Ne.symm hn),
        mul_zero,add_zero]

theorem load_contact (t : F) (n : TreeN) :
    Y (U (s (s (s n))) (H t n)) = a * (𝟙 + -((q*q)*t)) := by
    let w := U (s (s n)) (H t n)
    have hu : bank p c w = -(q*t) := (hidden_contact p c b t n).1
    have hr : record p c w = 𝟘 := (hidden_contact p c b t n).2.1
    have hi : I w = 𝟙 := load_slot p c b t n
    change Y (T w) = _
    rw [(round_reads p c b w).2.1,drive,hu,hr,hi,mul_zero,neg_zero,add_zero,
        mul_neg,mul_neg,left_distrib,mul_neg,mul_comm q (a*(q*t)),
        mul_assoc,mul_comm (q*t) q,← mul_assoc q,add_comm]

theorem zero_prefix (t : F) (n m : TreeN) (hm : TreeN.PathLE m (s n)) :
    J (H t n) m = 𝟘 ∧ incoming p c b (H t n) m = 𝟘 := by
    induction m with
    | nil => exact ⟨rfl,rfl⟩
    | cons h j ih =>
        cases h
        have hj := TreeN.lt_of_succ_le hm
        have hi := ih (TreeN.le_of_lt hj)
        have hs := hidden_slot_before p c b t n j (TreeN.le_of_lt_succ hj)
        have hf := (hidden_before p c b t n (s j) hm).2.2
        rw [emitted,incoming,hi.1,hi.2,hf,hs,zero_mul,zero_add]
        exact ⟨rfl,rfl⟩

theorem packet_budget (t : F) (n : TreeN) :
    X (U (s (s (s n))) (H t n)) + J (H t n) (s (s (s n))) = 𝟙 + t*t := by
    obtain ⟨hu,hr,_,_⟩ := hidden_initial p c t n
    have he : X (H t n) = 𝟘 := by rw [activeEnergy,hu,hr,zero_mul,zero_add]
    have hi : incoming p c b (H t n) (s (s (s n))) = 𝟙 + t*t := by
        change incoming p c b (H t n) (s n) +
            I (U (s n) (H t n)) * I (U (s n) (H t n)) +
            I (U (s (s n)) (H t n)) * I (U (s (s n)) (H t n)) = _
        rw [(zero_prefix p c b t n (s n) (TreeN.le_refl _)).2,hidden_slot,load_slot,
            one_mul,zero_add,add_comm]
    rw [balance,hi,he,zero_add]

theorem packet_emission (t : F) (n : TreeN) :
    J (H t n) (s (s (s n))) =
        (a*a)*(t*t) + (a*a)*((𝟙 + -((q*q)*t))*(𝟙 + -((q*q)*t))) := by
    let w := H t n
    change J w (s n) + Y (U (s (s n)) w)*Y (U (s (s n)) w) +
        Y (U (s (s (s n))) w)*Y (U (s (s (s n))) w) = _
    have hi : J w (s n) = 𝟘 := (zero_prefix p c b t n _ (TreeN.le_refl _)).1
    have hf : Y (U (s (s n)) w) = a*t := (hidden_contact p c b t n).2.2
    have hl : Y (U (s (s (s n))) w) = a * (𝟙 + -((q*q)*t)) := load_contact p c b t n
    rw [hi,hf,hl,zero_add,mul_mul_mul_comm a t a,mul_mul_mul_comm a _ a]

def surplus : F :=
    ((a*a)*(a*a))*(q*q)*(𝟙 + (a*a)*(q*q))

private theorem gain_identity (x y : F) (h : y + x = 𝟙) :
    x*(x*x) + x*((𝟙 + y*x)*(𝟙 + y*x)) =
        x + x*x + (x*x)*y*(𝟙 + x*y) := by
    let i := PE.var o
    let j := PE.var (s o)
    have hh := polyCheck_sound (lookup [x,y]) (show polyCheck
        (i*(i*i) + i*((PE.one + j*i)*(PE.one + j*i)))
        (i+i*i+(i*i)*j*(PE.one + i*j) + (i*i)*((j+i) + -PE.one)) = true from by decide +kernel)
    change x*(x*x) + x*((𝟙 + y*x)*(𝟙 + y*x)) =
        x + x*x + (x*x)*y*(𝟙 + x*y) + (x*x)*((y+x)+ -𝟙) at hh
    rw [h,add_neg_cancel,mul_zero,add_zero] at hh
    exact hh

theorem surplus_pos : 𝟘 < surplus b := by
    have ha := native_outlet_amplitude_pos b
    have hx := TreeR.mul_pos ha ha
    have hy : 𝟘 < q*q := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have h := TreeR.add_lt_add_right (a*a*(q*q)) (TreeR.zero_lt_one (K := QStar))
    rw [zero_add] at h
    exact TreeR.mul_pos (TreeR.mul_pos (TreeR.mul_pos hx hx) hy)
        (TreeR.lt_trans (TreeR.mul_pos hx hy) h)

theorem coherent_transfer (n : TreeN) :
    let m := s (s (s n))
    let t := -(a*a)
    let off := H 𝟘 n
    let on := H t n
    𝟘 < J off m ∧ 𝟘 < surplus b ∧
        J on m = J off m + t*t + surplus b ∧ X (U m on) + surplus b = X (U m off) := by
    let m := s (s (s n))
    let t := -(a*a)
    let off := H 𝟘 n
    let on := H t n
    have hoff : J off m = a*a := by
        rw [packet_emission,mul_zero,mul_zero,mul_zero,neg_zero,add_zero,one_mul,mul_one,zero_add]
    have hon : J on m = J off m + t*t + surplus b := by
        rw [hoff,packet_emission]
        unfold t
        rw [neg_mul_neg,mul_neg,neg_neg]
        exact gain_identity (a*a) (q*q) (cl104_beta_sq b)
    have ha := native_outlet_amplitude_pos b
    have hp : 𝟘 < J off m := by rw [hoff]; exact TreeR.mul_pos ha ha
    refine ⟨hp,surplus_pos b,hon,?_⟩
    have h₀ : X (U m off) + J off m = 𝟙 := by
        rw [packet_budget,zero_mul,add_zero]
    have h₁ : X (U m on) + J on m = 𝟙 + t*t := packet_budget p c b t n
    rw [hon,add_comm (J off m + t*t),← add_assoc,← add_assoc,← h₀] at h₁
    exact CRing.add_right_cancel (CRing.add_right_cancel h₁)

theorem strict_transfer (n : TreeN) :
    let m := s (s (s n))
    let t := -(a*a)
    J (H 𝟘 n) m + t*t < J (H t n) m ∧ X (U m (H t n)) < X (U m (H 𝟘 n)) := by
    have grow (u : F) : u < u + surplus b := by
        have h := TreeR.add_lt_add_right u (surplus_pos b)
        rw [zero_add,add_comm] at h
        exact h
    obtain ⟨_,_,hj,hx⟩ := coherent_transfer p c b n
    dsimp only
    rw [hj,← hx]
    exact ⟨grow _,grow _⟩

theorem packet_spent (t : F) (n : TreeN) :
    clean p c (U (s (s (s n))) (H t n)) := by
    have h (j : TreeN) (hj : TreeN.PathLT (s n) j) : B p (W j) (H t n) = 𝟘 := by
        have h₁ : s n ≠ j := fun e => TreeN.lt_irrefl _ (e ▸ hj)
        have h₂ : n ≠ j := fun e =>
            TreeN.lt_irrefl _ (e ▸ TreeN.lt_trans (TreeN.lt_succ_self n) hj)
        rw [hidden,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            cl104_gWWne p g j (s n) (Ne.symm h₁),cl104_gWWne p g j n (Ne.symm h₂),mul_zero,add_zero]
    constructor
    · rw [slot_read]
      exact h _ (TreeN.lt_succ_self (s n))
    · intro j
      rw [shifted_read]
      exact h _ (TreeN.lt_of_lt_of_le
          (TreeN.lt_trans (TreeN.lt_succ_self (s n)) (TreeN.lt_succ_self (s (s n))))
          (TreeN.le_add (s (s (s n))) j))

theorem orbit_append (z : V p) (m k : TreeN) :
    U (m+k) z = U k (U m z) := by
    induction k with
    | nil =>
        change U (m+o) z = U m z
        rw [TreeN.add_zero]
    | cons h j ih =>
        cases h
        change U (m+s j) z = T (U j (U m z))
        rw [TreeN.add_succ]
        exact congrArg T ih

theorem emission_append (z : V p) (m k : TreeN) :
    J z (m+k) = J z m + J (U m z) k := by
    induction k with
    | nil =>
        change J z (m+o) = J z m + 𝟘
        rw [TreeN.add_zero,add_zero]
    | cons h j ih =>
        cases h
        change J z (m+s j) = J z m + J (U m z) (s j)
        rw [TreeN.add_succ]
        change J z (m+j) + Y (T (U (m+j) z))*Y (T (U (m+j) z)) =
            J z m + (J (U m z) j + Y (T (U j (U m z)))*Y (T (U j (U m z))))
        rw [ih,orbit_append,add_assoc]

theorem packet_limit (t : F) (n : TreeN) :
    ConvergesTo (fun k => J (H t n) (s (s (s n)) + k)) (𝟙 + t*t) := by
    let m := s (s (s n))
    let z := H t n
    have ht := TreeR.converges_add (omegaRealConverges_constant (J z m))
        (total_emitted p c b (U m z) (packet_spent p c b t n))
    have hx : X (U m z) + J z m = 𝟙 + t*t := packet_budget p c b t n
    rw [add_comm (J z m) (X (U m z)),hx] at ht
    have h : (fun k => J z (m+k)) = (fun k => J z m + J (U m z) k) :=
        funext (emission_append p c b z m)
    change ConvergesTo (fun k => J z (m+k)) (𝟙 + t*t)
    rw [h]
    exact ht

def factor : F := 𝟙 + -((a*a)*(q*q))

def excess (t : F) (n : TreeN) : F :=
    J (H t n) (s (s (s n))) + -(J (H 𝟘 n) (s (s (s n))) + t*t)

private theorem square_identity (x y t : F) (h : y + x = 𝟙) :
    let k := 𝟙 + -(x*y)
    let d := x*(t*t) + x*((𝟙 + -(y*t))*(𝟙 + -(y*t))) + -(x + t*t)
    k*d + y*((x+k*t)*(x+k*t)) = y*(x*x) := by
    let i := PE.var o
    let j := PE.var (s o)
    let u := PE.var (s (s o))
    let l := PE.one + -(i*j)
    let e := i*(u*u)+i*((PE.one + -(j*u))*(PE.one + -(j*u))) + -(i + u*u)
    have hh := polyCheck_sound (lookup [x,y,t]) (show polyCheck
        (l*e+j*((i+l*u)*(i+l*u)))
        (j*(i*i)+l*(u*u)*((j+i) + -PE.one)) = true from by decide +kernel)
    let k := 𝟙 + -(x*y)
    let d := x*(t*t) + x*((𝟙 + -(y*t))*(𝟙 + -(y*t))) + -(x + t*t)
    change k*d + y*((x+k*t)*(x+k*t)) =
        y*(x*x)+k*(t*t)*((y+x)+ -𝟙) at hh
    rw [h,add_neg_cancel,mul_zero,add_zero] at hh
    exact hh

theorem excess_identity (n : TreeN) (t : F) :
    let k := factor b
    k * excess p c b t n + (q*q)*((a*a+k*t)*(a*a+k*t)) = (q*q)*((a*a)*(a*a)) := by
    have hoff : J (H 𝟘 n) (s (s (s n))) = a*a := by
        rw [packet_emission,mul_zero,mul_zero,mul_zero,neg_zero,add_zero,one_mul,mul_one,zero_add]
    dsimp only
    rw [excess,hoff,packet_emission]
    exact square_identity (a*a) (q*q) t (cl104_beta_sq b)

theorem factor_pos : 𝟘 < factor b := by
    have hk : factor b = (a*a)*(a*a) + q*q := by
        apply CRing.add_right_cancel (c := (a*a)*(q*q))
        have hu : a*a + q*q = 𝟙 := (add_comm _ _).trans (cl104_beta_sq b)
        rw [factor,add_assoc,neg_add_cancel,add_zero,add_right_comm,← left_distrib,hu,mul_one,hu]
    have ha := native_outlet_amplitude_pos b
    have hx := TreeR.mul_pos ha ha
    have hy : 𝟘 < q*q := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have h := TreeR.add_lt_add_right (q*q) (TreeR.mul_pos hx hx)
    rw [zero_add] at h
    rw [hk]
    exact TreeR.lt_trans hy h

theorem optimal_excess (n : TreeN) :
    let k := factor b
    𝟘 < k ∧ (∀ t, k * excess p c b t n ≤ (q*q)*((a*a)*(a*a))) ∧
        ∃ t, k*t = -(a*a) ∧ k * excess p c b t n = (q*q)*((a*a)*(a*a)) := by
    refine ⟨factor_pos b,?_,?_⟩
    · intro t
      have hh := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg q)
          (c109_mul_self_nonneg (a*a+factor b*t))
      rw [mul_zero] at hh
      have h := TreeR.add_le_add_left (factor b * excess p c b t n) hh
      rw [add_zero, excess_identity] at h
      exact h
    · obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (x := factor b) (Or.inr (factor_pos b))
      have ht : factor b * (u * -(a*a)) = -(a*a) := by rw [← mul_assoc,hu,one_mul]
      refine ⟨u * -(a*a),ht,?_⟩
      have h := excess_identity p c b n (u * -(a*a))
      dsimp only at h
      rw [ht,add_neg_cancel,mul_zero,mul_zero,add_zero] at h
      exact h

end CNNA.TailLedger
