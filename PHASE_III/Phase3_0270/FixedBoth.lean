import Phase3_0269.FixedDark

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain

open CNNA.DarkCost CNNA.FixedOmega
open CNNA.FixedDark
namespace CNNA.FixedBoth

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "R" => nativeOutletSurvival
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE

private theorem half (k : TreeN) : E (s k) + E (s k) = E k := by
    change ofQ (eps (s k)) + (ofQ (eps (s k)) : F) = ofQ (eps k)
    rw [← ofQ_add,eps_succ_add]


def quarter (z : C) : C := (z.2,-z.1)

def rotated (w : State) : State :=
    ⟨quarter w.x,fun n => quarter (w.inlet n),fun n => quarter (w.stored n)⟩

def silentPlus (b : TreeN) (w : State) : Prop :=
    ∀ n, pos (pulse b (rotor b) w n) = 𝟘

theorem quarter_norm (z : C) : D (quarter z) = D z := by
    change z.2*z.2 + (-z.1)*(-z.1) = z.1*z.1 + z.2*z.2
    rw [neg_mul,mul_neg,neg_neg,add_comm]

theorem quarter_axis (z : C) : negAxis (quarter z) = pos z := by
    change z.2 + -(-z.1) = z.1 + z.2
    rw [neg_neg,add_comm]

theorem quarter_mul (u z : C) :
        r173RotationMul u (quarter z) = quarter (r173RotationMul u z) := by
    apply Prod.ext
    · change u.1*z.2 + -(u.2*(-z.1)) = u.2*z.1 + u.1*z.2
      rw [mul_neg,neg_neg,add_comm]
    · change u.2*z.2 + u.1*(-z.1) = -(u.1*z.1 + -(u.2*z.2))
      rw [mul_neg,neg_add,neg_neg,add_comm]

theorem quarter_mix (u z v : C) :
        mix u (quarter z,quarter v) =
        (quarter (mix u (z,v)).1,quarter (mix u (z,v)).2) := by
    simp only [mix,transpose,parallel,quarter,r173RotationMul,mul_neg,neg_add,neg_neg]

theorem quarter_collision (b : TreeN) (u z v : C) :
        collision b u (quarter z,quarter v) =
        (quarter (collision b u (z,v)).1,quarter (collision b u (z,v)).2) := by
    rw [collision,quarter_mix]
    exact Prod.ext (quarter_mul _ _) rfl

theorem quarter_push (z : C) (v : Stream) :
        push (quarter z) (fun n => quarter (v n)) = fun n => quarter (push z v n) := by
    funext n
    cases n <;> rfl

theorem quarter_step (b : TreeN) (u : C) (w : State) :
        step b u (rotated w) = rotated (step b u w) := by
    simp only [JointStep.step,rotated,quarter_collision,quarter_push,tailS]
    rfl

theorem quarter_run (b : TreeN) (u : C) (w : State) (n : TreeN) :
        run b u (rotated w) n = rotated (run b u w n) := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        change step b u (run b u (rotated w) n) = rotated (step b u (run b u w n))
        rw [ih,quarter_step]

theorem quarter_silent (b : TreeN) (w : State) :
        DarkPath.silent b (rotated w) ↔ silentPlus b w := by
    unfold DarkPath.silent silentPlus pulse
    simp only [quarter_run]
    simp only [rotated,quarter_axis]

theorem quarter_prefix (w : State) :
        inputPrefix (rotated w).inlet = inputPrefix w.inlet := by
    funext n
    induction n with
    | nil => rfl
    | cons d n ih =>
        change D (quarter (w.inlet n)) + inputPrefix (rotated w).inlet n =
            D (w.inlet n) + inputPrefix w.inlet n
        rw [quarter_norm,ih]

theorem plus_charge (p : N) (c : SixArm.Site) (b : TreeN) (x : V p)
        (hd : silentPlus b (SixArm.read p c x)) (t : F)
        (ht : ConvergesTo (inputPrefix (SixArm.read p c x).inlet) t) :
        R b*(R b*D (SixArm.read p c x).x) ≤ R b*(t+t) := by
    let w := SixArm.read p c x
    have hc : ConvergesTo (fun n => cost b (DarkPath.bank b (rotated w) n)) 𝟘 := by
        apply DarkLimit.cost_drain
        have h : (fun n => D (DarkPath.bank b (rotated w) n)) =
                (fun n => D (SixArm.bank p c (SixArm.path p c b (rotor b) x n))) := by
            funext n
            unfold DarkPath.bank w
            rw [quarter_run,← SixArm.read_path p c b (rotor b) (rotor_unit b) x n]
            exact quarter_norm _
        rw [h]
        exact omega_active_drain p c b (rotor b) (rotor_unit b) x
    have hi : ConvergesTo (inputPrefix (rotated w).inlet) t := by
        rw [quarter_prefix]
        exact ht
    have hz := DarkTerminal.lower_with_loss b (rotated w) ((quarter_silent b w).mpr hd) t hi hc o
    change cost b (quarter w.x) + 𝟘 ≤ _ at hz
    rw [add_zero] at hz
    have h := TreeR.le_trans (coercive b _) hz
    rw [quarter_norm] at h
    exact h

theorem plus_shift (p : N) (c : SixArm.Site) (b : TreeN) (x : V p) (m : TreeN)
        (hd : silentPlus b (SixArm.read p c x)) :
        silentPlus b (SixArm.read p c (SixArm.path p c b (rotor b) x m)) := by
    rw [SixArm.read_path p c b _ (rotor_unit b)]
    intro n
    rw [← pulse_concat]
    exact hd (m+n)

theorem plus_tail_charge (p : N) (c : SixArm.Site) (b : TreeN) (x : V p) (m : TreeN)
        (hd : silentPlus b (SixArm.read p c x)) (e : F)
        (he : ∀ n, inputPrefix (fun l => SixArm.inlet p c x (m+l)) n ≤ e) :
        let z := (run b (rotor b) (SixArm.read p c x) m).x
        R b*(R b*D z) ≤ e+e := by
    let y := SixArm.path p c b (rotor b) x m
    obtain ⟨t,ht,_⟩ := inlet_total_exists p c y
    have hl := plus_charge p c b y (plus_shift p c b x m hd) t ht
    have h : t ≤ e := by
        have h1 := TreeR.lub_of_monotone_converges (f:=inputPrefix (SixArm.read p c y).inlet)
            (fun _ _ h => prefix_mono _ h) ht
        apply h1.2
        rintro z ⟨n,rfl⟩
        unfold y
        rw [SixArm.read_path p c b _ (rotor_unit b),
            show (run b (rotor b) (SixArm.read p c x) m).inlet =
                (fun l => SixArm.inlet p c x (m+l)) from funext (inlet_clock b (rotor b) _ m)]
        exact he n
    have hn := (total_le p y c t ht).1
    have h2 := TreeR.mul_le_mul_of_nonneg_left (c109_add_nonneg hn hn)
        (TreeR.le_of_lt (native_outlet_survival_interval b).2)
    rw [mul_one,mul_comm] at h2
    have hz := TreeR.le_trans hl (TreeR.le_trans h2 (TreeR.add_le_add h h))
    unfold y at hz
    rw [SixArm.read_path p c b _ (rotor_unit b)] at hz
    exact hz

set_option maxHeartbeats 950000 in
theorem either_bank_vanishes (p : N) (x : V p) (k : TreeN) :
        ∃ d : TreeN, ∀ b, d ≤ₚ b → ∀ c : SixArm.Site,
        (DarkPath.silent b (SixArm.read p c x) ∨ silentPlus b (SixArm.read p c x)) → D (SixArm.bank p c x) ≤ E k := by
    let l := s (s (s k))
    obtain ⟨m,hm⟩ := single_source p x (s l)
    obtain ⟨d,hd⟩ := early_survival (s (s m))
    obtain ⟨f,hf⟩ := uniform_gain m (B p x x) l
    refine ⟨TreeN.maxN d f,?_⟩
    intro b hb c hs
    let w := SixArm.read p c x
    let z := coast b (rotor b) w.x m
    let a := (run b (rotor b) w m).x
    have h1 : R b*(R b*D a) ≤ E l := by
        have h := (hm c).1 o
        have ht : ∀ n, inputPrefix (fun j => SixArm.inlet p c x (m+j)) n ≤ E (s l) := by
            intro n
            have hh := h n
            simp only [TreeN.zero_add] at hh
            exact hh
        have he : R b*(R b*D a) ≤ E (s l)+E (s l) := by
            rcases hs with hm | hp
            · exact tail_charge p c b x m hm _ ht
            · exact plus_tail_charge p c b x m hp _ ht
        rw [half] at he
        exact he
    have h2 : D (c106Diff a z) ≤ E l := by
        have h := (hf b (TreeN.le_trans (TreeN.le_maxN_right _ _) hb)).1
        rw [zero_add] at h
        exact TreeR.le_trans (error_bound b (rotor b) (rotor_unit b) w m)
            (TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (gain_nonneg b m)
                (incoming_budget p c x m)) h)
    have h3 (v : F) (hv : 𝟘 ≤ v) : R b*v ≤ v := by
        have h := TreeR.mul_le_mul_of_nonneg_left hv (TreeR.le_of_lt (native_outlet_survival_interval b).2)
        rw [mul_one,mul_comm] at h
        exact h
    have h4 := TreeR.le_trans (h3 _ (c109_mul_nonneg (TreeR.le_of_lt
        (native_outlet_survival_interval b).1) (norm_nonneg (c106Diff a z))))
        (TreeR.le_trans (h3 _ (norm_nonneg _)) h2)
    have h5 := TreeR.add_le_add h1 h4
    have h6 := TreeR.add_le_add h5 h5
    have hr := TreeR.le_of_lt (native_outlet_survival_interval b).1
    have h7 := TreeR.mul_le_mul_of_nonneg_left hr
        (TreeR.mul_le_mul_of_nonneg_left hr (compare_energy a z))
    simp only [left_distrib] at h7
    have h8 := TreeR.le_trans h7 h6
    have he : D z = cl104Pow (R b) m * D w.x := quiet_power b (rotor b) (rotor_unit b) w.x m
    rw [he] at h8
    have hl := hd b (TreeN.le_trans (TreeN.le_maxN_left _ _) hb) (D w.x) (norm_nonneg _)
    simp only [cl104_pow_succ,mul_assoc] at hl
    have ht := TreeR.le_trans hl (TreeR.add_le_add h8 h8)
    unfold l at ht
    rw [half,half,half] at ht
    exact ht


theorem plus_bank_vanishes (p : N) (x : V p) (k : TreeN) :
        ∃ d : TreeN, ∀ b, d ≤ₚ b → ∀ c : SixArm.Site,
        silentPlus b (SixArm.read p c x) → D (SixArm.bank p c x) ≤ E k := by
    obtain ⟨d,hd⟩ := either_bank_vanishes p x k
    exact ⟨d,fun b hb c hp => hd b hb c (Or.inr hp)⟩

end CNNA.FixedBoth
