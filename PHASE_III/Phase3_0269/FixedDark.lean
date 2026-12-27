import Phase3_0269.FixedOmega
import Phase3_0269.DarkTerminal

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain

open CNNA.DarkCost CNNA.FixedOmega
namespace CNNA.FixedDark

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

private theorem more (a : F) {d : F} (h : 𝟘 ≤ d) : a ≤ a+d := by
    have t := TreeR.add_le_add_left a h
    rw [add_zero] at t
    exact t

private theorem half (k : TreeN) : E (s k) + E (s k) = E k := by
    change ofQ (eps (s k)) + (ofQ (eps (s k)) : F) = ofQ (eps k)
    rw [← ofQ_add,eps_succ_add]

set_option maxHeartbeats 3000000 in
theorem coercive_identity (a t x y : F) (hu : a*a+t*t = 𝟙) :
        value a t x y + value a t x y =
        a*a*(a*a*(x*x+y*y)) + (sq (a*(a*x+ -(t*y+t*y))) + (𝟙+sq (t*t))*(y*y)) := by
    have h : value a t x y + value a t x y =
            a*a*(a*a*(x*x+y*y)) + (sq (a*(a*x+ -(t*y+t*y))) + (𝟙+sq (t*t))*(y*y)) +
            -(((a*a+t*t)+ -𝟙)*((a*a+t*t)+𝟙)*(y*y)) := by
        let i := PE.var o
        let j := PE.var (s o)
        let l := PE.var (s (s o))
        let m := PE.var (s (s (s o)))
        let v := i*(i*l+ -(j*m))
        let q := i*(i*l+ -(j*m+j*m))
        let r := i*i+j*j
        let u := PE.one
        exact polyCheck_sound (lookup [a,t,x,y]) (show polyCheck
            ((v*v+m*m)+(v*v+m*m))
            (i*i*(i*i*(l*l+m*m)) + (q*q+(u+(j*j)*(j*j))*(m*m)) +
             -((r+ -u)*(r+u)*(m*m))) = true from by decide +kernel)
    rw [hu,add_neg_cancel,zero_mul,zero_mul,neg_zero,add_zero] at h
    exact h

theorem coercive (b : TreeN) (z : C) : R b * (R b * D z) ≤ cost b z := by
    have h := coercive_identity _ _ (pos z) (negAxis z) (DarkCost.unit b)
    rw [axis_energy] at h
    have e : cost b z + cost b z =
            R b*(R b*(D z+D z)) + (sq (cl104A b*(cl104A b*pos z+
            -(cl104Beta b*negAxis z+cl104Beta b*negAxis z))) +
            (𝟙+sq (cl104Beta b*cl104Beta b))*(negAxis z*negAxis z)) := h
    have hl : R b*(R b*(D z+D z)) ≤ cost b z+cost b z := by
        rw [e]
        exact more _ (c109_add_nonneg (c109_mul_self_nonneg _)
            (c109_mul_nonneg (c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one)
                (c109_mul_self_nonneg _)) (c109_mul_self_nonneg _)))
    rw [left_distrib,left_distrib] at hl
    have ha := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hl
    rw [left_distrib,left_distrib,← right_distrib,← right_distrib,c109_half_double,one_mul,one_mul] at ha
    exact ha

theorem silent_shift (p : N) (c : SixArm.Site) (b : TreeN) (x : V p) (m : TreeN)
        (hd : DarkPath.silent b (SixArm.read p c x)) :
        DarkPath.silent b (SixArm.read p c (SixArm.path p c b (rotor b) x m)) := by
    rw [SixArm.read_path p c b _ (rotor_unit b)]
    intro n
    rw [← pulse_concat]
    exact hd (m+n)

theorem tail_charge (p : N) (c : SixArm.Site) (b : TreeN) (x : V p) (m : TreeN)
        (hd : DarkPath.silent b (SixArm.read p c x)) (e : F)
        (he : ∀ n, inputPrefix (fun l => SixArm.inlet p c x (m+l)) n ≤ e) :
        let z := (run b (rotor b) (SixArm.read p c x) m).x
        R b*(R b*D z) ≤ e+e := by
    let y := SixArm.path p c b (rotor b) x m
    obtain ⟨t,ht,hl,_⟩ := DarkTerminal.omega_minimum p c b y (silent_shift p c b x m hd)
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
    have hz := TreeR.le_trans (coercive b _) (TreeR.le_trans hl (TreeR.le_trans h2 (TreeR.add_le_add h h)))
    unfold y at hz
    rw [SixArm.read_path p c b _ (rotor_unit b)] at hz
    exact hz

theorem compare_energy (a z : C) :
        D z ≤ (D a + D (c106Diff a z)) + (D a + D (c106Diff a z)) := by
    let d := c106Diff a z
    have e (x y : F) : x + -(x+ -y) = y := by
        rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    have eq : c106Diff a d = z := Prod.ext (e _ _) (e _ _)
    have h := TreeR.add_le_add_right (D (c106Diff a d)) (norm_nonneg (c106Add a d))
    rw [zero_add,c106_parallelogram,eq,right_distrib,one_mul] at h
    exact h

theorem early_survival (m : TreeN) :
        ∃ d : TreeN, ∀ b, d ≤ₚ b → ∀ v : F, 𝟘 ≤ v →
            v ≤ cl104Pow (R b) m*v + cl104Pow (R b) m*v := by
    obtain ⟨d,hd⟩ := uniform_gain m 𝟙 (s o)
    refine ⟨d,?_⟩
    intro b hb v hv
    have h := (hd b hb).1
    change gain b m * 𝟙 ≤ 𝟘 + E (s o) at h
    rw [mul_one,zero_add] at h
    have h2 := TreeR.add_le_add h h
    rw [half] at h2
    have hz : E o = (𝟙 : F) := by
        change ofQ (eps o) = (𝟙 : F)
        rw [eps_zero,ofQ_one]
    rw [hz] at h2
    let q := cl104Pow (R b) m
    have eq : gain b m + q = 𝟙 := by
        unfold gain q
        rw [add_assoc,neg_add_cancel,add_zero]
    have hh := TreeR.add_le_add_right (q+q) h2
    rw [add_add_add_comm,eq] at hh
    have hl := TreeR.add_le_add_left (-𝟙) hh
    rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at hl
    have ha := TreeR.mul_le_mul_of_nonneg_left hv hl
    rw [mul_one,left_distrib,mul_comm v] at ha
    exact ha

set_option maxHeartbeats 950000 in
theorem dark_bank_vanishes (p : N) (x : V p) (k : TreeN) :
        ∃ d : TreeN, ∀ b, d ≤ₚ b → ∀ c : SixArm.Site,
        DarkPath.silent b (SixArm.read p c x) → D (SixArm.bank p c x) ≤ E k := by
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
        have he := tail_charge p c b x m hs _ ht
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

end CNNA.FixedDark
