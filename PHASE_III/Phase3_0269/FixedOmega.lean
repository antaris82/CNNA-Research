import Phase3_0269.FiniteGain
import Phase3_0269.DarkFeedback

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain

namespace CNNA.FixedOmega

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "NK" => OmegaHaarNamedEnergyCauchy
local notation "J" => omegaHaarNamedEnergy_class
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

private theorem positive (k : TreeN) : 𝟘 ≤ E k := by
    have h := ofQ_le_ofQ (eps_nonneg (K:=QStar) k)
    rw [ofQ_zero] at h
    exact h

theorem single_source (p : N) (x : V p) (k : TreeN) :
        ∃ m : TreeN, ∀ c : SixArm.Site,
        (∀ j n, inputPrefix (fun l => SixArm.inlet p c x (j+(m+l))) n ≤ E k) ∧
        (∀ t, ConvergesTo (inputPrefix (SixArm.inlet p c x)) t →
            t ≤ inputPrefix (SixArm.inlet p c x) m + E k) := by
    induction x using Quotient.ind with
    | _ X =>
        let m := inletMod p X k
        refine ⟨m,fun c => ⟨?_,fun t ht => inlet_total_modulus p c X t ht k⟩⟩
        intro j n
        have h := named_inlet_tail p c X k (j+n)
        rw [prefix_concat] at h
        have eq : (fun l => SixArm.inlet p c (J p X) (j+(m+l))) =
                (fun l => SixArm.inlet p c (J p X) (m+(j+l))) := by
            funext l
            rw [← TreeN.add_assoc,TreeN.add_comm j m,TreeN.add_assoc]
        change inputPrefix (fun l => SixArm.inlet p c (J p X) (j+(m+l))) n ≤ E k
        rw [eq]
        exact TreeR.le_trans (more _ (input_nonneg _ _)) h

theorem uniform_gain (m : TreeN) (a : F) :
        ConvergesTo (fun b => gain b m * a) 𝟘 := by
    have h := fixed_window_mass_limit m
    have eq : (fun b => sumRL (omegaChildPrefix m) (outletMass (R b))) =
            (fun b => gain b m) := funext (fun b => outlet_mass_prefix (R b) m)
    rw [eq] at h
    have hc := TreeR.converges_mul h (omegaRealConverges_constant a)
    rw [zero_mul] at hc
    exact hc

theorem total_le (p : N) (x : V p) (c : SixArm.Site) (t : F)
        (ht : ConvergesTo (inputPrefix (SixArm.inlet p c x)) t) :
        𝟘 ≤ t ∧ t ≤ B p x x := by
    have h := TreeR.lub_of_monotone_converges (f:=inputPrefix (SixArm.inlet p c x))
        (fun _ _ h => prefix_mono _ h) ht
    refine ⟨TreeR.le_trans (input_nonneg _ o) (h.1 _ ⟨o,rfl⟩),?_⟩
    apply h.2
    rintro y ⟨n,rfl⟩
    exact incoming_budget p c x n

theorem vanishing_front (p : N) (x : V p) (c : TreeN → SixArm.Site) (t : TreeN → F)
        (ht : ∀ b, ConvergesTo (inputPrefix (SixArm.inlet p (c b) x)) (t b))
        (hf : ∀ m, ConvergesTo (fun b => inputPrefix (SixArm.inlet p (c b) x) m) 𝟘) :
        ConvergesTo t 𝟘 := by
    intro k
    obtain ⟨m,hm⟩ := single_source p x (s k)
    obtain ⟨d,hd⟩ := hf m (s k)
    refine ⟨d,?_⟩
    intro b hb
    have ha := (hd b hb).1
    rw [zero_add] at ha
    have hs := TreeR.add_le_add_right (E (s k)) ha
    rw [half] at hs
    rw [zero_add]
    exact ⟨TreeR.le_trans ((hm (c b)).2 _ (ht b)) hs,
        c109_add_nonneg (total_le p x (c b) _ (ht b)).1 (positive k)⟩

theorem geometric_total (b : TreeN) (a : Stream) (t : F)
        (h : ∀ n, inputPrefix a n + cl104Pow (R b) n * t = t) :
        ConvergesTo (inputPrefix a) t := by
    have eq : inputPrefix a = (fun n => t + -(cl104Pow (R b) n * t)) := by
        funext n
        have he := congrArg (fun q => q + -(cl104Pow (R b) n * t)) (h n)
        rw [add_assoc,add_neg_cancel,add_zero] at he
        exact he
    have hq := TreeR.converges_add (omegaRealConverges_constant t)
        (TreeR.converges_neg (TreeR.converges_mul (fixed_tail_limit b) (omegaRealConverges_constant t)))
    rw [zero_mul,neg_zero,add_zero] at hq
    rw [eq]
    exact hq

theorem geometric_collapse (p : N) (x : V p) (c : TreeN → SixArm.Site) (t : TreeN → F)
        (h : ∀ b n, inputPrefix (SixArm.inlet p (c b) x) n + cl104Pow (R b) n * t b = t b) :
        ConvergesTo t 𝟘 := by
    have ht := fun b => geometric_total b _ _ (h b)
    apply vanishing_front p x c t ht
    intro m k
    obtain ⟨d,hd⟩ := uniform_gain m (B p x x) k
    refine ⟨d,?_⟩
    intro b hb
    have hh := TreeR.mul_le_mul_of_nonneg_left (gain_nonneg b m)
        (total_le p x (c b) _ (ht b)).2
    have he : gain b m * t b = inputPrefix (SixArm.inlet p (c b) x) m := by
        rw [gain,right_distrib,one_mul,neg_mul]
        have e := congrArg (fun q => q + -(cl104Pow (R b) m * t b)) (h b m)
        rw [add_assoc,add_neg_cancel,add_zero] at e
        exact e.symm
    rw [he] at hh
    exact ⟨TreeR.le_trans hh (hd b hb).1,c109_add_nonneg (input_nonneg _ _) (positive k)⟩

theorem geometric_exclusion (p : N) (x : V p) (c : TreeN → SixArm.Site) (t : TreeN → F)
        (h : ∀ b n, inputPrefix (SixArm.inlet p (c b) x) n + cl104Pow (R b) n * t b = t b)
        (v : F) (hv : 𝟘 < v) : ¬ ConvergesTo t v := by
    intro ht
    have he := TreeR.limit_unique ht (geometric_collapse p x c t h)
    rw [he] at hv
    exact TreeR.not_lt_of_le (TreeR.le_refl _) hv

private theorem pow_nn (b n : TreeN) : 𝟘 ≤ cl104Pow (R b) n := by
    induction n with
    | nil => exact TreeR.le_of_lt TreeR.zero_lt_one
    | cons d n ih =>
        cases d
        exact c109_mul_nonneg (TreeR.le_of_lt (native_outlet_survival_interval b).1) ih

theorem pow_anti (b : TreeN) {n m : TreeN} (h : n ≤ₚ m) :
        cl104Pow (R b) m ≤ cl104Pow (R b) n := by
    obtain ⟨j,hj⟩ := TreeN.exists_of_le h
    rw [hj]
    clear hj h
    induction j with
    | nil =>
        change cl104Pow (R b) (n+o) ≤ _
        rw [TreeN.add_zero]
        exact TreeR.le_refl _
    | cons d j ih =>
        cases d
        have h1 := TreeR.mul_le_mul_of_nonneg_left (pow_nn b (n+j))
            (TreeR.le_of_lt (native_outlet_survival_interval b).2)
        rw [mul_one,mul_comm] at h1
        change cl104Pow (R b) (n+s j) ≤ _
        rw [TreeN.add_succ,cl104_pow_succ]
        exact TreeR.le_trans h1 ih

theorem gain_mono (b : TreeN) {n m : TreeN} (h : n ≤ₚ m) :
        gain b n ≤ gain b m :=
    TreeR.add_le_add_left _ (TreeR.neg_le_neg (pow_anti b h))

theorem bank_control (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State)
        (m k : TreeN) (hfront : gain b m * inputPrefix w.inlet m ≤ E (s (s k)))
        (htail : ∀ n, inputPrefix (fun l => w.inlet (m+l)) n ≤ E (s (s k))) (n : TreeN) :
        D (c106Diff (run b u w n).x (coast b u w.x n)) ≤ E k := by
    rcases TreeN.le_total n m with hn | hn
    · have h1 := TreeR.mul_le_mul_of_nonneg_left (gain_nonneg b n) (prefix_mono w.inlet hn)
      have h2 := TreeR.mul_le_mul_of_nonneg_left (input_nonneg w.inlet m) (gain_mono b hn)
      rw [mul_comm,mul_comm (inputPrefix _ m)] at h2
      have h3 := TreeR.le_trans (error_bound b u hu w n) (TreeR.le_trans h1 (TreeR.le_trans h2 hfront))
      exact TreeR.le_trans h3 (ofQ_le_ofQ (eps_le_eps (TreeN.le_trans (TreeN.le_succ k) (TreeN.le_succ _))))
    obtain ⟨j,hj⟩ := TreeN.exists_of_le hn
    rw [error_eq,hj]
    have h1 := TreeR.le_trans (driven_bound b u hu (driven w) rfl m) hfront
    have h2 := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg (run b u (driven w) m).x)
        (pow_anti b (TreeN.zero_le j))
    rw [cl104_pow_zero,mul_one,mul_comm] at h2
    have h3 := TreeR.add_le_add (TreeR.le_trans h2 h1) (htail j)
    rw [half] at h3
    have h4 := active_bound_after b u hu (driven w) m j
    rw [right_distrib,one_mul] at h4
    have h5 := TreeR.le_trans h4 (TreeR.add_le_add h3 h3)
    rw [half] at h5
    exact h5

theorem all_times (p : N) (x : V p) (k : TreeN) :
        ∃ d : TreeN, ∀ b, d ≤ₚ b → ∀ (c : SixArm.Site) (u : C), r173RotationUnit u →
        ∀ j n, D (c106Diff (SixArm.bank p c (SixArm.path p c b u x (j+n)))
            (coast b u (SixArm.bank p c (SixArm.path p c b u x j)) n)) ≤ E k := by
    obtain ⟨m,hm⟩ := single_source p x (s (s k))
    obtain ⟨d,hd⟩ := uniform_gain m (B p x x) (s (s k))
    refine ⟨d,?_⟩
    intro b hb c u hu j n
    let w := SixArm.read p c x
    change D (c106Diff (SixArm.read p c (SixArm.path p c b u x (j+n))).x
        (coast b u (SixArm.read p c (SixArm.path p c b u x j)).x n)) ≤ _
    rw [SixArm.read_path p c b u hu,SixArm.read_path p c b u hu,run_concat]
    apply bank_control b u hu (run b u w j) m k _ _ n
    · have hf := (hd b hb).1
      rw [zero_add] at hf
      rw [show (run b u w j).inlet = (fun l => w.inlet (j+l)) from funext (inlet_clock b u w j)]
      exact TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (gain_nonneg b m)
          (shifted_budget p c x j m)) hf
    · intro l
      rw [show (run b u w j).inlet = (fun r => w.inlet (j+r)) from funext (inlet_clock b u w j)]
      exact (hm c).1 j l

end CNNA.FixedOmega
