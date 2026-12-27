import Phase3_0269.DarkPath
import Phase3_0269.DarkLimit
import Phase3_0269.StreamSynthesis

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.DarkCost CNNA.DarkLimit
open CNNA.StreamSynthesis

namespace CNNA.DarkFeedback

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => cl104A
local notation "T" => cl104Beta
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "R" => nativeOutletSurvival

def control (r : C) (i h : F) (z : C) : C :=
    let p := r.2*(r.1*pos z+ -(r.2*negAxis z))
    let q := -(i*(r.2*negAxis z))
    ((p+q)*h,(p+ -q)*h)

def ctlName (r : PairName) (i h : SixArmDecision.Seq) (z : PairName) : PairName :=
    let a := addSeq z.1 z.2
    let d := addSeq z.1 (negSeq z.2)
    let p := mulSeq r.2 (addSeq (mulSeq r.1 a) (negSeq (mulSeq r.2 d)))
    let q := negSeq (mulSeq i (mulSeq r.2 d))
    (mulSeq (addSeq p q) h,mulSeq (addSeq p (negSeq q)) h)

def loopName (r : PairName) (i h : SixArmDecision.Seq) (z : PairName) : TreeN → PairName
    | [] => z
    | _::n =>
        let y := loopName r i h z n
        (collisionName r r y (ctlName r i h y)).1

def signal (r : PairName) (i h : SixArmDecision.Seq) (z : PairName) (n : TreeN) : PairName :=
    ctlName r i h (loopName r i h z n)

def optimal (b : TreeN) (w : State) : Prop :=
    ∀ n, let z := (run b (rotor b) w n).x
         negAxis (pulse b (rotor b) w n) = 𝟘 ∧
         pos (w.inlet n) = T b*(A b*pos z + -(T b*negAxis z))

theorem ctl_axes (b : TreeN) (i : F) (hi : A b*i=𝟙) (z : C) :
        let v := control (rotor b) i c109Half z
        negAxis (collision b (rotor b) (z,v)).2 = 𝟘 ∧
        pos v = T b*(A b*pos z + -(T b*negAxis z)) := by
    intro v
    have hc (p q : F) : pos ((p+q)*c109Half,(p+ -q)*c109Half) = p ∧
            negAxis ((p+q)*c109Half,(p+ -q)*c109Half) = q := by
        change (p+q)*c109Half+(p+ -q)*c109Half=p ∧ (p+q)*c109Half+ -((p+ -q)*c109Half)=q
        rw [← right_distrib,← neg_mul,← right_distrib,neg_add,neg_neg,
            add_add_add_comm p q p,add_neg_cancel,add_zero,add_add_add_comm p q (-p),
            add_neg_cancel,zero_add,right_distrib,right_distrib,← left_distrib,← left_distrib,
            c109_half_double,mul_one,mul_one]
        exact ⟨rfl,rfl⟩
    obtain ⟨hp,hq⟩ := hc (T b*(A b*pos z+ -(T b*negAxis z))) (-(i*(T b*negAxis z)))
    change negAxis v = _ at hq
    refine ⟨?_,hp⟩
    rw [(axes b z v).2.2,hq,mul_neg,← mul_assoc,hi,one_mul,add_neg_cancel]

theorem tick (b : TreeN) (w : State) (n : TreeN) :
        ((run b (rotor b) w (s n)).x,pulse b (rotor b) w n) =
        collision b (rotor b) ((run b (rotor b) w n).x,w.inlet n) := by
    exact DarkPath.at_tick b w n

theorem no_residual (b : TreeN) (w : State) (h : optimal b w) :
        DarkPath.silent b w ∧ ∀ n, bias b (DarkPath.bank b w n) (w.inlet n) = 𝟘 := by
    refine ⟨fun n => (h n).1,?_⟩
    intro n
    rw [bias,DarkPath.bank,(h n).2,add_neg_cancel]

theorem geometric (b : TreeN) (w : State) (h : optimal b w) (n : TreeN) :
        cost b (DarkPath.bank b w n) = cl104Pow (R b) n * cost b w.x := by
    induction n with
    | nil => exact (one_mul _).symm
    | cons d n ih =>
        cases d
        have ht := DarkPath.at_tick b w n
        have hd : negAxis (collision b (rotor b) (DarkPath.bank b w n,w.inlet n)).2 = 𝟘 := by
            rw [← ht]
            exact (h n).1
        have he := (optimal_step _ _ _ hd (h n).2).2
        rw [← ht,ih] at he
        change cost b (DarkPath.bank b w (s n)) = cl104Pow (R b) (s n)*cost b w.x
        rw [cl104_pow_succ,mul_assoc]
        exact he

theorem finite_budget (b : TreeN) (w : State) (h : optimal b w) :
        ∃ I : F, 𝟘 ≤ I ∧ R b*(I+I) = cost b w.x ∧
            ∀ n, inputPrefix w.inlet n + cl104Pow (R b) n * I = I := by
    have hr := (native_outlet_survival_interval b).1
    have hp := c109_pos_add (TreeR.le_of_lt hr) hr
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    rw [mul_comm] at hi
    have hip := c109_pos_of_mul_pos hp (by rw [hi]; exact TreeR.zero_lt_one : 𝟘 < i*(R b+R b))
    refine ⟨i*cost b w.x,c109_mul_nonneg (TreeR.le_of_lt hip) (cost_nonneg _ _),?_,?_⟩
    · rw [left_distrib,← right_distrib,← mul_assoc,mul_comm _ i,hi,one_mul]
    intro n
    obtain ⟨hs,hb⟩ := no_residual b w h
    have he := DarkPath.path_identity b w hs n
    rw [DarkPath.no_loss _ _ hb,add_zero,geometric b w h,left_distrib,← right_distrib] at he
    have hh := congrArg (fun q => i*q) he
    change i*((R b+R b)*inputPrefix w.inlet n + cl104Pow (R b) n*cost b w.x) = _ at hh
    rw [left_distrib,← mul_assoc,hi,one_mul,mul_left_comm i] at hh
    exact hh

theorem budget_modulus (b : TreeN) (a : Stream) (I : F) (hI : 𝟘 ≤ I)
        (he : ∀ n, inputPrefix a n+cl104Pow (R b) n*I=I) (t : TreeN) (ht : I ≤ natR t) :
        RCauchyMod (inputPrefix a) (delay b t) := by
    intro k i j hi hj
    clear hi
    have hp : 𝟘 ≤ cl104Pow (R b) i := by
        induction i with
        | nil => exact TreeR.le_of_lt TreeR.zero_lt_one
        | cons d i ih =>
            cases d
            exact c109_mul_nonneg (TreeR.le_of_lt (native_outlet_survival_interval b).1) ih
    have hu := TreeR.add_le_add_left (inputPrefix a i) (c109_mul_nonneg hp hI)
    rw [add_zero,he] at hu
    have hd := TreeR.add_le_add_left (inputPrefix a j) (delayed_mass b t k j hj I ht)
    rw [he] at hd
    exact TreeR.le_trans hu hd

theorem named_optimal (b : TreeN) (x : C) :
        ∃ w : State, w.x=x ∧ w.stored=(fun _ => czero) ∧ optimal b w ∧
            ∃ a : TreeN → PairName, ∀ n, val (a n) = w.inlet n := by
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr (native_outlet_amplitude_pos b))
    obtain ⟨r,hr⟩ := pair_name_exists (rotor b)
    obtain ⟨z,hz⟩ := pair_name_exists x
    obtain ⟨v,hv⟩ := TreeR.exists_rep i
    obtain ⟨h,hh⟩ := TreeR.exists_rep c109Half
    let a := signal r v h z
    let w : State := ⟨x,fun n => val (a n),fun _ => czero⟩
    refine ⟨w,rfl,rfl,?_,a,fun _ => rfl⟩
    have hloop (n : TreeN) : val (loopName r v h z n) = (run b (rotor b) w n).x := by
        induction n with
        | nil => exact hz
        | cons d n ih =>
            cases d
            have ht := congrArg Prod.fst (collision_name_eq b r r (loopName r v h z n) (a n) hr)
            dsimp only at ht
            rw [hr,ih] at ht
            exact ht.trans (congrArg Prod.fst (tick b w n)).symm
    intro n
    have he : w.inlet n = control (val r) (mkR v) (mkR h) (val (loopName r v h z n)) := rfl
    rw [hr,hv,hh,hloop] at he
    have hx := ctl_axes b i hi (run b (rotor b) w n).x
    dsimp only at hx
    rw [← he,← tick] at hx
    exact hx

theorem omega_attained (p : N) (c : SixArm.Site) (b : TreeN) (x : C) :
        ∃ y : V p, ∃ I : F, let w := SixArm.read p c y
            w.x = x ∧ w.stored = (fun _ => czero) ∧ DarkPath.silent b w ∧
            (∀ n, bias b (DarkPath.bank b w n) (w.inlet n) = 𝟘) ∧
            ConvergesTo (inputPrefix w.inlet) I ∧ R b*(I+I) = cost b x ∧
            (∀ n, inputPrefix w.inlet n + cl104Pow (R b) n * I = I) ∧
            omegaHaarCompletion_pair p y y = D x + I := by
    obtain ⟨w,hx,hs,hw,ha⟩ := named_optimal b x
    obtain ⟨I,hI,hc,he⟩ := finite_budget b w hw
    obtain ⟨t,ht⟩ := TreeR.archimedean I
    have had : Admissible w.inlet := ⟨ha,delay b t,budget_modulus b w.inlet I hI he t (TreeR.le_of_lt ht)⟩
    obtain ⟨y,hy⟩ := synthesis p c x w.inlet had
    obtain ⟨hbank,hi,htape⟩ := limit_read p c x w.inlet y hy
    have hr : SixArm.read p c y = w := by
        rw [SixArm.read,hbank,hi,htape,← hx,← hs]
    obtain ⟨J,hJ,_⟩ := inlet_total_exists p c y
    rw [hi] at hJ
    have htail := TreeR.converges_mul (fixed_tail_limit b) (omegaRealConverges_constant I)
    have hsum := TreeR.converges_add hJ htail
    rw [zero_mul,add_zero,funext he] at hsum
    have heq : J = I := TreeR.limit_unique hsum (omegaRealConverges_constant I)
    rw [heq] at hJ
    obtain ⟨hd,hb⟩ := no_residual b w hw
    refine ⟨y,I,?_⟩
    rw [hr]
    exact ⟨hx,hs,hd,hb,hJ,hc.trans (congrArg (cost b) hx),he,limit_energy p c x w.inlet y hy I hJ⟩

end CNNA.DarkFeedback
