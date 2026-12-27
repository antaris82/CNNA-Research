import Phase3_0270.JointReduction

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain
open CNNA.ReducedScores
namespace CNNA.EarlyInlet

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "W" => omegaHaarCompletion_energy
local notation "R" => nativeOutletSurvival
local notation "P" => cl104Pow
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE

private theorem more (x : F) {y : F} (hy : 𝟘 ≤ y) : x ≤ x+y := by
    have h := TreeR.add_le_add_left x hy
    rw [add_zero] at h
    exact h

private theorem contract {x r : F} (hx : 𝟘 ≤ x) (hr : r ≤ 𝟙) : r*x ≤ x := by
    have h := TreeR.mul_le_mul_of_nonneg_left hx hr
    rw [mul_one,mul_comm] at h
    exact h

private theorem nn1 : (𝟘 : F) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one

theorem axis_bound (d : Bool) (x : C) : weight d x ≤ D x := by
    rw [← split]
    cases d
    · exact more _ (minus_nonneg _)
    · rw [add_comm]
      exact more _ (plus_nonneg _)

theorem tally_last (f : C → F) (a : Stream) (n : TreeN) :
        tally f (s n) a = f (a n) + tally f n a := by
    induction n generalizing a with
    | nil => rfl
    | cons j n ih =>
        cases j
        change f (a o) + tally f (s n) (tailS a) = f (a (s n))+(f (a o)+tally f n (tailS a))
        rw [ih,← add_assoc,add_comm (f (a o)),add_assoc]
        rfl

theorem tally_bound (a : Stream) (n : TreeN) (d : Bool) :
        tally (weight d) n a ≤ inputPrefix a n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons j n ih =>
        cases j
        change tally (weight d) (s n) a ≤ D (a n)+inputPrefix a n
        rw [tally_last]
        exact TreeR.add_le_add (axis_bound d (a n)) ih

private theorem mixing_axis (a q : F) (x w : C) (d : Bool) :
        axis d (mix (a,q) (x,w)).2 = q * axis d x + a * axis d w := by
    cases d
    · change q*x.1+a*w.1+(q*x.2+a*w.2) = q*(x.1+x.2)+a*(w.1+w.2)
      rw [add_add_add_comm,← left_distrib,← left_distrib]
    · change q*x.1+a*w.1+ -(q*x.2+a*w.2) = q*(x.1+ -x.2)+a*(w.1+ -w.2)
      rw [neg_add,add_add_add_comm,← mul_neg,← mul_neg,← left_distrib,← left_distrib]

private theorem scale_axis (r : F) (x : C) (d : Bool) :
        axis d (scale r x) = r*axis d x := by
    cases d
    · change r*x.1+r*x.2 = r*(x.1+x.2)
      rw [left_distrib]
    · change r*x.1+ -(r*x.2) = r*(x.1+ -x.2)
      rw [left_distrib,mul_neg]

private theorem scaled (r : F) (x : C) (d : Bool) :
        weight d (scale r x) = r*r*weight d x := by
    rw [weight,scale_axis,mul_mul_mul_comm r _ r,mul_assoc]
    rfl

theorem mixing_bound (a q : F) (ha : a*a ≤ 𝟙) (x w : C) (d : Bool) (B : F) (hx : D x ≤ B)
        (t i : F) (ht : 𝟘 ≤ t) (hi : 𝟘 ≤ i) (hinv : t*i=𝟙) :
        weight d (mix (a,q) (x,w)).2 ≤ (𝟙+t)*weight d w + (q*q)*((𝟙+i)*B) := by
    have he : axis d (scale (-q) x) =
            axis d (scale a w) + -axis d (mix (a,q) (x,w)).2 := by
        rw [scale_axis,scale_axis,mixing_axis,add_comm (q*_),neg_add,← add_assoc,
            add_neg_cancel,zero_add,neg_mul]
    have h := point d _ _ _ he t i hi hinv
    rw [scaled,scaled,neg_mul,mul_neg,neg_neg,← add_assoc] at h
    have hw := contract (positive_weight d w) ha
    have h1 := TreeR.mul_le_mul_of_nonneg_left (c109_add_nonneg nn1 ht) hw
    rw [right_distrib,one_mul] at h1
    have h2 := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg q)
        (TreeR.mul_le_mul_of_nonneg_left (c109_add_nonneg nn1 hi) (TreeR.le_trans (axis_bound d x) hx))
    apply TreeR.le_trans h
    rw [mul_left_comm (𝟙+i) (q*q)]
    exact TreeR.add_le_add h1 h2


private theorem first_le (v : C × C) : D v.1 ≤ total v :=
    more _ (norm_nonneg _)

theorem local_both (b : TreeN) (x w : C) (d : Bool) (B : F) (hx : D x + D w ≤ B)
        (t i : F) (ht : 𝟘 ≤ t) (hi : 𝟘 ≤ i) (hinv : t*i=𝟙) :
        let y := (mix (rotor b) (x,w)).2
        let z := cl104Beta b * cl104Beta b * ((𝟙+i)*B)
        weight d y ≤ (𝟙+t)*weight d w + z ∧ weight d w ≤ (𝟙+t)*weight d y + z := by
    intro y z
    let h := mix (rotor b) (x,w)
    have ha := TreeR.le_of_lt (native_outlet_survival_interval b).2
    have hu : D h.1 ≤ B := by
        apply TreeR.le_trans (first_le h)
        unfold h
        rw [mix_total _ (rotor_unit b)]
        exact hx
    refine ⟨mixing_bound _ _ ha x w d B (TreeR.le_trans (first_le (x,w)) hx) t i ht hi hinv,?_⟩
    have h1 := mixing_bound (cl104A b) (-cl104Beta b) ha h.1 h.2 d B hu t i ht hi hinv
    have eq : mix (r173RotationInv (rotor b)) (h.1,h.2) = (x,w) :=
        mix_back (rotor b) (rotor_unit b) (x,w)
    change mix (cl104A b,-cl104Beta b) (h.1,h.2) = (x,w) at eq
    rw [eq,neg_mul,mul_neg,neg_neg] at h1
    exact h1

theorem pulse_both (p : N) (c : SixArm.Site) (x : V p) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (n : TreeN) (d : Bool) (t i : F)
        (ht : 𝟘 ≤ t) (hi : 𝟘 ≤ i) (hinv : t*i=𝟙) :
        let y := pulse b u (SixArm.read p c x) n
        let w := SixArm.inlet p c x n
        let z := cl104Beta b * cl104Beta b * ((𝟙+i)*W p x)
        weight d y ≤ (𝟙+t)*weight d w + z ∧ weight d w ≤ (𝟙+t)*weight d y + z := by
    let v := SixArm.read p c x
    have h : D (run b u v n).x + D (v.inlet n) ≤ W p x := by
        apply TreeR.le_trans (TreeR.add_le_add_right _ (active_budget b u hu v n))
        rw [add_assoc,add_comm (inputPrefix _ _),← omegaHaarCompletion_pair_self]
        exact ReadBudget.joint_budget p c x (s n)
    have e : pulse b u v n = (mix (rotor b) ((run b u v n).x,v.inlet n)).2 := by
        change (mix (rotor b) ((run b u v n).x,(run b u v n).inlet o)).2 = _
        rw [inlet_clock,TreeN.add_zero]
    intro y w z
    have hy : y = (mix (rotor b) ((run b u v n).x,v.inlet n)).2 := e
    rw [hy]
    exact local_both b _ _ d _ h t i ht hi hinv


private theorem survival_le_one (b n : TreeN) : P (R b) n ≤ 𝟙 := by
    have h := FixedOmega.pow_anti b (TreeN.zero_le n)
    rw [cl104_pow_zero] at h
    exact h

private theorem survival_nn (b n : TreeN) : 𝟘 ≤ P (R b) n :=
    OmegaTerminalDecision.reserve_nonnegative b n

theorem discounted (b : TreeN) (A J : F) (hJ : 𝟘 ≤ J)
        (S T f g : TreeN → F) (hS : S o = 𝟘) (hT : T o = 𝟘)
        (hs : ∀ n, S (s n) = f n+S n) (ht : ∀ n, T (s n) = g n+T n)
        (hd : ∀ n, f n ≤ A*g n+(cl104Beta b*cl104Beta b)*J) (n : TreeN) :
        P (R b) n*S n ≤ P (R b) n*(A*T n) + gain b n*J := by
    induction n with
    | nil =>
        change P (R b) o*S o ≤ P (R b) o*(A*T o)+gain b o*J
        rw [hS,hT,gain_zero,mul_zero,mul_zero,mul_zero,zero_mul,add_zero]
        exact TreeR.le_refl _
    | cons j n ih =>
        cases j
        have h1 := TreeR.mul_le_mul_of_nonneg_left (survival_nn b (s n)) (hd n)
        rw [left_distrib] at h1
        have hc := contract (c109_mul_nonneg (c109_mul_self_nonneg (cl104Beta b)) hJ)
            (survival_le_one b (s n))
        have h2 := TreeR.le_trans h1 (TreeR.add_le_add_left _ hc)
        have h3 := TreeR.mul_le_mul_of_nonneg_left
            (TreeR.le_of_lt (native_outlet_survival_interval b).1) ih
        rw [left_distrib,← mul_assoc,← cl104_pow_succ,← mul_assoc,← cl104_pow_succ,← mul_assoc (R b) (gain b n)] at h3
        have h4 := TreeR.add_le_add h2 h3
        have hg : gain b (s n) = R b*gain b n+cl104Beta b*cl104Beta b := gain_next b n
        rw [← left_distrib,add_add_add_comm,← left_distrib,← left_distrib,← right_distrib,
            add_comm (cl104Beta b * cl104Beta b),← hg] at h4
        change P (R b) (s n)*S (s n) ≤ P (R b) (s n)*(A*T (s n)) + gain b (s n)*J
        rw [hs,ht]
        exact h4

theorem comparison (b n : TreeN) (B S T t i : F) (ht : 𝟘 ≤ t)
        (hs : S ≤ B) (hT : T ≤ B) (h0 : 𝟘 ≤ T)
        (hd : P (R b) n*S ≤ P (R b) n*((𝟙+t)*T) + gain b n*((𝟙+i)*B)) :
        S ≤ T + (t*B + gain b n*((𝟙+i)*B+B)) := by
    have h1 := contract (c109_mul_nonneg (c109_add_nonneg nn1 ht) h0) (survival_le_one b n)
    have h2 := TreeR.le_trans hd (TreeR.add_le_add_right _ h1)
    have h3 := TreeR.add_le_add h2 (TreeR.mul_le_mul_of_nonneg_left (gain_nonneg b n) hs)
    have he : P (R b) n+gain b n = 𝟙 := by
        rw [gain,add_comm 𝟙,← add_assoc,add_neg_cancel,zero_add]
    rw [← right_distrib,he,one_mul,right_distrib,one_mul,add_assoc,add_assoc,← left_distrib] at h3
    exact TreeR.le_trans h3 (TreeR.add_le_add_left _ (TreeR.add_le_add_right _
        (TreeR.mul_le_mul_of_nonneg_left ht hT)))


theorem both (p : N) (c : SixArm.Site) (x : V p) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (n : TreeN) (d : Bool) (t i : F)
        (ht : 𝟘 ≤ t) (hi : 𝟘 ≤ i) (hinv : t*i=𝟙) :
        let S := SixArm.score p c b u (weight d) x n
        let T := tally (weight d) n (SixArm.inlet p c x)
        let e := t*W p x+gain b n*((𝟙+i)*W p x+W p x)
        S ≤ T+e ∧ T ≤ S+e := by
    intro S T e
    let v := SixArm.read p c x
    let f := fun j => weight d (pulse b u v j)
    let g := fun j => weight d (v.inlet j)
    let L := book (weight d) b u v
    let H := fun j => tally (weight d) j v.inlet
    have hs : S = L n := SixArm.score_eq p c b u hu (weight d) x n
    have hS : L n ≤ W p x := hs ▸ score_bound p c b u hu x n d
    have hT : H n ≤ W p x := by
        rw [← omegaHaarCompletion_pair_self]
        exact TreeR.le_trans (tally_bound _ _ _) (incoming_budget p c x n)
    have hJ := c109_mul_nonneg (c109_add_nonneg nn1 hi) (omegaHaarCompletion_energy_nonneg p x)
    have hf (j : TreeN) : L (s j) = f j + L j := rfl
    have hg (j : TreeN) : H (s j) = g j + H j := tally_last _ _ _
    rw [hs]
    constructor
    · exact comparison b n _ _ _ _ _ ht hS hT (tally_nonneg _ (positive_weight d) n v.inlet)
        (discounted b (𝟙+t) _ hJ L H f g rfl rfl hf hg
            (fun j => (pulse_both p c x b u hu j d t i ht hi hinv).1) n)
    · exact comparison b n _ _ _ _ _ ht hT hS (book_nonneg _ (positive_weight d) b u v n)
        (discounted b (𝟙+t) _ hJ H L g f rfl rfl hg hf
            (fun j => (pulse_both p c x b u hu j d t i ht hi hinv).2) n)

theorem early_uniform (p : N) (x : V p) (L : TreeN → TreeN)
        (hl : ConvergesTo (fun b => gain b (L b)) 𝟘) (k : TreeN) :
        ∃ m : TreeN, ∀ b, m ≤ₚ b → ∀ (c : SixArm.Site) (u : C), r173RotationUnit u →
        ∀ n, n ≤ₚ L b → ∀ d, Near k (SixArm.score p c b u (weight d) x n)
            (tally (weight d) n (SixArm.inlet p c x)) := by
    obtain ⟨j,hj⟩ := dyadic (W p x) (s k)
    rw [mul_comm] at hj
    have hp : 𝟘 < E j := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
    have hi0 : 𝟘 ≤ i := TreeR.le_of_lt (c109_pos_of_mul_pos hp
        (by rw [mul_comm,hi]; exact TreeR.zero_lt_one : 𝟘 < i*E j))
    let J := (𝟙+i)*W p x+W p x
    have hJ : 𝟘 ≤ J := c109_add_nonneg (c109_mul_nonneg (c109_add_nonneg nn1 hi0)
        (omegaHaarCompletion_energy_nonneg p x)) (omegaHaarCompletion_energy_nonneg p x)
    have h := TreeR.converges_mul hl (omegaRealConverges_constant J)
    rw [zero_mul] at h
    obtain ⟨m,hm⟩ := h (s k)
    refine ⟨m,?_⟩
    intro b hb c u hu n hn d
    have hm' := (hm b hb).1
    change gain b (L b)*J ≤ 𝟘+E (s k) at hm'
    rw [zero_add] at hm'
    have h1 := TreeR.mul_le_mul_of_nonneg_left hJ (FixedOmega.gain_mono b hn)
    rw [mul_comm,mul_comm J] at h1
    have h2 := TreeR.add_le_add hj (TreeR.le_trans h1 hm')
    rw [half] at h2
    have hb' := both p c x b u hu n d _ _ (TreeR.le_of_lt hp) hi0 hi
    exact ⟨TreeR.le_trans hb'.1 (TreeR.add_le_add_left _ h2),
        TreeR.le_trans hb'.2 (TreeR.add_le_add_left _ h2)⟩


theorem tally_sum (a : Stream) (n : TreeN) :
        tally (weight false) n a+tally (weight true) n a = inputPrefix a n := by
    induction n with
    | nil => exact add_zero _
    | cons j n ih =>
        cases j
        change tally (weight false) (s n) a+tally (weight true) (s n) a =
            D (a n)+inputPrefix a n
        rw [tally_last,tally_last,add_add_add_comm,ih]
        exact congrArg (fun z => z + inputPrefix a n) (split (a n))

theorem tally_concat (d : Bool) (a : Stream) (n m : TreeN) :
        tally (weight d) (n+m) a =
        tally (weight d) m (fun j => a (n+j))+tally (weight d) n a := by
    induction m with
    | nil =>
        change tally (weight d) (n+o) a = 𝟘+tally (weight d) n a
        rw [TreeN.add_zero,zero_add]
    | cons j m ih =>
        cases j
        change tally (weight d) (n+s m) a =
            tally (weight d) (s m) (fun j => a (n+j))+tally (weight d) n a
        rw [TreeN.add_succ,tally_last,tally_last,ih,add_assoc]

theorem tally_mono (d : Bool) (a : Stream) {m n : TreeN} (h : m ≤ₚ n) :
        tally (weight d) m a ≤ tally (weight d) n a := by
    obtain ⟨j,hj⟩ := TreeN.exists_of_le h
    rw [hj,tally_concat,add_comm]
    exact more _ (tally_nonneg _ (positive_weight d) _ _)

local notation "NK" => OmegaHaarNamedEnergyCauchy
local notation "J" => omegaHaarNamedEnergy_class

def channelName (d : Bool) (z : PairName) : SixArmDecision.Seq :=
    if d then minusName z else plusName z

def sumName (d : Bool) (a : TreeN → PairName) : TreeN → SixArmDecision.Seq
    | [] => constSeq 𝟘
    | _::n => addSeq (channelName d (a n)) (sumName d a n)

theorem sum_name (p : N) (c : SixArm.Site) (X : NK p) (d : Bool) (n : TreeN) :
        mkR (sumName d (inputName p c X) n) =
            tally (weight d) n (SixArm.inlet p c (J p X)) := by
    induction n with
    | nil => rfl
    | cons j n ih =>
        cases j
        have h (z : PairName) : mkR (channelName d z) = weight d (val z) := by
            cases d <;> rfl
        change mkR (channelName d (inputName p c X n)) + mkR (sumName d (inputName p c X) n) =
            tally (weight d) (s n) (SixArm.inlet p c (J p X))
        rw [tally_last,ih,h,input_name_eq]

theorem after_mod (p : N) (c : SixArm.Site) (X : NK p) (d : Bool) (k n : TreeN)
        (hn : inletMod p X k ≤ₚ n) :
        tally (weight d) n (SixArm.inlet p c (J p X)) ≤
            tally (weight d) (inletMod p X k) (SixArm.inlet p c (J p X)) + E k := by
    obtain ⟨j,hj⟩ := TreeN.exists_of_le hn
    rw [hj,tally_concat,add_comm]
    exact TreeR.add_le_add_left _ (TreeR.le_trans (tally_bound _ _ _)
        (named_inlet_tail p c X k j))

def tower (p : N) (c : SixArm.Site) (X : NK p) (d : Bool) : TrackedCauchyTower QStar where
    r := sumName d (inputName p c X)
    ν := inletMod p X
    cauchy := by
        intro k i j hi hj
        rw [sum_name,sum_name]
        exact TreeR.le_trans (after_mod p c X d k i hi)
            (TreeR.add_le_add_right _ (tally_mono d _ hj))

theorem named_limit (p : N) (c : SixArm.Site) (X : NK p) (d : Bool) :
        ConvergesTo (fun n => tally (weight d) n (SixArm.inlet p c (J p X))) (tower p c X d).limit := by
    have e : (fun n => mkR ((tower p c X d).r n)) =
            (fun n => tally (weight d) n (SixArm.inlet p c (J p X))) := funext (sum_name p c X d)
    rw [← e]
    exact (tower p c X d).tower_converges

def mass (p : N) (c : SixArm.Site) (x : V p) (d : Bool) : F :=
    Quotient.lift (fun X => (tower p c X d).limit) (by
        intro X Y h
        have e : J p X = J p Y := Quotient.sound h
        have hX := named_limit p c X d
        rw [e] at hX
        exact TreeR.limit_unique hX (named_limit p c Y d)) x

theorem mass_limit (p : N) (c : SixArm.Site) (x : V p) (d : Bool) :
        ConvergesTo (fun n => tally (weight d) n (SixArm.inlet p c x)) (mass p c x d) := by
    induction x using Quotient.ind with
    | _ X => exact named_limit p c X d

theorem mass_split (p : N) (c : SixArm.Site) (x : V p) :
        ConvergesTo (inputPrefix (SixArm.inlet p c x)) (mass p c x false + mass p c x true) := by
    have h := TreeR.converges_add (mass_limit p c x false) (mass_limit p c x true)
    have eq : (fun n => tally (weight false) n (SixArm.inlet p c x) +
        tally (weight true) n (SixArm.inlet p c x)) = inputPrefix (SixArm.inlet p c x) :=
        funext (tally_sum (SixArm.inlet p c x))
    rw [eq] at h
    exact h


theorem mass_lub (p : N) (c : SixArm.Site) (x : V p) (d : Bool) :
        (∀ n, tally (weight d) n (SixArm.inlet p c x) ≤ mass p c x d) ∧
        ∀ v, (∀ n, tally (weight d) n (SixArm.inlet p c x) ≤ v) → mass p c x d ≤ v := by
    have h := TreeR.lub_of_monotone_converges
        (f:=fun n => tally (weight d) n (SixArm.inlet p c x))
        (fun _ _ h => tally_mono d _ h) (mass_limit p c x d)
    refine ⟨fun n => h.1 _ ⟨n,rfl⟩,?_⟩
    intro v hv
    apply h.2
    rintro y ⟨n,rfl⟩
    exact hv n

theorem mass_uniform (p : N) (x : V p) (k : TreeN) :
        ∃ m : TreeN, ∀ n, m ≤ₚ n → ∀ c d,
            Near k (tally (weight d) n (SixArm.inlet p c x)) (mass p c x d) := by
    induction x using Quotient.ind with
    | _ X =>
        refine ⟨inletMod p X k,?_⟩
        intro n hn c d
        have h := mass_lub p c (J p X) d
        have hp : 𝟘 ≤ E k := by
            rw [← ofQ_zero]
            exact ofQ_le_ofQ (eps_nonneg _)
        refine ⟨TreeR.le_trans (h.1 n) (more _ hp),?_⟩
        apply h.2
        intro j
        have hm := after_mod p c X d k (TreeN.maxN (inletMod p X k) j) (TreeN.le_maxN_left _ _)
        exact TreeR.le_trans (tally_mono d _ (TreeN.le_maxN_right _ _))
            (TreeR.le_trans hm (TreeR.add_le_add_right _ (tally_mono d _ hn)))

private theorem merge {x y z : F} {k : TreeN}
        (h : x ≤ y+E (s k)) (g : y ≤ z+E (s k)) : x ≤ z+E k := by
    have hh := TreeR.le_trans h (TreeR.add_le_add_right (E (s k)) g)
    rw [add_assoc,half] at hh
    exact hh

theorem mass_window (p : N) (x : V p) (L : TreeN → TreeN)
        (hl : ConvergesTo (fun b => gain b (L b)) 𝟘) (k : TreeN) :
        ∃ m j : TreeN, ∀ b, j ≤ₚ b → ∀ (c : SixArm.Site) (u : C), r173RotationUnit u →
        ∀ n, m ≤ₚ n → n ≤ₚ L b → ∀ d,
            Near k (SixArm.score p c b u (weight d) x n) (mass p c x d) := by
    obtain ⟨m,hm⟩ := mass_uniform p x (s k)
    obtain ⟨j,hj⟩ := early_uniform p x L hl (s k)
    refine ⟨m,j,?_⟩
    intro b hb c u hu n h1 h2 d
    have hs := hj b hb c u hu n h2 d
    have ht := hm n h1 c d
    exact ⟨merge hs.1 ht.1,merge ht.2 hs.2⟩

theorem mass_early (p : N) (x : V p) (L : TreeN → TreeN)
        (hL : JointReduction.Deep L) (hl : ConvergesTo (fun b => gain b (L b)) 𝟘) (k : TreeN) :
        ∃ j : TreeN, ∀ b, j ≤ₚ b → ∀ (c : SixArm.Site) (u : C), r173RotationUnit u →
        ∀ d, Near k (SixArm.score p c b u (weight d) x (L b)) (mass p c x d) := by
    obtain ⟨m,j,hj⟩ := mass_window p x L hl k
    obtain ⟨i,hi⟩ := hL m
    refine ⟨TreeN.maxN i j,?_⟩
    intro b hb c u hu
    exact hj b (TreeN.le_trans (TreeN.le_maxN_right i j) hb) c u hu (L b)
        (hi b (TreeN.le_trans (TreeN.le_maxN_left i j) hb)) (TreeN.le_refl _)

private theorem diff {a b : F} {k : TreeN} (h : Near k a b) :
        a + -b ≤ 𝟘+E k ∧ 𝟘 ≤ a + -b + E k := by
    have h1 := TreeR.add_le_add_right (-b) h.1
    rw [add_comm b,add_assoc,add_neg_cancel,add_zero] at h1
    have h2 := TreeR.add_le_add_right (-b) h.2
    rw [add_neg_cancel,add_assoc,add_comm (E k),← add_assoc] at h2
    rw [zero_add]
    exact ⟨h1,h2⟩

theorem early_difference (p : N) (x : V p) (L : TreeN → TreeN)
        (hl : ConvergesTo (fun b => gain b (L b)) 𝟘)
        (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ b, r173RotationUnit (u b)) (d : Bool) :
        ConvergesTo (fun b => SixArm.score p (c b) b (u b) (weight d) x (L b) +
            -tally (weight d) (L b) (SixArm.inlet p (c b) x)) 𝟘 := by
    intro k
    obtain ⟨m,hm⟩ := early_uniform p x L hl k
    exact ⟨m,fun b hb => diff (hm b hb (c b) (u b) (hu b) (L b) (TreeN.le_refl _) d)⟩

theorem atom_difference (p : N) (x : V p) (L : TreeN → TreeN)
        (hL : JointReduction.Deep L) (hl : ConvergesTo (fun b => gain b (L b)) 𝟘)
        (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ b, r173RotationUnit (u b)) (d : Bool) :
        ConvergesTo (fun b => SixArm.score p (c b) b (u b) (weight d) x (L b) +
            -mass p (c b) x d) 𝟘 := by
    intro k
    obtain ⟨m,hm⟩ := mass_early p x L hL hl k
    exact ⟨m,fun b hb => diff (hm b hb (c b) (u b) (hu b) d)⟩


theorem atom_iff (p : N) (x : V p) (L : TreeN → TreeN)
        (hL : JointReduction.Deep L) (hl : ConvergesTo (fun b => gain b (L b)) 𝟘)
        (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ b, r173RotationUnit (u b)) (d : Bool) (v : F) :
        ConvergesTo (fun b => mass p (c b) x d) v ↔
        ConvergesTo (fun b => SixArm.score p (c b) b (u b) (weight d) x (L b)) v := by
    constructor
    · intro h k
      obtain ⟨m,hm⟩ := mass_early p x L hL hl (s k)
      obtain ⟨j,hj⟩ := h (s k)
      refine ⟨TreeN.maxN m j,?_⟩
      intro b hb
      have ha := hm b (TreeN.le_trans (TreeN.le_maxN_left _ _) hb) (c b) (u b) (hu b) d
      have ht := hj b (TreeN.le_trans (TreeN.le_maxN_right _ _) hb)
      exact ⟨merge ha.1 ht.1,merge ht.2 ha.2⟩
    · intro h k
      obtain ⟨m,hm⟩ := mass_early p x L hL hl (s k)
      obtain ⟨j,hj⟩ := h (s k)
      refine ⟨TreeN.maxN m j,?_⟩
      intro b hb
      have ha := hm b (TreeN.le_trans (TreeN.le_maxN_left _ _) hb) (c b) (u b) (hu b) d
      have ht := hj b (TreeN.le_trans (TreeN.le_maxN_right _ _) hb)
      exact ⟨merge ha.2 ht.1,merge ht.2 ha.1⟩

theorem reduced_atom_iff (p : N) (x : V p)
        (e : TreeN → OmegaHaarAnchorIndex) (he : ReducedDecision.Exhausts e)
        (H : TreeN → TreeN) (hH : JointReduction.Deep H)
        (L : TreeN → TreeN) (hL : JointReduction.Deep L)
        (hl : ConvergesTo (fun b => gain b (L b)) 𝟘)
        (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ b, r173RotationUnit (u b)) (d : Bool) (v : F) :
        ConvergesTo (fun b => mass p (c b) x d) v ↔
        ConvergesTo (fun b => SixArm.score p (c b) b (u b) (weight d)
            (JointReduction.cut p (c b) x (e b) (H b)) (L b)) v := by
    exact (atom_iff p x L hL hl c u hu d v).trans
        (JointReduction.joint_limits p x e he H hH c (fun b => b) u hu L d v)

local notation "cn" => (natCast : TreeN → QStar)

theorem short_gain (L : TreeN → TreeN)
        (h : ConvergesTo (fun b => ofQ (cn (L b)*(c109T b*c109T b))) 𝟘) :
        ConvergesTo (fun b => gain b (L b)) 𝟘 := by
    have he : (fun b => sumRL (omegaChildPrefix (L b)) (outletMass (R b))) =
        (fun b => gain b (L b)) := funext (fun b => outlet_mass_prefix (R b) (L b))
    rw [← he]
    exact short_window_mass_limit L h

theorem fast_gain : ConvergesTo (fun b => gain b (r248Arity b)) 𝟘 := by
    have he : (fun b => sumRL (omegaChildPrefix (r248Arity b)) (outletMass (R b))) =
        (fun b => gain b (r248Arity b)) := funext (fun b => outlet_mass_prefix (R b) (r248Arity b))
    rw [← he]
    exact fast_window_mass_limit

theorem fast_deep : JointReduction.Deep r248Arity := by
    intro m
    exact ⟨m,fun b hb => TreeN.le_trans hb (TreeN.le_trans (TreeN.le_succ b) (TreeN.le_succ (s b)))⟩

theorem fast_atom (p : N) (x : V p) (c : SixArm.Site) (u : TreeN → C)
        (hu : ∀ b, r173RotationUnit (u b)) (d : Bool) :
        ConvergesTo (fun b => SixArm.score p c b (u b) (weight d) x (r248Arity b)) (mass p c x d) :=
    (atom_iff p x r248Arity fast_deep fast_gain (fun _ => c) u hu d _).mp
        (omegaRealConverges_constant _)


end CNNA.EarlyInlet
