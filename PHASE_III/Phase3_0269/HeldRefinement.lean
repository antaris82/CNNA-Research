import Phase3_0269.HeldBudget

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.InletMotion CNNA.ExteriorChoice
open CNNA.HeldTurns CNNA.HeldBudget

namespace CNNA.HeldRefinement

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "a" => cl104A
local notation "q" => cl104Beta
local notation "U" => r173RotationOne

def hsq (b : TreeN) : F := D (csub (rotor b) U)

theorem chord_identity (b : TreeN) : hsq b=(𝟙+ -a b)+(𝟙+ -a b) := by
    have hu : a b*a b+q b*q b=𝟙 := rotor_unit b
    have h : hsq b=(a b*a b+q b*q b)+(𝟙+ -(a b+a b)) := by
        change (a b+ -𝟙)*(a b+ -𝟙)+(q b+ -𝟘)*(q b+ -𝟘)=_
        let A := PE.var o
        let Q := PE.var (s o)
        exact polyCheck_sound (lookup [a b,q b]) (show polyCheck
            ((A+ -PE.one)*(A+ -PE.one)+(Q+ -PE.zero)*(Q+ -PE.zero))
            ((A*A+Q*Q)+(PE.one+ -(A+A))) = true from by decide +kernel)
    rw [h,hu,neg_add,add_add_add_comm,← add_assoc]

theorem chord_margin (b : TreeN) : a b*hsq b ≤ q b*q b := by
    have hu : a b*a b+q b*q b=𝟙 := rotor_unit b
    have h : q b*q b+ -(a b*hsq b)=baseCost b := by
        rw [chord_identity,baseCost,cl104_beta_sq_rational,← native_outlet_emission_factor]
        change (𝟙+ -(a b*a b))+ -(a b*((𝟙+ -a b)+(𝟙+ -a b))) = _
        let A := PE.var o
        exact polyCheck_sound (lookup [a b]) (show polyCheck
            ((PE.one+ -(A*A))+ -(A*((PE.one+ -A)+(PE.one+ -A))))
            ((PE.one+ -A)*(PE.one+ -A)) = true from by decide +kernel)
    exact c109_le_of_sub_nonneg (h.symm ▸ c109_mul_self_nonneg (𝟙+ -a b))

theorem recip_nonneg (b : TreeN) : 𝟘 ≤ recip b := by
    unfold recip
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos (cl104_beta_sq_pos b)))

def upkeep (b n : TreeN) (x : C) : F := (recip b*(natR n*baseCost b))*D x
def extra (b : TreeN) (u x : C) (v : TreeN → C) (n : TreeN) : F :=
    (recip b*(a b*chordSum u v n))*D x

theorem cost_split (b : TreeN) (u x : C) (v : TreeN → C) (n : TreeN)
        (hu : r173RotationUnit u) (hv : ∀ k, r173RotationUnit (v k)) :
        inputPrefix (planned b u x v) n=upkeep b n x+extra b u x v n := by
    have h := congrArg (fun z : F => recip b*z) (sum_cost b u x v n hu hv)
    rw [← mul_assoc (recip b) (q b*q b),mul_comm (recip b) (q b*q b),recip_sq,one_mul,
        ← mul_assoc (recip b),left_distrib,right_distrib] at h
    exact h

theorem extra_cap (b : TreeN) (u x : C) (v : TreeN → C) (n : TreeN) (K : F)
        (hK : 𝟘 ≤ K) (h : chordSum u v n ≤ hsq b*K) :
        extra b u x v n ≤ K*D x := by
    have h1 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (native_outlet_amplitude_pos b)) h
    rw [← mul_assoc] at h1
    have h2 := TreeR.mul_le_mul_of_nonneg_left hK (chord_margin b)
    rw [mul_comm K, mul_comm K] at h2
    have h3 := TreeR.mul_le_mul_of_nonneg_left (recip_nonneg b) (TreeR.le_trans h1 h2)
    rw [← mul_assoc (recip b) (q b*q b) K,mul_comm (recip b) (q b*q b),recip_sq,one_mul] at h3
    have h4 := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg x) h3
    rw [mul_comm (D x),mul_comm (D x)] at h4
    exact h4

theorem base_margin (b : TreeN) : baseCost b ≤ (q b*q b)*(𝟙+ -a b) := by
    have h : (q b*q b)*(𝟙+ -a b)+ -baseCost b = a b*baseCost b := by
        rw [baseCost,cl104_beta_sq_rational,← native_outlet_emission_factor]
        change (𝟙+ -(a b*a b))*(𝟙+ -a b)+ -((𝟙+ -a b)*(𝟙+ -a b))=_
        let A := PE.var o
        exact polyCheck_sound (lookup [a b]) (show polyCheck
            ((PE.one+ -(A*A))*(PE.one+ -A)+ -((PE.one+ -A)*(PE.one+ -A)))
            (A*((PE.one+ -A)*(PE.one+ -A))) = true from by decide +kernel)
    apply c109_le_of_sub_nonneg
    rw [h,baseCost]
    exact c109_mul_nonneg (TreeR.le_of_lt (native_outlet_amplitude_pos b)) (c109_mul_self_nonneg _)

theorem upkeep_cap (b n : TreeN) (x : C) :
        upkeep b n x ≤ (natR n*hsq b)*D x := by
    have hn : (𝟘 : F) ≤ natR n := by
        unfold natR
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (natCast_nonneg n)
    have h := TreeR.mul_le_mul_of_nonneg_left (recip_nonneg b) (base_margin b)
    rw [← mul_assoc (recip b) (q b*q b),mul_comm (recip b) (q b*q b),recip_sq,one_mul] at h
    have h0 : 𝟘 ≤ 𝟙+ -a b := TreeR.le_trans
        (c109_mul_nonneg (recip_nonneg b) (c109_mul_self_nonneg _)) h
    have h1 : 𝟙+ -a b ≤ hsq b := by
        rw [chord_identity]
        have hh := TreeR.add_le_add_right (𝟙+ -a b) h0
        rw [zero_add] at hh
        exact hh
    have h2 := TreeR.mul_le_mul_of_nonneg_left hn (TreeR.le_trans h h1)
    rw [← mul_assoc,mul_comm (natR n) (recip b),mul_assoc] at h2
    have h3 := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg x) h2
    rw [mul_comm (D x),mul_comm (D x)] at h3
    exact h3

theorem total_cap (b : TreeN) (u x : C) (v : TreeN → C) (n : TreeN)
        (K T : F) (hK : 𝟘 ≤ K) (h : chordSum u v n ≤ hsq b*K)
        (ht : natR n*hsq b ≤ T)
        (hu : r173RotationUnit u) (hv : ∀ k, r173RotationUnit (v k)) :
        inputPrefix (planned b u x v) n ≤ (T+K)*D x := by
    rw [cost_split b u x v n hu hv,right_distrib]
    apply TreeR.add_le_add _ (extra_cap b u x v n K hK h)
    have h1 := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg x) ht
    rw [mul_comm (D x),mul_comm (D x)] at h1
    exact TreeR.le_trans (upkeep_cap b n x) h1

theorem quiet_prefix (f : Stream) (h : ∀ j, f j=czero) (n : TreeN) :
        inputPrefix f n=𝟘 := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change D (f n)+inputPrefix f n=𝟘
        rw [h,ih,add_zero]
        unfold r173RotationNorm czero
        rw [zero_mul,zero_add]

theorem release_energy (p : N) (c : SixArm.Site) (b : TreeN) (u x : C) (v : TreeN → C)
        (n k : TreeN) (hu : r173RotationUnit u) (hv : ∀ j, r173RotationUnit (v j)) :
        let y := SixArm.path p c b u (HeldTurns.prepare p c b u x v n) n
        SixArm.score p c b u plus y k+SixArm.score p c b u minus y k =
            D x+ -((cl104Pow (a b) k*cl104Pow (a b) k)*D x) := by
    intro y
    have he := omega_prefix_balance p c b u hu y k
    have hq : inputPrefix (SixArm.inlet p c y) k=𝟘 :=
        quiet_prefix _ (blank_after p c b u x v n hu) k
    rw [hq,add_zero,bank_reaches p c b u x v n n hu (TreeN.le_refl n),
        desired_norm x v hv,released_bank p c b u x v n k hu] at he
    rw [scalar_norm,outletPhase,r173Rotation_norm_mul,
        show D (r240Powers u k)=𝟙 from power_unit u hu k,mul_one,desired_norm x v hv] at he
    have h := congrArg (fun z : F => -(cl104Pow (a b) k*cl104Pow (a b) k*D x)+z) he
    rw [← add_assoc,neg_add_cancel,zero_add,add_comm (-(cl104Pow (a b) k*cl104Pow (a b) k*D x)) (D x)] at h
    exact h

theorem chord_sum_cap (u : C) (v : TreeN → C) (n : TreeN) (C₀ : F)
        (h : ∀ j, TreeN.PathLT j n → D (csub u (v j)) ≤ C₀) :
        chordSum u v n ≤ natR n*C₀ := by
    induction n with
    | nil =>
        change (𝟘 : F) ≤ natR o*C₀
        rw [show (natR o : F)=𝟘 from ofQ_zero,zero_mul]
        exact TreeR.le_refl _
    | cons d n ih =>
        cases d
        change D (csub u (v n))+chordSum u v n ≤ natR (s n)*C₀
        rw [count_succ,right_distrib,one_mul]
        exact TreeR.add_le_add (h n (TreeN.lt_succ_self n))
            (ih (fun j hj => h j (TreeN.lt_trans hj (TreeN.lt_succ_self n))))

theorem extra_per_turn (b : TreeN) (u x : C) (v : TreeN → C) (n : TreeN) (K : F)
        (hK : 𝟘 ≤ K)
        (h : ∀ j, TreeN.PathLT j n → D (csub u (v j)) ≤ hsq b*K) :
        extra b u x v n ≤ (natR n*K)*D x := by
    have hc := chord_sum_cap u v n (hsq b*K) h
    rw [← mul_assoc,mul_comm (natR n) (hsq b),mul_assoc] at hc
    have hn : (𝟘 : F) ≤ natR n := by
        unfold natR
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (natCast_nonneg n)
    exact extra_cap b u x v n (natR n*K) (c109_mul_nonneg hn hK) hc

theorem actual_cost_split (p : N) (c : SixArm.Site) (b : TreeN) (u x : C)
        (v : TreeN → C) (n : TreeN) (hu : r173RotationUnit u) (hv : ∀ j, r173RotationUnit (v j)) :
        let y := HeldTurns.prepare p c b u x v n
        inputPrefix (SixArm.inlet p c y) n = upkeep b n x+extra b u x v n := by
    dsimp only
    unfold HeldTurns.prepare
    rw [prefix_same _ (planned b u x v) n
        (omega_prefix_realization p c x (planned b u x v) n).2.2.1]
    exact cost_split b u x v n hu hv

theorem instant_throughput (p : N) (c : SixArm.Site) (b : TreeN) (u x : C)
        (v : TreeN → C) (n j : TreeN) (hu : r173RotationUnit u) (hv : ∀ k, r173RotationUnit (v k))
        (hj : TreeN.PathLT j n) :
        let y := SixArm.path p c b u (HeldTurns.prepare p c b u x v n) j
        D (SixArm.tape p c (SixArm.step p c b u y) o)=D (SixArm.inlet p c y o) := by
    intro y
    have h := one_tick_balance b u hu (SixArm.read p c y)
    rw [← SixArm.read_step p c b u hu] at h 
    change D (SixArm.bank p c (SixArm.step p c b u y))+D (SixArm.tape p c (SixArm.step p c b u y) o) =
        D (SixArm.bank p c y)+D (SixArm.inlet p c y o) at h
    have h1 : D (SixArm.bank p c y)=D x := by
        rw [bank_reaches p c b u x v n j hu (TreeN.le_of_lt hj),desired_norm x v hv]
    have h2 : D (SixArm.bank p c (SixArm.step p c b u y))=D x := by
        change D (SixArm.bank p c (SixArm.path p c b u (HeldTurns.prepare p c b u x v n) (s j)))=D x
        rw [bank_reaches p c b u x v n (s j) hu (TreeN.succ_le_of_lt hj),desired_norm x v hv]
    rw [h1,h2] at h
    have hc := congrArg (fun z : F => -D x+z) h
    rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at hc
    exact hc

theorem actual_total_cap (p : N) (c : SixArm.Site) (b : TreeN) (u x : C)
        (v : TreeN → C) (n : TreeN) (K T : F) (hK : 𝟘 ≤ K)
        (h : chordSum u v n ≤ hsq b*K) (ht : natR n*hsq b ≤ T)
        (hu : r173RotationUnit u) (hv : ∀ j, r173RotationUnit (v j)) :
        let y := HeldTurns.prepare p c b u x v n
        omegaHaarCompletion_pair p y y ≤ D x+(T+K)*D x := by
    intro y
    rw [total_prepared p c b u x v n]
    exact TreeR.add_le_add_left (D x) (total_cap b u x v n K T hK h ht hu hv)

end CNNA.HeldRefinement
