import Phase3_0269.SixArmDecision

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.JointStep
open CNNA.SixArmBudget CNNA.SixArmDecision

namespace CNNA.StreamSynthesis

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "H" => OmegaHaarNamedEnergyCauchy
local notation "J" => omegaHaarNamedEnergy_class
local notation "Q" => r73HaarSqDist
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def Admissible (a : Stream) : Prop :=
    (∃ z : TreeN → PairName, ∀ j, val (z j) = a j) ∧
    ∃ μ, RCauchyMod (inputPrefix a) μ

variable (p : N) (c : SixArm.Site) (x : C) (a : Stream)
local notation "P" => preparePrefix p c x a
local notation "U" => SixArm.arriving p c.g.first
local notation "W" => SixArm.arriving p c.g.second

theorem admissible_inlet (y : V p) : Admissible (SixArm.inlet p c y) := by
    induction y using Quotient.ind with
    | _ Y => exact ⟨⟨inputName p c Y,input_name_eq p c Y⟩,⟨inletMod p Y,inlet_cauchy p c Y⟩⟩

theorem add_one (n : TreeN) :
        P (s n) = A p (r169Frame p (U n) (W n) (a n).1 (a n).2) (P n) := by
    have h := (omega_prefix_realization p c x a n).2.2.2 n (TreeN.le_refl n)
    rw [SixArm.incoming_coords] at h
    have hu : B p (U n) (P n) = 𝟘 := congrArg Prod.fst h
    have hw : B p (W n) (P n) = 𝟘 := congrArg Prod.snd h
    change SixArm.replace p c (P n) n (a n) = _
    rw [SixArm.replace,hu,hw,neg_zero,add_zero,add_zero]

theorem prefix_pair (n : TreeN) (y : V p) (hy : SixArm.bank p c y = x)
        (ha : ∀ i, i <ₚ n → SixArm.inlet p c y i = a i) :
        B p (P n) y = D x + inputPrefix a n := by
    induction n with
    | nil =>
        let l := cl104U p c.g.first c.k
        let r := cl104U p c.g.second c.l
        have hl : B p l y = x.1 := congrArg Prod.fst hy
        have hr : B p r y = x.2 := congrArg Prod.snd hy
        change B p (r169Frame p l r x.1 x.2) y = D x + 𝟘
        rw [r169Frame_pair_left,hl,hr,add_zero]
        rfl
    | cons d n ih =>
        cases d
        have hv := ha n (TreeN.lt_succ_self n)
        rw [SixArm.incoming_coords] at hv
        have hu : B p (U n) y = (a n).1 := congrArg Prod.fst hv
        have hw : B p (W n) y = (a n).2 := congrArg Prod.snd hv
        have he := ih (fun i hi => ha i (TreeN.lt_trans hi (TreeN.lt_succ_self n)))
        change B p (P (s n)) y = D x + (D (a n) + inputPrefix a n)
        rw [add_one,omegaHaarCompletion_pair_add_left,r169Frame_pair_left,hu,hw,he,add_left_comm]
        rfl

theorem prefix_dist (n m : TreeN) (h : n ≤ₚ m) :
        Q p (P m) (P n) = inputPrefix a m + -inputPrefix a n := by
    have he := omega_prefix_realization p c x a m
    have hnm := prefix_pair p c x a n (P m) he.1 (fun i hi => he.2.2.1 i (TreeN.lt_of_lt_of_le hi h))
    rw [r73HaarSqDist,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p (P m) (P n),hnm,
        prefix_prepare_energy,prefix_prepare_energy,add_neg_cancel,neg_zero,add_zero,
        neg_add,add_add_add_comm,add_neg_cancel,zero_add]

theorem prefix_cauchy (μ : TreeN → TreeN) (hc : RCauchyMod (inputPrefix a) μ) :
        OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p (P n)) μ := by
    apply (r73_haarCauchy_iff_sqDist p P μ).2
    intro k n m hn hm
    have hb (i j : TreeN) (hi : μ k ≤ₚ i) (hj : μ k ≤ₚ j) :
            inputPrefix a i + -inputPrefix a j ≤ E k := by
        have hh := TreeR.add_le_add_right (-inputPrefix a j) (hc k i j hi hj)
        rw [add_comm (inputPrefix a j) _,add_assoc,add_neg_cancel,add_zero] at hh
        exact hh
    rcases TreeN.le_total m n with h|h
    · rw [prefix_dist p c x a m n h]
      exact hb n m hn hm
    · rw [p3g_sqdist_symm,prefix_dist p c x a n m h]
      exact hb m n hm hn

def arrivingName (f : FFLateralSite) : TreeN → H p
    | [] => ffNamedBlock p f.node f.arity (ffBufferWord f.arity f.out o)
    | _::j => ffNamedBlock p f.node f.arity (ffBufferWord f.arity f.inlet j)

theorem arriving_name (f : FFLateralSite) (n : TreeN) :
        J p (arrivingName p f n) = SixArm.arriving p f n := by
    cases n <;> rfl

def incrementName (z : TreeN → PairName) (n : TreeN) : H p :=
    omegaHaarNamedSum p
        (omegaHaarNamedScale p (z n).1 (arrivingName p c.g.first n))
        (omegaHaarNamedScale p (z n).2 (arrivingName p c.g.second n))

def sumsName (u : H p) (z : TreeN → PairName) : TreeN → H p
    | [] => u
    | _::n => omegaHaarNamedSum p (incrementName p c z n) (sumsName u z n)

theorem prefix_names (z : TreeN → PairName) (hz : ∀ j, val (z j) = a j) :
        ∃ v : TreeN → H p, ∀ n, J p (v n) = P n := by
    obtain ⟨u,hu⟩ : ∃ v : H p, J p v = SixArm.prepare p c x :=
        Quotient.exists_rep (SixArm.prepare p c x)
    refine ⟨sumsName p c u z,?_⟩
    intro n
    induction n with
    | nil => exact hu
    | cons d n ih =>
        cases d
        change A p (r169Frame p (J p (arrivingName p c.g.first n)) (J p (arrivingName p c.g.second n))
            (val (z n)).1 (val (z n)).2) (J p (sumsName p c u z n)) = P (s n)
        rw [add_one,ih,hz,arriving_name,arriving_name]

theorem synthesis (ha : Admissible a) : ∃ y, OmegaHaarCompletionConverges p P y := by
    obtain ⟨⟨z,hz⟩,μ,hc⟩ := ha
    obtain ⟨v,hv⟩ := prefix_names p c x a z hz
    exact omegaHaarCompletion_complete_of_named p P μ (prefix_cauchy p c x a μ hc) v hv

theorem limit_read (y : V p) (h : OmegaHaarCompletionConverges p P y) :
        SixArm.bank p c y = x ∧ SixArm.inlet p c y = a ∧
        SixArm.tape p c y = (fun _ => czero) := by
    refine ⟨?_,?_,?_⟩
    · apply Prod.ext
      · exact p3g_pair_eventually_constant p P y (cl104U p c.g.first c.k) h x.1 o
          (fun n _ => congrArg Prod.fst (omega_prefix_realization p c x a n).1)
      · exact p3g_pair_eventually_constant p P y (cl104U p c.g.second c.l) h x.2 o
          (fun n _ => congrArg Prod.snd (omega_prefix_realization p c x a n).1)
    · funext i
      have ha (n : TreeN) (hn : s i ≤ₚ n) :
              (B p (U i) (P n), B p (W i) (P n)) = a i := by
          rw [← SixArm.incoming_coords]
          exact (omega_prefix_realization p c x a n).2.2.1 i (TreeN.lt_of_succ_le hn)
      rw [SixArm.incoming_coords]
      exact Prod.ext (p3g_pair_eventually_constant p P y (U i) h (a i).1 (s i)
          (fun n hn => congrArg Prod.fst (ha n hn)))
          (p3g_pair_eventually_constant p P y (W i) h (a i).2 (s i)
          (fun n hn => congrArg Prod.snd (ha n hn)))
    · funext i
      have ht (n : TreeN) : SixArm.tape p c (P n) i = czero :=
          congrFun (omega_prefix_realization p c x a n).2.1 i
      exact Prod.ext (p3g_pair_eventually_constant p P y (ffLateralOut p c.g.first (s i)) h 𝟘 o
          (fun n _ => congrArg Prod.fst (ht n)))
          (p3g_pair_eventually_constant p P y (ffLateralOut p c.g.second (s i)) h 𝟘 o
          (fun n _ => congrArg Prod.snd (ht n)))

theorem realization_iff :
        (∃ y : V p, SixArm.bank p c y = x ∧ SixArm.inlet p c y = a ∧
            SixArm.tape p c y = (fun _ => czero)) ↔ Admissible a := by
    constructor
    · rintro ⟨y,_,ha,_⟩
      rw [← ha]
      exact admissible_inlet p c y
    · intro ha
      obtain ⟨y,hy⟩ := synthesis p c x a ha
      exact ⟨y,limit_read p c x a y hy⟩

theorem limit_energy (y : V p) (h : OmegaHaarCompletionConverges p P y)
        (I : F) (hI : ConvergesTo (inputPrefix a) I) :
        B p y y = D x + I := by
    have hc := p3g_strong_energy_converges p P y h
    have he (n : TreeN) : omegaHaarCompletion_energy p (P n) = D x + inputPrefix a n := by
        rw [← omegaHaarCompletion_pair_self,prefix_prepare_energy]
    rw [omegaHaarCompletion_pair_self]
    simp only [he] at hc
    exact TreeR.limit_unique hc (TreeR.converges_add (omegaRealConverges_constant _) hI)

theorem projection_balance (y : V p) (hx : SixArm.bank p c y = x) (hi : SixArm.inlet p c y = a)
        (n : TreeN) :
        Q p y (P n) + (D x + inputPrefix a n) = B p y y := by
    have he := prefix_pair p c x a n y hx (fun i _ => congrFun hi i)
    rw [r73HaarSqDist,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p y (P n),he,prefix_prepare_energy,add_neg_cancel,neg_zero,
        add_zero,LocalStar.sub_add_cancel']

theorem tail_identity (y : V p) (h : OmegaHaarCompletionConverges p P y)
        (I : F) (hI : ConvergesTo (inputPrefix a) I) (n : TreeN) :
        Q p y (P n) + inputPrefix a n = I := by
    obtain ⟨hx,hi,_⟩ := limit_read p c x a y h
    have he := projection_balance p c x a y hx hi n
    rw [limit_energy p c x a y h I hI,add_left_comm] at he
    have hh := congrArg (fun w => -D x + w) he
    change -D x + (D x + (Q p y (P n) + inputPrefix a n)) = -D x + (D x + I) at hh
    rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at hh
    exact hh

theorem exact_modulus (y : V p) (h : OmegaHaarCompletionConverges p P y)
        (μ : TreeN → TreeN) (hμ : RCauchyMod (inputPrefix a) μ) (k n : TreeN) (hn : μ k ≤ₚ n) :
        Q p y (P n) ≤ E k := by
    apply p3c_limit_sqdist_bound p P y h n n
    intro m hm
    rw [prefix_dist p c x a n m hm]
    have hh := TreeR.add_le_add_right (-inputPrefix a n) (hμ k m n (TreeN.le_trans hn hm) hn)
    rw [add_comm (inputPrefix a n) _,add_assoc,add_neg_cancel,add_zero] at hh
    exact hh

theorem least_bound (y : V p) (hx : SixArm.bank p c y = x) (hi : SixArm.inlet p c y = a)
        (I : F) (hI : ConvergesTo (inputPrefix a) I) : D x + I ≤ B p y y := by
    have hc := TreeR.converges_add (omegaRealConverges_constant (D x)) hI
    have hl := TreeR.lub_of_monotone_converges (f:=fun i => D x + inputPrefix a i)
        (fun _ _ h => TreeR.add_le_add_left (D x) (prefix_mono a h)) hc
    · apply hl.2
      rintro u ⟨n,rfl⟩
      have he := TreeR.add_le_add_right (D x + inputPrefix a n) (r73_sqDist_nonneg p y (P n))
      rw [zero_add,projection_balance p c x a y hx hi n] at he
      exact he

theorem equality_characterization (y z : V p) (h : OmegaHaarCompletionConverges p P y)
        (hx : SixArm.bank p c z = x) (hi : SixArm.inlet p c z = a) :
        B p z z = B p y y ↔ z = y := by
    constructor
    · intro he
      apply omegaHaarCompletion_limit_unique p P z y _ h
      apply (r73_haarConverges_iff_sqDist p P z).2
      intro k
      obtain ⟨n,hn⟩ := (r73_haarConverges_iff_sqDist p P y).1 h k
      refine ⟨n,?_⟩
      intro i hi'
      obtain ⟨hy,hya,_⟩ := limit_read p c x a y h
      have hh := projection_balance p c x a z hx hi i
      rw [he,← projection_balance p c x a y hy hya i] at hh
      have he' := congrArg (fun w => w + -(D x + inputPrefix a i)) hh
      change Q p z (P i) + (D x + inputPrefix a i) + -(D x + inputPrefix a i) =
          Q p y (P i) + (D x + inputPrefix a i) + -(D x + inputPrefix a i) at he'
      rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at he'
      rw [he']
      exact hn i hi'
    · intro he
      rw [he]


theorem unique_minimal_synthesis (ha : Admissible a) :
        ∃ y : V p, ∃ I : F,
            SixArm.bank p c y = x ∧ SixArm.inlet p c y = a ∧
            SixArm.tape p c y = (fun _ => czero) ∧
            ConvergesTo (inputPrefix a) I ∧
            OmegaHaarCompletionConverges p P y ∧
            B p y y = D x + I ∧
            (∀ n, Q p y (P n) + inputPrefix a n = I) ∧
            (∀ z : V p, SixArm.bank p c z = x → SixArm.inlet p c z = a →
                B p y y ≤ B p z z ∧ (B p z z = B p y y ↔ z = y)) := by
    obtain ⟨y,h⟩ := synthesis p c x a ha
    obtain ⟨hx,hi,ht⟩ := limit_read p c x a y h
    obtain ⟨I,hI,_⟩ := inlet_total_exists p c y
    rw [hi] at hI
    have he := limit_energy p c x a y h I hI
    refine ⟨y,I,hx,hi,ht,hI,h,he,tail_identity p c x a y h I hI,?_⟩
    intro z hz hza
    refine ⟨?_,(equality_characterization p c x a y z h hz hza)⟩
    rw [he]
    exact least_bound p c x a z hz hza I hI

end CNNA.StreamSynthesis
