import Phase3_0187.GenesisDRPPortInverse
import Phase3_0186.GenesisDRPBankNoDrain

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless
open Energy

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "drpN3" => (TreeN.succ TreeN.two)
local notation "drpN4" => (TreeN.succ (TreeN.succ TreeN.two))
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "En" => omegaHaarCompletion_energy
local notation "C" => ffDRPState
local notation "W" => ffDRPProtectedRounds
local notation "aBack" => ffDRPBackMouth
local notation "tBack" => ffDRPBackMemory
local notation "emit" => ffDRPEmit
local notation "next" => ffDRPNext

def ffDRPCalibratedMouth (g : FFLateralSite) (f : TreeN) (a b : R) : R :=
    let c := ffRecordSelfAmplitude g f
    c*c*(a+b)

def ffDRPCalibratedTail (g : FFLateralSite) (f : TreeN) (a b : R) : List R :=
    let c := ffRecordSelfAmplitude g f
    let e₁ := c*c*c*(a + -b)
    let e₂ := (-c)*(a+b)
    let e₃ := (-c)*(a + -b)
    let t₃ := tBack g f e₃ 𝟘
    let t₂ := tBack g f e₂ t₃
    [aBack g f e₁ t₂,aBack g f e₂ t₃,aBack g f e₃ 𝟘,𝟘]

def ffDRPSourceOnly (p : N) (g : FFLateralSite) (f : TreeN) (a b : R) : H p :=
    C p g f 𝟘 𝟘 (𝟘 :: ffDRPCalibratedMouth g f a b :: ffDRPCalibratedTail g f a b) []

private def x0 : PE := PE.var o
private def x1 : PE := PE.var (s o)
private def x2 : PE := PE.var (s (s o))
private def tw : PE := PE.one + PE.one
private def e1 : PE := x0*x0*x0*x2
private def e2 : PE := (-x0)*x1
private def e3 : PE := (-x0)*x2

private theorem drp_source_t1_cert :
    polyCheck (e1*tw + (e2*tw + (e3*tw + PE.zero*x0)*x0)*x0)
      ((x0*x0*x1)*(-tw)) = true := by decide +kernel

theorem ff_drp_source_enters_mouth (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a : R) (xs : List R) :
    ffDRPProtectedRound p g f (C p g f 𝟘 𝟘 (𝟘::a::xs) []) = C p g f a 𝟘 xs [] := by
    have hh : C p g f 𝟘 𝟘 (𝟘::a::xs) [] =
        C p g f 𝟘 𝟘 (𝟘::a::xs) [𝟘+𝟘,𝟘 + -𝟘] := by
        simp only [zero_add,neg_zero,ffDRPState,ffDRPBank,
            omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    rw [hh,ff_drp_protected_driven_block p g h f hf]
    simp only [ffDRPNext,ffDRPEmit,zero_mul,zero_add,ffDRPState,ffDRPBank,ffDRPStored,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem ff_drp_calibrated_recurrence (g : FFLateralSite) (f : TreeN) (a b : R) :
    let c := ffRecordSelfAmplitude g f
    let a₀ := ffDRPCalibratedMouth g f a b
    let tail := ffDRPCalibratedTail g f a b
    let a₁ := (match tail with | x :: _ => x | _ => 𝟘)
    let a₂ := (match tail with | _ :: x :: _ => x | _ => 𝟘)
    let a₃ := (match tail with | _ :: _ :: x :: _ => x | _ => 𝟘)
    let t₁ := next g f a₀ 𝟘
    let t₂ := next g f a₁ t₁
    let t₃ := next g f a₂ t₂
    next g f a₃ t₃ = 𝟘 ∧ emit g f a₀ 𝟘 = c*c*c*(a+b) ∧
      emit g f a₁ t₁ = c*c*c*(a + -b) ∧
      emit g f a₂ t₂ = (-c)*(a+b) ∧ emit g f a₃ t₃ = (-c)*(a + -b) := by
    dsimp only
    let c := ffRecordSelfAmplitude g f
    let a₀ := ffDRPCalibratedMouth g f a b
    let e₁ := c*c*c*(a + -b)
    let e₂ := (-c)*(a+b)
    let e₃ := (-c)*(a + -b)
    let t₃ := tBack g f e₃ 𝟘
    let t₂ := tBack g f e₂ t₃
    let a₁ := aBack g f e₁ t₂
    let a₂ := aBack g f e₂ t₃
    let a₃ := aBack g f e₃ 𝟘
    change next g f a₃ (next g f a₂ (next g f a₁ (next g f a₀ 𝟘))) = 𝟘 ∧
      emit g f a₀ 𝟘 = c*c*c*(a+b) ∧
      emit g f a₁ (next g f a₀ 𝟘) = e₁ ∧
      emit g f a₂ (next g f a₁ (next g f a₀ 𝟘)) = e₂ ∧
      emit g f a₃ (next g f a₂ (next g f a₁ (next g f a₀ 𝟘))) = e₃
    have h₁ : next g f a₀ 𝟘 = tBack g f e₁ t₂ := by
        have h := polyCheck_sound (ρ := lookup [c,a+b,a + -b]) drp_source_t1_cert
        change tBack g f e₁ t₂ = a₀ * (-omegaRealTwo) at h
        unfold ffDRPNext
        rw [zero_mul,add_zero,h]
    have h₀ : emit g f a₀ 𝟘 = c*c*c*(a+b) := by
        unfold ffDRPEmit a₀ ffDRPCalibratedMouth
        rw [zero_mul,add_zero,mul_right_comm (c*c) (a+b) c]
    rw [h₁,(ff_drp_port_inverse_backward g f e₁ t₂).2,
        (ff_drp_port_inverse_backward g f e₂ t₃).2]
    exact ⟨(ff_drp_port_inverse_backward g f e₃ 𝟘).2,h₀,
        (ff_drp_port_inverse_backward g f e₁ t₂).1,
        (ff_drp_port_inverse_backward g f e₂ t₃).1,
        (ff_drp_port_inverse_backward g f e₃ 𝟘).1⟩

private theorem drp_source_stereo (d a b : R) :
    ffDRPBurstPlus (d*(a + -b)) (d*(a+b)) = d*a ∧
    ffDRPBurstMinus (d*(a + -b)) (d*(a+b)) = -(d*b) := by
    have hp (x : R) : ffDRPBurstPlus x x = x := by
        have h := (ff_drp_burst_stereo_split x x).1
        simp only [ffDRPBurstMinus,add_neg_cancel,mul_zero,add_zero] at h
        exact h
    have hm (x : R) : ffDRPBurstMinus x (-x) = x := by
        have h := (ff_drp_burst_stereo_split x (-x)).1
        simp only [ffDRPBurstPlus,add_neg_cancel,mul_zero,zero_add] at h
        exact h
    constructor
    · unfold ffDRPBurstPlus
      rw [left_distrib d a (-b),left_distrib d a b,mul_neg,add_add_add_comm,neg_add_cancel,add_zero]
      exact hp _
    · unfold ffDRPBurstMinus
      rw [left_distrib d a (-b),left_distrib d a b,mul_neg,neg_add,add_add_add_comm,add_neg_cancel,zero_add]
      have hh := hm (-(d*b))
      simp only [ffDRPBurstMinus,neg_neg] at hh
      exact hh

theorem ff_drp_source_calibrated_vectors (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : R) (n : TreeN) :
    let c := ffRecordSelfAmplitude g f
    let j := ffDRPBurstAge n
    W p g f (ffDRPSourceOnly p g f a b) (drpN4+n) =
      omegaHaarCompletion_add p
        (ffDRPStored p g ((-c)*a) (-((-c)*b)) j)
        (ffDRPStored p g ((c*c*c)*a) (-((c*c*c)*b)) (s (s j))) := by
    dsimp only
    let c := ffRecordSelfAmplitude g f
    let e₁ := c*c*c*(a + -b)
    let e₂ := (-c)*(a+b)
    let e₃ := (-c)*(a + -b)
    let t₃ := tBack g f e₃ 𝟘
    let t₂ := tBack g f e₂ t₃
    let a₀ := ffDRPCalibratedMouth g f a b
    let a₁ := aBack g f e₁ t₂
    let a₂ := aBack g f e₂ t₃
    let a₃ := aBack g f e₃ 𝟘
    have hs (x : H p) (k : TreeN) :
        W p g f x (drpN4+k) = W p g f (ffDRPProtectedRound p g f x) (drpN3+k) := by
        induction k with
        | nil => rfl
        | cons unit k ih =>
            cases unit
            change W p g f x (drpN4+s k) = W p g f (ffDRPProtectedRound p g f x) (drpN3+s k)
            rw [TreeN.add_succ drpN4 k,TreeN.add_succ drpN3 k,
                ff_drp_protected_rounds_succ,ff_drp_protected_rounds_succ,ih]
    have hl : W p g f (ffDRPSourceOnly p g f a b) (drpN4+n) =
        W p g f (C p g f a₀ 𝟘 [a₁,a₂,a₃,𝟘] []) (drpN3+n) := by
        rw [hs]
        apply congrArg (fun x => W p g f x (drpN3+n))
        unfold ffDRPSourceOnly ffDRPCalibratedTail
        exact ff_drp_source_enters_mouth p g h f hf _ _
    obtain ⟨hz,h₀,h₁,h₂,h₃⟩ := ff_drp_calibrated_recurrence g f a b
    change emit g f a₀ 𝟘 = c*c*c*(a+b) at h₀
    change emit g f a₁ (next g f a₀ 𝟘) = e₁ at h₁
    change emit g f a₂ (next g f a₁ (next g f a₀ 𝟘)) = e₂ at h₂
    change emit g f a₃ (next g f a₂ (next g f a₁ (next g f a₀ 𝟘))) = e₃ at h₃
    have hh := ff_drp_burst_capture p g h f hf a₀ a₁ a₂ a₃ hz n
    dsimp only at hh
    rw [h₀,h₁,h₂,h₃] at hh
    rw [hl,hh,(drp_source_stereo (-c) a b).1,(drp_source_stereo (-c) a b).2,
        (drp_source_stereo (c*c*c) a b).1,(drp_source_stereo (c*c*c) a b).2]


private theorem drp_source_energy_cert :
    polyCheck ((x0*x1)*(x0*x1)*tw + (x0*x0*x0*x1)*(x0*x0*x0*x1)*tw)
      ((x0*x0*tw + (x0*x0*x0)*(x0*x0*x0)*tw)*(x1*x1)) = true := by decide +kernel

theorem ff_drp_source_calibrated_register_energy (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : R) (n : TreeN) :
    let c := ffRecordSelfAmplitude g f
    let gain := c*c*omegaRealTwo + (c*c*c)*(c*c*c)*omegaRealTwo
    let y := W p g f (ffDRPSourceOnly p g f a b) (drpN4+n)
    En p (P p (ffDRPRegisterCut g false) y) = gain*(a*a) ∧
      En p (P p (ffDRPRegisterCut g true) y) = gain*(b*b) := by
    dsimp only
    rw [ff_drp_source_calibrated_vectors p g h f hf a b n]
    let c := ffRecordSelfAmplitude g f
    constructor
    · rw [ff_drp_burst_two_packet_fixed_energy]
      simp only [Bool.false_eq_true,ite_false,neg_mul, mul_neg,neg_neg]
      exact polyCheck_sound (ρ := lookup [c,a]) drp_source_energy_cert
    · rw [ff_drp_burst_two_packet_fixed_energy]
      simp only [ite_true,neg_mul, mul_neg,neg_neg]
      exact polyCheck_sound (ρ := lookup [c,b]) drp_source_energy_cert

theorem ff_drp_source_initial_register_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (a b : R) (lane : Bool) :
    P p (ffDRPRegisterCut g lane) (ffDRPSourceOnly p g f a b) = omegaHaarCompletion_zero p := by
    let site := ffDRPRegisterLane g lane
    have hl : TreeN.PathLT g.inlet.idx (s (s o)) := by
        have hi := g.inlet.lt
        change TreeN.PathLT g.inlet.idx (s (s g.arity)) at hi
        exact (congrArg (fun k => TreeN.PathLT g.inlet.idx (s (s k))) h) ▸ hi
    have hr : TreeN.PathLE (s (s o)) site.out.idx := by
        cases lane
        · exact TreeN.le_refl _
        · change TreeN.PathLE (s (s o)) (s (s (s (s o))))
          decide
    have hn : site.out.idx ≠ g.inlet.idx := by
        intro he
        exact TreeN.lt_irrefl _ (he ▸ TreeN.lt_of_lt_of_le hl hr)
    have hd : R251EdgeDisjoint (ffDRPRegisterCut g lane) (ffBufferRead g.node g.arity g.inlet) := by
        cases lane
        · apply r188SeparatedCones_disjoint
          exact omega_distinct_child_cones o g.node _ _ hn
        · apply r188SeparatedCones_disjoint
          exact omega_distinct_child_cones o g.node _ _ hn
    have ht (j : TreeN) (xs : List R) :
        P p (ffDRPRegisterCut g lane) (ffDRPTrain p g j xs) = omegaHaarCompletion_zero p := by
        induction xs generalizing j with
        | nil => exact omegaHaarCompletion_reminimize_zero p _
        | cons z zs ih =>
            have hm : P p (ffDRPRegisterCut g lane) (ffLateralIn p g j) = omegaHaarCompletion_zero p := by
                have hk : P p (ffBufferRead g.node g.arity g.inlet) (ffLateralIn p g j) =
                    ffLateralIn p g j := ff_buffer_read_same p g.node g.arity g.inlet j
                rw [← hk]
                exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd
            rw [ffDRPTrain,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
                hm,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add,ih]
    simp only [ffDRPSourceOnly,ffDRPState,ffDRPBank,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]
    exact ht o _

local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair

private theorem drp_source_register_reconstruct (p : N) (g : FFLateralSite)
    (u v r t : R) (j k : TreeN) :
    let x := A p (ffDRPStored p g u v j) (ffDRPStored p g r t k)
    A p (P p (ffDRPRegisterCut g false) x) (P p (ffDRPRegisterCut g true) x) = x := by
    dsimp only
    rw [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_add,
        (ff_drp_fixed_register_reads p g u v j).1,(ff_drp_fixed_register_reads p g r t k).1,
        (ff_drp_fixed_register_reads p g u v j).2,(ff_drp_fixed_register_reads p g r t k).2]
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold ffDRPStored
    simp only [omegaHaarCompletion_pair_add_right]
    apply add_add_add_comm

theorem ff_drp_source_effect_complete (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : R) (n : TreeN) :
    let x := ffDRPSourceOnly p g f a b
    let y := W p g f x (drpN4+n)
    En p (P p (ffDRPRegisterCut g false) y) + En p (P p (ffDRPRegisterCut g true) y) =
      En p x := by
    dsimp only
    let x := ffDRPSourceOnly p g f a b
    let y := W p g f x (drpN4+n)
    let L := P p (ffDRPRegisterCut g false) y
    let Rr := P p (ffDRPRegisterCut g true) y
    have hr : A p L Rr = y := by
        unfold L Rr y x
        rw [ff_drp_source_calibrated_vectors p g h f hf a b n]
        exact drp_source_register_reconstruct p g _ _ _ _ _ _
    have hd : R251EdgeDisjoint (ffDRPRegisterCut g false) (ffDRPRegisterCut g true) := by
        apply r188SeparatedCones_disjoint
        apply omega_distinct_child_cones o g.node
        change (s (s o)) ≠ (s (s (s (s o))))
        decide
    have hb : B p L Rr = 𝟘 := by
        unfold L Rr
        rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd,
            omegaHaarCompletion_pair_zero_right]
    change En p L + En p Rr = En p x
    rw [← ff_drp_protected_rounds_energy p g h f x (drpN4+n)]
    change _ = En p y
    rw [← hr,← omegaHaarCompletion_pair_self p (A p L Rr),omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_comm p Rr L,hb,add_zero,zero_add,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero

private theorem drp_source_rounds_pair (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (n : TreeN) (x y : H p) :
    B p (W p g f x n) (W p g f y n) = B p x y := by
    exact ff_drp_bank_rounds_pair p g h f x y n

private theorem drp_source_rounds_add (p : N) (g : FFLateralSite)
    (f : TreeN) (n : TreeN) (x y : H p) :
    W p g f (A p x y) n = A p (W p g f x n) (W p g f y n) := by
    exact ff_drp_protected_rounds_add p g f x y n

private theorem drp_source_rounds_scale (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (n : TreeN) (a : R) (x : H p) :
    W p g f (S p a x) n = S p a (W p g f x n) := by
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        drp_source_rounds_pair p g h,add_neg_cancel,mul_zero,neg_zero,add_zero]

private theorem drp_source_rounds_injective (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (n : TreeN) (x y : H p) (e : W p g f x n = W p g f y n) : x = y := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    calc
        B p z x = B p (W p g f z n) (W p g f x n) := (drp_source_rounds_pair p g h f n z x).symm
        _ = B p (W p g f z n) (W p g f y n) := congrArg (B p (W p g f z n)) e
        _ = B p z y := drp_source_rounds_pair p g h f n z y

theorem ff_drp_source_span (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : R) :
    ffDRPSourceOnly p g f a b =
      A p (S p a (ffDRPSourceOnly p g f 𝟙 𝟘)) (S p b (ffDRPSourceOnly p g f 𝟘 𝟙)) := by
    apply drp_source_rounds_injective p g h f drpN4
    rw [drp_source_rounds_add,drp_source_rounds_scale p g h,drp_source_rounds_scale p g h]
    change W p g f (ffDRPSourceOnly p g f a b) (drpN4+o) =
      A p (S p a (W p g f (ffDRPSourceOnly p g f 𝟙 𝟘) (drpN4+o)))
          (S p b (W p g f (ffDRPSourceOnly p g f 𝟘 𝟙) (drpN4+o)))
    rw [ff_drp_source_calibrated_vectors p g h f hf a b o,
        ff_drp_source_calibrated_vectors p g h f hf 𝟙 𝟘 o,
        ff_drp_source_calibrated_vectors p g h f hf 𝟘 𝟙 o]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [ffDRPStored,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        mul_one,mul_zero,zero_mul,neg_zero,add_zero,zero_add,left_distrib,neg_mul,mul_neg,neg_neg]
    simp only [mul_assoc,mul_comm,add_assoc,add_left_comm]

theorem ff_drp_source_basis_orthogonal (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) :
    B p (ffDRPSourceOnly p g f 𝟙 𝟘) (ffDRPSourceOnly p g f 𝟘 𝟙) = 𝟘 := by
    let x := ffDRPSourceOnly p g f 𝟙 𝟘
    let y := ffDRPSourceOnly p g f 𝟘 𝟙
    rw [← drp_source_rounds_pair p g h f (drpN4+o) x y]
    let q := ffDRPRegisterCut g false
    have e₁ : P p q (W p g f x (drpN4+o)) = W p g f x (drpN4+o) := by
        unfold x
        rw [ff_drp_source_calibrated_vectors p g h f hf 𝟙 𝟘 o,omegaHaarCompletion_reminimize_add,
            (ff_drp_fixed_register_reads p g _ _ _).1,(ff_drp_fixed_register_reads p g _ _ _).1]
        simp only [ffDRPStored,mul_zero,neg_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    have e₂ : P p q (W p g f y (drpN4+o)) = Z p := by
        unfold y
        rw [ff_drp_source_calibrated_vectors p g h f hf 𝟘 𝟙 o,omegaHaarCompletion_reminimize_add,
            (ff_drp_fixed_register_reads p g _ _ _).1,(ff_drp_fixed_register_reads p g _ _ _).1]
        simp only [mul_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    change B p (W p g f x (drpN4+o)) (W p g f y (drpN4+o)) = 𝟘
    calc
        _ = B p (P p q (W p g f x (drpN4+o))) (W p g f y (drpN4+o)) :=
            congrArg (fun z => B p z (W p g f y (drpN4+o))) e₁.symm
        _ = B p (W p g f x (drpN4+o)) (P p q (W p g f y (drpN4+o))) :=
            omegaHaarCompletion_reminimize_selfAdjoint p q _ _
        _ = _ := by rw [e₂,omegaHaarCompletion_pair_zero_right]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_source_enters_mouth
#print axioms LocalStar.Rootless.ff_drp_calibrated_recurrence

#print axioms LocalStar.Rootless.ff_drp_source_calibrated_vectors
#print axioms LocalStar.Rootless.ff_drp_source_calibrated_register_energy

#print axioms LocalStar.Rootless.ff_drp_source_initial_register_dark

#print axioms LocalStar.Rootless.ff_drp_source_effect_complete

#print axioms LocalStar.Rootless.ff_drp_source_span

#print axioms LocalStar.Rootless.ff_drp_source_basis_orthogonal
