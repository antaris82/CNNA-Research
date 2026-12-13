import Phase3_0187.GenesisDRPSourceCalibration
import Phase3_0187.GenesisDRPStepLemmas

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => s o
local notation "i2" => s i1
local notation "i3" => s i2
local notation "i4" => s i3
local notation "i5" => s i4
local notation "i6" => s i5
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "En" => omegaHaarCompletion_energy
local notation "X" => ffLateralOut
local notation "G" => ffDRPBank
local notation "C" => ffDRPState
local notation "J" => ffRecordAperture
local notation "emit" => ffDRPEmit
local notation "next" => ffDRPNext

def ffDRPBeforeRead (p : N) (g : FFLateralSite) (f : TreeN) (a b : R) : H p :=
    ffDRPRun p g f i6 (ffDRPSourceOnly p g f a b)

private theorem drp_before_idle (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a : R) (xs : List R) (k : TreeN) :
    ffDRPRun p g f (s (s k)) (C p g f 𝟘 𝟘 (𝟘::a::xs) []) =
      ffDRPRun p g f k (C p g f a 𝟘 xs [𝟘,𝟘]) := by
    have hn : next g f 𝟘 𝟘 = 𝟘 := by rw [ffDRPNext,zero_mul,zero_mul,zero_add]
    have he : emit g f 𝟘 𝟘 = 𝟘 := by rw [ffDRPEmit,zero_mul,zero_mul,zero_add]
    rw [ff_drp_run_succ,ff_drp_autonomous_round p g f hf,hn,he,
        ff_drp_run_succ,ff_drp_autonomous_round p g f hf,hn,he]

private theorem drp_before_bank_trailing_zero (p : N) (g : FFLateralSite) (j : TreeN) (xs : List R) :
    G p g j (xs ++ [𝟘,𝟘]) = G p g j xs := by
    induction xs generalizing j with
    | nil =>
        change A p (S p 𝟘 (X p g (s j))) (A p (S p 𝟘 (X p g (s (s j)))) (Z p)) = Z p
        rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add,omegaHaarCompletion_zero_add]
    | cons a xs ih =>
        change A p (S p a (X p g (s j))) (G p g (s j) (xs ++ [𝟘,𝟘])) =
          A p (S p a (X p g (s j))) (G p g (s j) xs)
        rw [ih]

theorem ff_drp_before_read_bank (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a b : R) :
    let c := ffRecordSelfAmplitude g f
    ffDRPBeforeRead p g f a b =
      G p g o [(-c)*(a + -b),(-c)*(a+b),c*c*c*(a + -b),c*c*c*(a+b)] := by
    dsimp only
    let c := ffRecordSelfAmplitude g f
    let e₀ := c*c*c*(a+b)
    let e₁ := c*c*c*(a + -b)
    let e₂ := (-c)*(a+b)
    let e₃ := (-c)*(a + -b)
    let t₃ := ffDRPBackMemory g f e₃ 𝟘
    let t₂ := ffDRPBackMemory g f e₂ t₃
    let a₀ := ffDRPCalibratedMouth g f a b
    let a₁ := ffDRPBackMouth g f e₁ t₂
    let a₂ := ffDRPBackMouth g f e₂ t₃
    let a₃ := ffDRPBackMouth g f e₃ 𝟘
    obtain ⟨hz,h₀,h₁,h₂,h₃⟩ := ff_drp_calibrated_recurrence g f a b
    change next g f a₃ (next g f a₂ (next g f a₁ (next g f a₀ 𝟘))) = 𝟘 at hz
    change emit g f a₀ 𝟘 = e₀ at h₀
    change emit g f a₁ (next g f a₀ 𝟘) = e₁ at h₁
    change emit g f a₂ (next g f a₁ (next g f a₀ 𝟘)) = e₂ at h₂
    change emit g f a₃ (next g f a₂ (next g f a₁ (next g f a₀ 𝟘))) = e₃ at h₃
    change ffDRPRun p g f (s (s i4)) (C p g f 𝟘 𝟘 (𝟘::a₀::[a₁,a₂,a₃,𝟘]) []) = G p g o [e₃,e₂,e₁,e₀]
    rw [drp_before_idle p g f hf]
    have hh := ff_drp_run_train p g f hf a₀ 𝟘 [a₁,a₂,a₃,𝟘] [𝟘,𝟘]
    change ffDRPRun p g f i4 (C p g f a₀ 𝟘 [a₁,a₂,a₃,𝟘] [𝟘,𝟘]) =
      C p g f 𝟘 (next g f a₃ (next g f a₂ (next g f a₁ (next g f a₀ 𝟘)))) []
        [emit g f a₃ (next g f a₂ (next g f a₁ (next g f a₀ 𝟘))),
          emit g f a₂ (next g f a₁ (next g f a₀ 𝟘)),
          emit g f a₁ (next g f a₀ 𝟘),emit g f a₀ 𝟘,𝟘,𝟘] at hh
    rw [hh,hz,h₀,h₁,h₂,h₃]
    simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    exact drp_before_bank_trailing_zero p g o [e₃,e₂,e₁,e₀]

private theorem drp_ap_add (p : N) (g : FFLateralSite) (k : TreeN) (x y : H p) :
    J p g k (A p x y) = A p (J p g k x) (J p g k y) := by
    unfold ffRecordAperture
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,neg_add]
    rw [add_add_add_comm]

private theorem drp_ap_scale (p : N) (g : FFLateralSite) (k : TreeN) (a : R) (x : H p) :
    J p g k (S p a x) = S p a (J p g k x) := by
    unfold ffRecordAperture
    rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,left_distrib,mul_neg]

private theorem drp_ap_zero (p : N) (g : FFLateralSite) (k : TreeN) :
    J p g k (Z p) = Z p := by
    unfold ffRecordAperture
    rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_reminimize_zero,p3gp_difference_zero_right]

theorem ff_drp_before_read_front (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a b : R) :
    let c := ffRecordSelfAmplitude g f
    J p g i3 (ffDRPBeforeRead p g f a b) = G p g o [(-c)*(a + -b),(-c)*(a+b)] := by
    dsimp only
    rw [ff_drp_before_read_bank p g f hf]
    simp only [ffDRPBank,drp_ap_add,drp_ap_scale,drp_ap_zero,
        ff_record_aperture_before_exit p g i3 i1 (by decide),
        ff_record_aperture_before_exit p g i3 i2 (by decide),
        ff_record_aperture_after_exit p g i3 i3 (TreeN.le_refl _),
        ff_record_aperture_after_exit p g i3 i4 (TreeN.le_of_lt (TreeN.lt_succ_self _)),
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem ff_drp_before_read_cross_write (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : R) :
    let c := ffRecordSelfAmplitude g f
    ffDRPWriteRegisters p g (J p g i3 (ffDRPBeforeRead p g f a b)) =
       ffDRPStored p g ((-c)*a) (-((-c)*b)) o := by
    dsimp only
    rw [ff_drp_before_read_front p g f hf]
    let c := ffRecordSelfAmplitude g f
    have h₁ : (-c)*a + -((-c)*b) = (-c)*(a + -b) := by rw [left_distrib,mul_neg]
    have h₂ : (-c)*a + -(-((-c)*b)) = (-c)*(a+b) := by rw [neg_neg,left_distrib]
    rw [← h₁,← h₂]
    exact ff_drp_exact_register_write p g h _ _

def ffDRPBoxRead (p : N) (g : FFLateralSite) (lane : Bool) (x : H p) : H p :=
    if lane then D p x (J p g i2 x) else J p g i2 x

theorem ff_drp_box_read_pair (p : N) (g : FFLateralSite) (u v : R) :
    ffDRPBoxRead p g false (G p g o [u,v]) = S p u (X p g i1) ∧
    ffDRPBoxRead p g true (G p g o [u,v]) = S p v (X p g i2) := by
    have hg : G p g o [u,v] = A p (S p u (X p g i1)) (S p v (X p g i2)) :=
        congrArg (A p (S p u (X p g i1))) (omegaHaarCompletion_add_zero p _)
    have hJ : J p g i2 (G p g o [u,v]) = S p u (X p g i1) := by
        rw [hg,drp_ap_add,drp_ap_scale,drp_ap_scale,
            ff_record_aperture_before_exit p g i2 i1 (TreeN.lt_succ_self _),
            ff_record_aperture_after_exit p g i2 i2 (TreeN.le_refl _),
            omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
    refine ⟨hJ,?_⟩
    change D p (G p g o [u,v]) (J p g i2 (G p g o [u,v])) = _
    rw [hJ,hg]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_comm (B p z (S p u (X p g i1))),add_assoc,add_neg_cancel,add_zero]

def ffDRPBoxFront (p : N) (g : FFLateralSite) (f : TreeN) (b : Bool) : H p :=
    J p g i3 (ffDRPBeforeRead p g f (if b then 𝟘 else 𝟙) (if b then 𝟙 else 𝟘))

theorem ff_drp_box_single_even_blind (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (lane : Bool) {α : Type} (q : H p → α)
    (even : ∀ x, q (S p (-𝟙) x) = q x) :
    q (ffDRPBoxRead p g lane (ffDRPBoxFront p g f false)) =
      q (ffDRPBoxRead p g lane (ffDRPBoxFront p g f true)) := by
    have h₀ : ffDRPBoxFront p g f false =
        G p g o [-(ffRecordSelfAmplitude g f),-(ffRecordSelfAmplitude g f)] := by
        unfold ffDRPBoxFront
        simp only [Bool.false_eq_true,ite_false,ff_drp_before_read_front p g f hf,
            neg_zero,add_zero,mul_one]
    have h₁ : ffDRPBoxFront p g f true =
        G p g o [ffRecordSelfAmplitude g f,-(ffRecordSelfAmplitude g f)] := by
        unfold ffDRPBoxFront
        simp only [ite_true,ff_drp_before_read_front p g f hf,zero_add,mul_one,mul_neg,neg_neg]
    rw [h₀,h₁]
    cases lane
    · rw [(ff_drp_box_read_pair p g _ _).1,(ff_drp_box_read_pair p g _ _).1]
      have h : S p (-(ffRecordSelfAmplitude g f)) (X p g i1) =
          S p (-𝟙) (S p (ffRecordSelfAmplitude g f) (X p g i1)) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        simp only [omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
      rw [h,even]
    · rw [(ff_drp_box_read_pair p g _ _).2,(ff_drp_box_read_pair p g _ _).2]

theorem ff_drp_box_common_gate_reads (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) :
    let c := ffRecordSelfAmplitude g f
    let a := ffDRPWriteRegisters p g (ffDRPBoxFront p g f false)
    let b := ffDRPWriteRegisters p g (ffDRPBoxFront p g f true)
    En p (P p (ffDRPRegisterCut g false) a) = c*c*(𝟙+𝟙) ∧
      En p (P p (ffDRPRegisterCut g false) b) = 𝟘 ∧
      En p (P p (ffDRPRegisterCut g true) a) = 𝟘 ∧
      En p (P p (ffDRPRegisterCut g true) b) = c*c*(𝟙+𝟙) := by
    dsimp only
    unfold ffDRPBoxFront
    simp only [Bool.false_eq_true,ite_false,ite_true,ff_drp_before_read_cross_write p g h f hf,
        mul_one,mul_zero,neg_zero,neg_neg]
    exact ⟨by rw [(ff_drp_protected_fixed_energy p g _ _ o).1,neg_mul,mul_neg,neg_neg],
        by rw [(ff_drp_protected_fixed_energy p g _ _ o).1,zero_mul,zero_mul],
        by rw [(ff_drp_protected_fixed_energy p g _ _ o).2,zero_mul,zero_mul],
        (ff_drp_protected_fixed_energy p g _ _ o).2⟩

theorem ff_drp_box_no_local_factor (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f)
    (hc : let c := ffRecordSelfAmplitude g f; c*c*(𝟙+𝟙) ≠ 𝟘)
    {α β : Type} (q₀ : H p → α) (q₁ : H p → β)
    (even₀ : ∀ x, q₀ (S p (-𝟙) x) = q₀ x)
    (even₁ : ∀ x, q₁ (S p (-𝟙) x) = q₁ x) (F : α → β → R) :
    ¬ ∀ b, F (q₀ (ffDRPBoxRead p g false (ffDRPBoxFront p g f b)))
              (q₁ (ffDRPBoxRead p g true (ffDRPBoxFront p g f b))) =
       En p (P p (ffDRPRegisterCut g false) (ffDRPWriteRegisters p g (ffDRPBoxFront p g f b))) := by
    intro hF
    obtain ⟨h₀,h₁,_,_⟩ := ff_drp_box_common_gate_reads p g h f hf
    have he := hF false
    rw [ff_drp_box_single_even_blind p g f hf false q₀ even₀,
        ff_drp_box_single_even_blind p g f hf true q₁ even₁,hF true,h₁,h₀] at he
    exact hc he.symm

theorem ff_drp_box_orthogonal_split (p : N) (g : FFLateralSite) (x : H p) :
    let l := ffDRPBoxRead p g false x
    let r := ffDRPBoxRead p g true x
    A p l r = x ∧ B p l r = 𝟘 := by
    change A p (J p g i2 x) (D p x (J p g i2 x)) = x ∧
        B p (J p g i2 x) (D p x (J p g i2 x)) = 𝟘
    constructor
    · apply omegaHaarCompletion_pair_ext p
      intro z
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
          add_comm (B p z (J p g i2 x)),add_assoc,neg_add_cancel,add_zero]
    · have h : B p (J p g i2 x) (J p g i2 x) = B p (J p g i2 x) x := by
        rw [← ff_record_aperture_selfAdjoint,ff_record_aperture_idempotent]
      rw [omegaHaarCompletion_pair_difference_right,h,add_neg_cancel]

private theorem drp_box_bank_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (lane : Bool) (k : TreeN) (bs : List R) :
    P p (ffDRPRegisterCut g lane) (G p g k bs) = Z p := by
    let site := ffDRPRegisterLane g lane
    have hl : TreeN.PathLT g.out.idx i2 := by
        have hi := g.out.lt
        change TreeN.PathLT g.out.idx (s (s g.arity)) at hi
        exact (congrArg (fun k => TreeN.PathLT g.out.idx (s (s k))) h) ▸ hi
    have hr : TreeN.PathLE i2 site.out.idx := by
        cases lane
        · exact TreeN.le_refl _
        · change TreeN.PathLE i2 i4
          decide
    have hn : site.out.idx ≠ g.out.idx := by
        intro he
        exact TreeN.lt_irrefl _ (he ▸ TreeN.lt_of_lt_of_le hl hr)
    have hd : R251EdgeDisjoint (ffDRPRegisterCut g lane) (ffBufferRead g.node g.arity g.out) := by
        cases lane
        · apply r188SeparatedCones_disjoint
          exact omega_distinct_child_cones o g.node _ _ hn
        · apply r188SeparatedCones_disjoint
          exact omega_distinct_child_cones o g.node _ _ hn
    have hh (j : TreeN) (xs : List R) : P p (ffDRPRegisterCut g lane) (G p g j xs) = Z p := by
        induction xs generalizing j with
        | nil => exact omegaHaarCompletion_reminimize_zero p _
        | cons z zs ih =>
            have hm : P p (ffDRPRegisterCut g lane) (X p g (s j)) = Z p := by
                have hk : P p (ffBufferRead g.node g.arity g.out) (X p g (s j)) = X p g (s j) :=
                    ff_buffer_read_same p g.node g.arity g.out (s j)
                rw [← hk]
                exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd
            rw [ffDRPBank,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
                hm,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add,ih]
    exact hh k bs

theorem ff_drp_before_read_register_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : R) (lane : Bool) :
    P p (ffDRPRegisterCut g lane) (ffDRPBeforeRead p g f a b) = Z p := by
    rw [ff_drp_before_read_bank p g f hf]
    exact drp_box_bank_dark p g h lane o _

private theorem drp_box_swap_off (p : N) (u v x z : H p) (hu : B p u z = 𝟘)
    (hv : B p v z = 𝟘) :
    ffDRPNormTwoSwap p u v (A p x z) =
      A p (ffDRPNormTwoSwap p u v x) z := by
    unfold ffDRPNormTwoSwap
    have hh : B p (D p u v) z = 𝟘 := by
        rw [omegaHaarCompletion_pair_difference_left,hu,hv,neg_zero,zero_add]
    rw [omegaHaarCompletion_pair_add_right,hh,add_zero]
    apply omegaHaarCompletion_pair_ext p
    intro w
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
    rw [add_assoc,add_comm (B p w z),← add_assoc]

theorem ff_drp_box_full_gate (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : R) :
    let c := ffRecordSelfAmplitude g f
    ffDRPWriteRegisters p g (ffDRPBeforeRead p g f a b) =
      A p (ffDRPStored p g ((-c)*a) (-((-c)*b)) o)
        (G p g i2 [c*c*c*(a + -b),c*c*c*(a+b)]) := by
    dsimp only
    let c := ffRecordSelfAmplitude g f
    let tail := G p g i2 [c*c*c*(a + -b),c*c*c*(a+b)]
    have hd : ffDRPBeforeRead p g f a b = A p (J p g i3 (ffDRPBeforeRead p g f a b)) tail := by
        unfold tail
        rw [ff_drp_before_read_front p g f hf,ff_drp_before_read_bank p g f hf]
        simp only [ffDRPBank,omegaHaarCompletion_add_zero,omegaHaarCompletion_add_assoc]
        rfl
    have hs (lane : Bool) : B p (ffDRPRegisterPacket p g lane o) tail = 𝟘 := by
        let site := ffDRPRegisterLane g lane
        have hv (k : TreeN) : P p (ffDRPRegisterCut g lane) (ffDRPRegisterMode p g lane k) =
            ffDRPRegisterMode p g lane k := ff_buffer_read_same p site.node site.arity site.out k
        have hv' : P p (ffDRPRegisterCut g lane) (ffDRPRegisterPacket p g lane o) =
            ffDRPRegisterPacket p g lane o := by
            unfold ffDRPRegisterPacket
            rw [omegaHaarCompletion_reminimize_add,hv,hv]
        rw [← hv',omegaHaarCompletion_reminimize_selfAdjoint,drp_box_bank_dark p g h lane,
            omegaHaarCompletion_pair_zero_right]
    have ht (lane : Bool) : B p (ffDRPPacket p g o lane) tail = 𝟘 := by
        have he : J p g i3 (ffDRPPacket p g o lane) = ffDRPPacket p g o lane := by
            unfold ffDRPPacket
            rw [drp_ap_add,drp_ap_scale,ff_record_aperture_before_exit p g i3 i1 (by decide),
                ff_record_aperture_before_exit p g i3 i2 (by decide)]
        have hh : J p g i3 tail = Z p := by
            unfold tail
            simp only [ffDRPBank,drp_ap_add,drp_ap_scale,drp_ap_zero,
                ff_record_aperture_after_exit p g i3 i3 (TreeN.le_refl _),
                ff_record_aperture_after_exit p g i3 i4 (TreeN.le_of_lt (TreeN.lt_succ_self _)),
                omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
        rw [← he,ff_record_aperture_selfAdjoint,hh,omegaHaarCompletion_pair_zero_right]
    calc
        ffDRPWriteRegisters p g (ffDRPBeforeRead p g f a b) =
            ffDRPWriteRegisters p g (A p (J p g i3 (ffDRPBeforeRead p g f a b)) tail) :=
            congrArg (ffDRPWriteRegisters p g) hd
        _ = A p (ffDRPWriteRegisters p g (J p g i3 (ffDRPBeforeRead p g f a b))) tail := by
            unfold ffDRPWriteRegisters
            rw [drp_box_swap_off p _ _ _ _ (ht false) (hs false),
                drp_box_swap_off p _ _ _ _ (ht true) (hs true)]
        _ = _ := by rw [ff_drp_before_read_cross_write p g h f hf]

theorem ff_drp_box_full_gate_energies (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : R) :
    let c := ffRecordSelfAmplitude g f
    let x := ffDRPWriteRegisters p g (ffDRPBeforeRead p g f a b)
    En p (P p (ffDRPRegisterCut g false) x) = (c*c*(𝟙+𝟙))*(a*a) ∧
      En p (P p (ffDRPRegisterCut g true) x) = (c*c*(𝟙+𝟙))*(b*b) := by
    dsimp only
    rw [ff_drp_box_full_gate p g h f hf]
    have hh (c a : R) : ((-c)*a)*((-c)*a)*(𝟙+𝟙) = (c*c*(𝟙+𝟙))*(a*a) := by
        rw [show (-c)*a = -(c*a) from neg_mul c a,neg_mul,mul_neg,neg_neg,
            mul_mul_mul_comm c a c a,mul_right_comm (c*c) (a*a) (𝟙+𝟙)]
    constructor
    · rw [omegaHaarCompletion_reminimize_add,drp_box_bank_dark p g h false,
        omegaHaarCompletion_add_zero,(ff_drp_protected_fixed_energy p g _ _ o).1,hh]
    · rw [omegaHaarCompletion_reminimize_add,drp_box_bank_dark p g h true,
        omegaHaarCompletion_add_zero,(ff_drp_protected_fixed_energy p g _ _ o).2,neg_mul,mul_neg,neg_neg,hh]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_before_read_bank
#print axioms LocalStar.Rootless.ff_drp_before_read_front
#print axioms LocalStar.Rootless.ff_drp_before_read_cross_write
#print axioms LocalStar.Rootless.ff_drp_box_read_pair
#print axioms LocalStar.Rootless.ff_drp_box_single_even_blind
#print axioms LocalStar.Rootless.ff_drp_box_common_gate_reads
#print axioms LocalStar.Rootless.ff_drp_box_no_local_factor
#print axioms LocalStar.Rootless.ff_drp_box_orthogonal_split
#print axioms LocalStar.Rootless.ff_drp_before_read_register_dark
#print axioms LocalStar.Rootless.ff_drp_box_full_gate
#print axioms LocalStar.Rootless.ff_drp_box_full_gate_energies
