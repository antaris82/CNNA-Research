import Phase3_0187.GenesisDRPPortInverse
import Phase3_0186.GenesisDRPBankNoDrain
import Phase3_0186.GenesisDRPProtectedBurst

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.PaperFReserveSuppression

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "k" => TreeN.one
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPRecordCoordinates
local notation "U" => ffDRPProtectedRound
local notation "W" => ffDRPProtectedRounds
local notation "C" => ffDRPState
local notation "T" => ffDRPStored
local notation "X" => ffLateralOut
local notation "M" => ffRecordSelfAmplitude
local notation "D" => ffDRPNext
local notation "E" => ffDRPEmit
local notation "h2" => ofQ (eps (K := QStar) k)

def fresh (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) (n : TreeN) (b : Bool) : F :=
    R p g (W p g f x (s n)) b o

theorem fresh_boundary (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (x : H p) (n : TreeN) (b : Bool) :
    fresh p g f x n b = ffDRPSourceCoordinate p g (W p g f x n) b := by
    rw [fresh,ff_drp_protected_rounds_succ,ff_drp_exact_regional_update p g h]
    rfl

theorem fresh_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) (n : TreeN) (b : Bool) :
    fresh p g f (A p x y) n b = fresh p g f x n b + fresh p g f y n b := by
    unfold fresh ffDRPRecordCoordinates
    rw [ff_drp_protected_rounds_add,omegaHaarCompletion_pair_add_right,left_distrib]

private theorem older_zero (p : N) (g : FFLateralSite) (a d : F) (j : TreeN) (b : Bool) :
    R p g (T p g a d (s (s (s (s j))))) b o = 𝟘 := by
    let l := ffDRPRegisterLane g b
    have hh (i r : TreeN) (hi : TreeN.PathLT i r) :
        B p (ffDRPRegisterMode p g b i) (ffDRPRegisterMode p g b r) = 𝟘 :=
        (ff_buffer_arm_gram p l.node l.arity l.out).2 i r (fun h => TreeN.lt_irrefl _ (h ▸ hi))
    have step {i r : TreeN} (h : TreeN.PathLE i r) : TreeN.PathLE (s i) (s r) :=
        TreeN.succ_le_of_lt (TreeN.lt_succ_of_le h)
    have h₁ := TreeN.lt_succ_of_le (step (step (step (TreeN.zero_le j))))
    have h₀ := TreeN.lt_trans (TreeN.lt_succ_self (s (s o))) h₁
    have h₂ := TreeN.lt_succ_self (s (s (s (s j))))
    have hz : B p (ffDRPRegisterPacket p g b (s (s o)))
        (ffDRPRegisterPacket p g b (s (s (s (s j))))) = 𝟘 := by
        simp only [ffDRPRegisterPacket,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
          hh _ _ h₀,hh _ _ h₁,hh _ _ (TreeN.lt_trans h₀ h₂),hh _ _ (TreeN.lt_trans h₁ h₂),add_zero]
    rw [← ff_drp_record_coords_regional]
    have hp : omegaHaarCompletion_reminimize p (ffDRPRegisterCut g b) (T p g a d (s (s (s (s j))))) =
        omegaHaarCompletion_scale p (if b then d else a) (ffDRPRegisterPacket p g b (s (s (s (s j))))) := by
        cases b
        · exact (ff_drp_fixed_register_reads p g a d _).1
        · exact (ff_drp_fixed_register_reads p g a d _).2
    rw [hp,ffDRPRecordCoordinates,omegaHaarCompletion_pair_scale_right]
    change h2 * ((if b then d else a) * B p (ffDRPRegisterPacket p g b (s (s o))) (ffDRPRegisterPacket p g b (s (s (s (s j)))))) = 𝟘
    rw [hz,mul_zero,mul_zero]

theorem old_invisible (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f j : TreeN) (a d : F) (n : TreeN) (b : Bool) :
    fresh p g f (T p g a d (s (s j))) n b = 𝟘 := by
    unfold fresh
    have hr : ∃ i, W p g f (T p g a d (s (s j))) n = T p g a d (s (s i)) := by
        induction n with
        | nil => exact ⟨j,rfl⟩
        | cons r n ih =>
            cases r
            obtain ⟨i,hi⟩ := ih
            refine ⟨s (s i),?_⟩
            rw [show W p g f _ (UnitChild.only :: n) = _ from ff_drp_protected_rounds_succ p g f _ n,
                hi,ff_drp_protected_retains p g h]
    obtain ⟨i,hi⟩ := hr
    rw [ff_drp_protected_rounds_succ,hi,ff_drp_protected_retains p g h,older_zero]

theorem old_bank_no_feedback (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f j : TreeN) (ps : List (F × F)) (x : H p) (n : TreeN) (b : Bool) :
    fresh p g f (A p x (ffDRPOldBank p g j ps)) n b = fresh p g f x n b := by
    have hz : fresh p g f (ffDRPOldBank p g j ps) n b = 𝟘 := by
        induction ps generalizing j with
        | nil =>
            rw [fresh_boundary p g h,ff_drp_bank_old_rounds p g h,ffDRPOldBank,
                ffDRPSourceCoordinate,omegaHaarCompletion_pair_zero_right,mul_zero]
        | cons z ps ih =>
            obtain ⟨a,d⟩ := z
            rw [ffDRPOldBank,fresh_add,old_invisible p g h,ih,zero_add]
    rw [fresh_add,hz,add_zero]

theorem fresh_step (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) (n : TreeN) (b : Bool) :
    fresh p g f x (s n) b = fresh p g f (U p g f x) n b := by
    have hr (m : TreeN) : W p g f x (s m) = W p g f (U p g f x) m := by
        induction m with
        | nil => rfl
        | cons r m ih =>
            cases r
            exact congrArg (U p g f) ih
    rw [fresh,hr (s n)]
    rfl

def cell (p : N) (g : FFLateralSite) (a t u v w : F) : H p :=
    C p g k a t [u,𝟘] [v,w]

theorem cell_update (p : N) (g : FFLateralSite) (h : g.arity = o)
    (a t u v w : F) :
    U p g k (cell p g a t u v w) =
        A p (cell p g 𝟘 (D g k u (D g k a t)) 𝟘 (E g k u (D g k a t)) (E g k a t))
            (T p g (ffDRPBurstPlus v w) (ffDRPBurstMinus v w) (s (s o))) := by
    have hf : TreeN.PathLE g.arity k := h ▸ TreeN.zero_le _
    have hr := ff_drp_protected_driven_block p g h k hf a t u 𝟘
        (ffDRPBurstPlus v w) (ffDRPBurstMinus v w) []
    obtain ⟨hl,hd⟩ := ff_drp_burst_stereo_split v w
    dsimp only at hr
    rw [hl,hd] at hr
    unfold cell
    rw [hr]
    simp only [ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem fresh_cell_succ (p : N) (g : FFLateralSite) (h : g.arity = o)
    (a t u v w : F) (n : TreeN) (b : Bool) :
    fresh p g k (cell p g a t u v w) (s n) b =
        fresh p g k (cell p g 𝟘 (D g k u (D g k a t)) 𝟘 (E g k u (D g k a t)) (E g k a t)) n b := by
    rw [fresh_step,cell_update p g h,fresh_add,old_invisible p g h,add_zero]

theorem fresh_cell_zero (p : N) (g : FFLateralSite) (h : g.arity = o)
    (a t u v w : F) (b : Bool) :
    fresh p g k (cell p g a t u v w) o b = h2 * (v + (if b then -𝟙 else 𝟙) * w) := by
    have hf : TreeN.PathLE g.arity k := h ▸ TreeN.zero_le _
    have ht (i : TreeN) : B p (X p g i) (ffRecordTransverse p g k) = 𝟘 := by
        have hx : omegaHaarCompletion_reminimize p (ffBufferRead g.node g.arity g.out) (X p g i) = X p g i :=
            ff_buffer_read_same p g.node g.arity g.out i
        rw [← hx,omegaHaarCompletion_reminimize_selfAdjoint,ff_record_foreign_transverse_dark p g k hf,
            omegaHaarCompletion_pair_zero_right]
    have hi (i j : TreeN) : B p (X p g i) (ffLateralIn p g j) = 𝟘 :=
        ff_buffer_arms_orthogonal p g.node g.arity g.out g.inlet
            (fun he => g.separate (congrArg Child.idx he)) i j
    have hg : ffCycleGram p (X p g) := ff_buffer_arm_gram p g.node g.arity g.out
    rw [fresh_boundary p g h]
    change ffDRPSourceCoordinate p g (cell p g a t u v w) b = _
    simp only [ffDRPSourceCoordinate,ffDRPPacket,cell,ffDRPState,ffDRPTrain,ffDRPBank,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,ht,hi,hg.1,
        hg.2 (s o) o (by decide),hg.2 (s (s o)) o (by decide),
        hg.2 (s o) (s (s o)) (by decide),hg.2 (s (s o)) (s o) (by decide),
        omegaHaarCompletion_pair_zero_right,mul_zero,add_zero,zero_add,mul_one]

    rw [mul_comm w]

private theorem mul_nz {x y : F} (hx : x ≠ 𝟘) (hy : y ≠ 𝟘) : x*y ≠ 𝟘 := by
    intro he
    exact hy (TreeR.eq_zero_of_mul_eq_zero_of_ne hx he)

private theorem q_nz {x : QStar} (h : x ≠ 𝟘) : ofQ x ≠ 𝟘 :=
    fun he => h (TreeR.ofQ_injective he)

set_option maxRecDepth 8192 in
private theorem coeff_nz (g : FFLateralSite) (h : g.arity = o) :
    M g k ≠ 𝟘 ∧ (∀ b : Bool, M g k + (if b then -𝟙 else 𝟙) ≠ 𝟘) ∧
        omegaRealTwo * ((𝟙 + -ffRecordAngle g k) * ffRecordAngle g k) ≠ 𝟘 := by
    rw [(ff_drp_binary_ternary_coeffs g h).1,(ff_drp_binary_ternary_coeffs g h).2]
    refine ⟨q_nz (of_decide_eq_false (inst := decEqK _ _) rfl),?_,
        q_nz (of_decide_eq_false (inst := decEqK _ _) rfl)⟩
    intro b
    cases b
    · change ofQ ffDRPCQ + ofQ (𝟙 : QStar) ≠ 𝟘
      rw [← ofQ_add]
      exact q_nz (of_decide_eq_false (inst := decEqK _ _) rfl)
    · change ofQ ffDRPCQ + -ofQ (𝟙 : QStar) ≠ 𝟘
      rw [← ofQ_neg,← ofQ_add]
      exact q_nz (of_decide_eq_false (inst := decEqK _ _) rfl)

theorem reserve_transfer (p : N) (g : FFLateralSite) (h : g.arity = o)
    (t v w : F) (b : Bool) :
    fresh p g k (cell p g 𝟘 t 𝟘 v w) k b =
        h2 * (E g k 𝟘 t * (M g k + (if b then -𝟙 else 𝟙))) := by
    change fresh p g k _ (s o) b = _
    rw [fresh_cell_succ p g h,fresh_cell_zero p g h]
    unfold ffDRPNext ffDRPEmit
    simp only [zero_mul,zero_add]
    rw [left_distrib (t * _),mul_assoc t (M g k),mul_comm (M g k) (_ * _),
        ← mul_assoc t,mul_comm (if b then -𝟙 else 𝟙)]

theorem undriven_writes_forever (p : N) (g : FFLateralSite) (h : g.arity = o)
    (t v w : F) (ht : t ≠ 𝟘) (n : TreeN) (b : Bool) :
    fresh p g k (cell p g 𝟘 t 𝟘 v w) (s n) b ≠ 𝟘 := by
    obtain ⟨hc,hm,hd⟩ := coeff_nz g h
    induction n generalizing t v w with
    | nil =>
        change fresh p g k _ k b ≠ 𝟘
        rw [reserve_transfer p g h,ffDRPEmit,zero_mul,zero_add]
        exact mul_nz (q_nz (of_decide_eq_false (inst := decEqK _ _) rfl)) (mul_nz (mul_nz ht hd) (hm b))
    | cons i n ih =>
        cases i
        rw [fresh_cell_succ p g h]
        apply ih
        simp only [ffDRPNext,zero_mul,zero_add]
        exact mul_nz (mul_nz ht hc) hc

def transfer (g : FFLateralSite) : F :=
    omegaRealTwo * ((𝟙 + -ffRecordAngle g k) * ffRecordAngle g k)

def drive (g : FFLateralSite) : F := M g k + omegaRealTwo * transfer g

def packet (p : N) (g : FFLateralSite) : H p := cell p g (M g k) 𝟘 (drive g) 𝟘 𝟘

def memory (g : FFLateralSite) : F := (M g k + 𝟙) * -omegaRealTwo

theorem packet_emissions (g : FFLateralSite) :
    E g k (M g k) 𝟘 = M g k * M g k ∧ E g k (drive g) (D g k (M g k) 𝟘) = M g k * M g k ∧
        D g k (drive g) (D g k (M g k) 𝟘) = memory g := by
    have hc : M g k * M g k + omegaRealTwo * transfer g = 𝟙 := by
        have h := (ff_drp_port_inverse_backward g k 𝟙 𝟘).1
        simp only [ffDRPBackMouth,ffDRPBackMemory,ffDRPEmit,one_mul,zero_mul,add_zero] at h
        exact h
    let c := M g k
    let d := transfer g
    let r := omegaRealTwo
    refine ⟨by rw [ffDRPEmit,zero_mul,add_zero],?_,?_⟩
    · change (c+r*d)*c+(c* -r + 𝟘*c)*d = c*c
      rw [zero_mul,add_zero,right_distrib,mul_neg,neg_mul,mul_assoc c r d,mul_comm (r*d) c,
        add_assoc,add_neg_cancel,add_zero]
    · change (c+r*d)* -r + (c* -r + 𝟘*c)*c = (c+𝟙)* -r
      rw [zero_mul,add_zero,mul_assoc c (-r) c,mul_comm (-r) c,← mul_assoc c c,
        ← right_distrib,add_assoc,add_comm (r*d) (c*c)]
      exact congrArg (fun x : F => (c+x)* -r) hc

theorem packet_boundary (p : N) (g : FFLateralSite) (h : g.arity = o) (n : TreeN) (b : Bool) :
    fresh p g k (packet p g) (s n) b =
        fresh p g k (cell p g 𝟘 (memory g) 𝟘 (M g k * M g k) (M g k * M g k)) n b := by
    obtain ⟨he,hf,ht⟩ := packet_emissions g
    rw [packet,fresh_cell_succ p g h,he,hf,ht]

theorem single_then_both (p : N) (g : FFLateralSite) (h : g.arity = o) :
    (∀ b, fresh p g k (packet p g) o b = 𝟘) ∧
    fresh p g k (packet p g) k false = M g k * M g k ∧ M g k * M g k ≠ 𝟘 ∧
    fresh p g k (packet p g) k true = 𝟘 ∧
    ∀ n b, fresh p g k (packet p g) (s (s n)) b ≠ 𝟘 := by
    obtain ⟨hc,hm,_⟩ := coeff_nz g h
    let q := M g k * M g k
    refine ⟨?_,?_,mul_nz hc hc,?_,?_⟩
    · intro b
      rw [packet,fresh_cell_zero p g h,mul_zero,add_zero,mul_zero]
    · change fresh p g k _ (s o) false = _
      rw [packet_boundary p g h,fresh_cell_zero p g h]
      change h2 * (q + 𝟙 * q) = q
      rw [one_mul,left_distrib,← right_distrib,← ofQ_add,
        show eps (K := QStar) k + eps k = 𝟙 from (eps_succ_add o).trans eps_zero]
      exact one_mul _
    · change fresh p g k _ (s o) true = _
      rw [packet_boundary p g h,fresh_cell_zero p g h]
      change h2 * (q + -𝟙 * q) = 𝟘
      rw [neg_mul,one_mul,add_neg_cancel,mul_zero]
    · intro n b
      rw [packet_boundary p g h]
      apply undriven_writes_forever p g h
      apply mul_nz (hm false)
      have ht : omegaRealTwo = ofQ (𝟙 + (𝟙 : QStar)) := by rw [ofQ_add]; rfl
      rw [ht,← ofQ_neg]
      exact q_nz (of_decide_eq_false (inst := decEqK _ _) rfl)

theorem coexist_forever (p : N) (g : FFLateralSite) (h : g.arity = o) (n : TreeN) :
    R p g (W p g k (packet p g) (s (s (s n)))) false (s n) = M g k * M g k ∧
    R p g (W p g k (packet p g) (s (s (s n)))) true o ≠ 𝟘 := by
    refine ⟨?_,(single_then_both p g h).2.2.2.2 n true⟩
    induction n with
    | nil =>
        rw [show W p g k _ (s (s (s ([] : TreeN)))) = _ from ff_drp_protected_rounds_succ p g k _ _,
            ff_drp_exact_regional_update p g h]
        exact (single_then_both p g h).2.1
    | cons i n ih =>
        cases i
        rw [ff_drp_protected_rounds_succ,ff_drp_exact_regional_update p g h]
        exact ih

theorem packet_dark (p : N) (g : FFLateralSite) (h : g.arity = o) (b : Bool) :
    omegaHaarCompletion_reminimize p (ffDRPRegisterCut g b) (packet p g) = Z p := by
    let site := ffDRPRegisterLane g b
    have hr : TreeN.PathLE (s (s o)) site.out.idx := by
        cases b
        · exact TreeN.le_refl _
        · change TreeN.PathLE (s (s o)) (s (s (s (s o))))
          decide
    have hz (i : Child (r248Arity g.arity)) :
        omegaHaarCompletion_reminimize p (ffDRPRegisterCut g b) (ffBufferMode p g.node g.arity (ffBufferWord g.arity i o)) = Z p := by
        have hl : TreeN.PathLT i.idx (s (s o)) :=
            (congrArg (fun u => TreeN.PathLT i.idx (s (s u))) h) ▸ i.lt
        have hn : site.out.idx ≠ i.idx := fun he => TreeN.lt_irrefl _ (he ▸ TreeN.lt_of_lt_of_le hl hr)
        have hi : omegaHaarCompletion_reminimize p (ffBufferRead g.node g.arity i)
            (ffBufferMode p g.node g.arity (ffBufferWord g.arity i o)) =
            ffBufferMode p g.node g.arity (ffBufferWord g.arity i o) := ff_buffer_read_same p g.node g.arity i o
        rw [← hi]
        apply omegaHaarCompletion_reminimize_disjoint_zero
        cases b <;> apply r188SeparatedCones_disjoint <;> exact omega_distinct_child_cones o g.node _ _ hn
    have hx : omegaHaarCompletion_reminimize p (ffDRPRegisterCut g b) (X p g o) = Z p := hz g.out
    have hy : omegaHaarCompletion_reminimize p (ffDRPRegisterCut g b) (ffLateralIn p g o) = Z p := hz g.inlet
    simp only [packet,cell,ffDRPState,ffDRPTrain,ffDRPBank,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        hx,hy,omegaHaarCompletion_scale_zeroVector]

theorem tail_step (p : N) (g : FFLateralSite) (h : g.arity = o) (t v w : F) (n : TreeN) (b : Bool) :
    fresh p g k (cell p g 𝟘 t 𝟘 v w) (s (s n)) b =
        fresh p g k (cell p g 𝟘 t 𝟘 v w) (s n) b * (M g k * M g k) := by
    induction n generalizing t v w with
    | nil =>
        change fresh p g k _ (s k) b = fresh p g k _ k b * _
        rw [fresh_cell_succ p g h,reserve_transfer p g h,reserve_transfer p g h]
        simp only [ffDRPNext,ffDRPEmit,zero_mul,zero_add]
        let d := transfer g
        let r := if b then -𝟙 else (𝟙 : F)
        let c := M g k
        change h2 * (t*c*c*d*(c+r)) = h2 * (t*d*(c+r)) * (c*c)
        rw [mul_assoc t c c,mul_comm t (c*c),mul_assoc (c*c),mul_assoc (c*c),mul_comm (c*c),
          ← mul_assoc]
    | cons i n ih =>
        cases i
        rw [fresh_cell_succ p g h,fresh_cell_succ p g h 𝟘 t 𝟘 v w]
        exact ih _ _ _

theorem packet_decay (p : N) (g : FFLateralSite) (h : g.arity = o) (n : TreeN) (b : Bool) :
    fresh p g k (packet p g) (s (s (s n))) b =
        fresh p g k (packet p g) (s (s n)) b * (M g k * M g k) := by
    rw [packet_boundary p g h,packet_boundary p g h,tail_step p g h]

end CNNA.PaperFReserveSuppression
