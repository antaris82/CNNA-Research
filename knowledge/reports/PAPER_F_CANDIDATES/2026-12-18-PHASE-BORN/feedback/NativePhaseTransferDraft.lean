import SwitchPhaseDraft
import Rootless_Global.G0j46RealZeroEnergyRigidity

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffMCSibV
local notation "K" => ffMCSibCut
local notation "J" => fun k => Child (r248Arity k)
local notation "L" => ffSwitchContrastLambda

def ffTransferV (p : N) (k : TreeN) (i j : J k) : H p := D p (V p k i) (V p k j)

def ffTransferSum (p : N) (k : TreeN) (i j : J k) : H p :=
    let v := ffTransferV p k i j
    A p (P p (K p k i) v) (P p (K p k j) v)

def ffTransferDiff (p : N) (k : TreeN) (i j : J k) : H p :=
    let v := ffTransferV p k i j
    D p (P p (K p k i) v) (P p (K p k j) v)

def ffTransferInput (p : N) (k : TreeN) (i j : J k) (a b : F) : H p :=
    let v := ffTransferV p k i j
    let x := D p (ffTransferSum p k i j) (S p (L k) v)
    A p (S p a v) (S p b x)

def ffTransferKeep (p : N) (k : TreeN) (i j : J k) (a b : F) : H p :=
    S p (a + -(L k*b)) (D p (ffTransferSum p k i j) (ffTransferV p k i j))

def ffTransferOut (p : N) (k : TreeN) (i j : J k) (a b : F) : H p :=
    S p (a + (𝟙 + -L k)*b) (ffTransferDiff p k i j)

theorem ff_transfer_map (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (a b : F) :
    R p (K p k i) (ffTransferInput p k i j a b) =
        A p (ffTransferKeep p k i j a b) (ffTransferOut p k i j a b) := by
    let v := ffTransferV p k i j
    let t := ffTransferSum p k i j
    let d := ffTransferDiff p k i j
    let c := K p k i
    have hv : R p c v = A p (D p t v) d := (ff_switch_visible_contrast_leakage p k i j h).2.2.2
    have ht : R p c t = d :=
        ff_switch_disjoint_sum_difference p _ _ (ff_ew_sibling_actual_disjoint p k i j h) v
    apply omegaHaarCompletion_pair_ext p
    intro w
    change B p w (R p c (A p (S p a v) (S p b (D p t (S p (L k) v))))) =
        B p w (A p (S p (a + -(L k*b)) (D p t v)) (S p (a + (𝟙 + -L k)*b) d))
    rw [← omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_reflection_selfAdjoint,
        hv,ht,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
    let a₀ := PE.var o
    let b₀ := PE.var (s o)
    let l := PE.var (s (s o))
    let u := PE.var (s (s (s o)))
    let z := PE.var (s (s (s (s o))))
    exact polyCheck_sound (lookup [a,b,L k,B p w (D p t v),B p w d]) (show polyCheck
        (a₀*(u+z)+b₀*(z+ -(l*(u+z)))) ((a₀+ -(l*b₀))*u+(a₀+(PE.one+ -l)*b₀)*z) = true
        from by decide +kernel)

private theorem transfer_pyth (p : N) (x y : H p) (h : B p x y = 𝟘) :
    E p (A p x y) = E p x + E p y := by
    have hh := (omegaHaarCompletion_pair_comm p y x).trans h
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        h,hh,add_zero,zero_add,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem ff_transfer_basis (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) :
    let v := ffTransferV p k i j
    let t := ffTransferSum p k i j
    let d := ffTransferDiff p k i j
    B p (D p t v) d = 𝟘 ∧ E p d = L k * E p v ∧ E p (D p t v) = (𝟙 + -L k)*E p v := by
    let v := ffTransferV p k i j
    let t := ffTransferSum p k i j
    let d := ffTransferDiff p k i j
    obtain ⟨hv,ht,he,hr⟩ := ff_switch_visible_contrast_leakage p k i j h
    have ho : B p (D p t v) d = 𝟘 := by
        change B p t d = 𝟘 at ht
        change B p v d = 𝟘 at hv
        rw [omegaHaarCompletion_pair_difference_left,ht,hv,neg_zero,add_zero]
    have hd : E p d = L k*E p v := by
        rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
        exact he
    have hu := omegaHaarCompletion_reflection_energy p (K p k i) v
    change R p (K p k i) v = A p (D p t v) d at hr
    rw [hr,transfer_pyth p _ _ ho,hd] at hu
    refine ⟨ho,hd,?_⟩
    change E p (D p t v) = (𝟙 + -L k)*E p v
    rw [right_distrib,one_mul,neg_mul]
    exact (show E p v + -(L k*E p v) = E p (D p t v) from by
        calc
            _ = (E p (D p t v) + L k*E p v) + -(L k*E p v) := congrArg (fun z => z + -(L k*E p v)) hu.symm
            _ = _ := by rw [add_assoc,add_neg_cancel,add_zero]).symm

theorem ff_transfer_ledger (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (a b : F) :
    let v := ffTransferV p k i j
    let u := ffTransferKeep p k i j a b
    let d := ffTransferOut p k i j a b
    let l := L k
    let r := a + -(l*b)
    let t := a + (𝟙 + -l)*b
    B p u d = 𝟘 ∧ E p u = (r*r)*((𝟙 + -l)*E p v) ∧ E p d = (t*t)*(l*E p v) ∧
        E p (ffTransferInput p k i j a b) = E p u + E p d ∧
        R p (K p k i) (A p u d) = ffTransferInput p k i j a b := by
    obtain ⟨ho,hd,hu⟩ := ff_transfer_basis p k i j h
    have hx : B p (ffTransferKeep p k i j a b) (ffTransferOut p k i j a b) = 𝟘 := by
        rw [ffTransferKeep,ffTransferOut,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_right,ho,mul_zero,mul_zero]
    refine ⟨hx,?_,?_,?_,?_⟩
    · rw [ffTransferKeep,omegaHaarCompletion_energy_scale,hu]
    · rw [ffTransferOut,omegaHaarCompletion_energy_scale,hd]
    · rw [← transfer_pyth p _ _ hx,← ff_transfer_map p k i j h,omegaHaarCompletion_reflection_energy]
    · rw [← ff_transfer_map p k i j h,omegaHaarCompletion_reflection_involution]

theorem ff_transfer_positive (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) :
    𝟘 < L k ∧ 𝟘 < 𝟙 + -L k ∧ 𝟘 < E p (ffTransferV p k i j) := by
    let a : QStar := inv (r249P k)
    let l : QStar := a*a
    have htwo : (𝟙+𝟙 : QStar) ≤ r249P k := by
        change (𝟙+𝟙 : QStar) ≤ natCast (s (s k))
        have hle : TreeN.PathLE (s (s o)) (s (s k)) :=
            TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le k))
        have h := TOField.natCast_le («K» := QStar) hle
        change natCast (TreeN.one + TreeN.one) ≤ _ at h
        rw [natCast_add,natCast_one] at h
        exact h
    have h1P : (𝟙 : QStar) < r249P k :=
        TOField.lt_of_lt_of_le (TOField.lt_add_of_pos_right (x := (𝟙 : QStar)) TOField.zero_lt_one) htwo
    have hP := TOField.lt_trans TOField.zero_lt_one h1P
    have ha : 𝟘 < a := TOField.inv_pos hP
    have ha1 : a < 𝟙 := by
        have h := TOField.mul_lt_mul_of_pos_left ha h1P
        rw [mul_one,show a*r249P k = 𝟙 from inv_mul_cancel' (LocalStar.ne_zero_of_pos hP)] at h
        exact h
    have hl : 𝟘 < l := TOField.mul_pos ha ha
    have hl1 : l < 𝟙 := by
        have h := TOField.mul_lt_mul_of_pos_left ha ha1
        rw [mul_one] at h
        exact TOField.lt_trans h ha1
    have hd : (𝟘 : QStar) < 𝟙 + -l := by
        have h := TOField.add_lt_add_right (-l) hl1
        rwa [add_neg_cancel] at h
    rw [(ff_switch_native_lambdas k).1]
    refine ⟨?_,?_,?_⟩
    · rw [← ofQ_zero]
      exact ofQ_lt_ofQ hl
    · rw [← ofQ_zero,← ofQ_one,← ofQ_neg,← ofQ_add]
      exact ofQ_lt_ofQ hd
    · have hm : (𝟘 : QStar) < inv (r249M k) := TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ _))
      have hpos : (𝟘:F) < 𝟙 + ofQ (inv (r249M k)) := by
          have h1 : (𝟘:F) < ofQ (inv (r249M k)) := by
              rw [← ofQ_zero]
              exact ofQ_lt_ofQ hm
          have h2 := TreeR.add_lt_add_right (ofQ (inv (r249M k))) TreeR.zero_lt_one
          rw [zero_add] at h2
          exact TreeR.lt_trans h1 h2
      have hh := TreeR.add_lt_add_right (𝟙+ofQ (inv (r249M k))) hpos
      rw [zero_add] at hh
      have hu (q : J k) : B p (V p k q) (V p k q) = 𝟙 := r249_eval_unit p k _ q
      rw [ffTransferV,← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_difference_left,
          omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,hu,hu,
          ff_ew_sibling_visible_gram p k i j h,ff_ew_sibling_visible_gram p k j i h.symm,
          ofQ_neg,neg_neg,neg_add,neg_neg,neg_neg,add_comm (ofQ (inv (r249M k))) 𝟙]
      exact TreeR.lt_trans hpos hh

private theorem transfer_square_zero (u e:F) (he:𝟘<e) : u*u*e=𝟘 ↔ u=𝟘 := by
    have ne : e ≠ 𝟘 := by
        intro h
        rw [h] at he
        exact TreeR.lt_irrefl _ he
    rw [mul_comm (u*u) e]
    exact ⟨fun h => (omegaReal_square_eq_zero_iff u).1 (TreeR.eq_zero_of_mul_eq_zero_of_ne ne h),
        fun h => by rw [h,zero_mul,mul_zero]⟩

theorem ff_transfer_zero_iff (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (a b : F) :
    (ffTransferKeep p k i j a b = Z p ↔ a=L k*b) ∧
    (ffTransferOut p k i j a b = Z p ↔ a = -((𝟙 + -L k)*b)) := by
    obtain ⟨_,hk,hd,_,_⟩ := ff_transfer_ledger p k i j h a b
    obtain ⟨hl,ht,hv⟩ := ff_transfer_positive p k i j h
    constructor
    · rw [← omegaHaarCompletion_pair_definite,omegaHaarCompletion_pair_self,
          hk,transfer_square_zero _ _ (TreeR.mul_pos ht hv)]
      exact ⟨eq_of_add_neg_eq_zero,fun h => by rw [h,add_neg_cancel]⟩
    · rw [← omegaHaarCompletion_pair_definite,omegaHaarCompletion_pair_self,
          hd,transfer_square_zero _ _ (TreeR.mul_pos hl hv)]
      exact ⟨add_eq_zero_iff_eq_neg,fun h => by rw [h,neg_add_cancel]⟩

theorem ff_transfer_input_energy (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (a b : F) :
    E p (ffTransferInput p k i j a b) =
        (a*a+(b*b)*(L k*(𝟙 + -L k)))*E p (ffTransferV p k i j) := by
    obtain ⟨_,hk,hd,hs,_⟩ := ff_transfer_ledger p k i j h a b
    rw [hs,hk,hd]
    let u := PE.var o
    let w := PE.var (s o)
    let l := PE.var (s (s o))
    let e := PE.var (s (s (s o)))
    let c := u+ -(l*w)
    let t := u+(PE.one+ -l)*w
    exact polyCheck_sound (lookup [a,b,L k,E p (ffTransferV p k i j)]) (show polyCheck
        ((c*c)*((PE.one+ -l)*e)+(t*t)*(l*e)) ((u*u+(w*w)*(l*(PE.one+ -l)))*e) = true
        from by decide +kernel)

theorem ff_transfer_sign_control (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) :
    let a := 𝟙 + -L k
    E p (ffTransferInput p k i j a (-𝟙)) = E p (ffTransferInput p k i j a 𝟙) ∧
    ffTransferOut p k i j a (-𝟙) = Z p ∧ 𝟘 < E p (ffTransferOut p k i j a 𝟙) := by
    let a := 𝟙 + -L k
    refine ⟨?_,?_,?_⟩
    · rw [ff_transfer_input_energy p k i j h,ff_transfer_input_energy p k i j h,
          neg_mul,mul_neg,neg_neg]
    · apply (ff_transfer_zero_iff p k i j h a (-𝟙)).2.mpr
      rw [mul_neg,mul_one,neg_neg]
    · obtain ⟨hl,ha,hv⟩ := ff_transfer_positive p k i j h
      have hh := TreeR.add_lt_add_right a ha
      rw [zero_add] at hh
      have ht := TreeR.lt_trans ha hh
      rw [(ff_transfer_ledger p k i j h a 𝟙).2.2.1,mul_one]
      exact TreeR.mul_pos (TreeR.mul_pos ht ht) (TreeR.mul_pos hl hv)

theorem ff_transfer_base_flip (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (a b : F) :
    R p (r249Base p k) (ffTransferInput p k i j a b) = ffTransferInput p k i j a (-b) := by
    let v := ffTransferV p k i j
    let t := ffTransferSum p k i j
    let q := r249Base p k
    obtain ⟨hi,hj,_,_⟩ := ff_switch_one_cut_cross p k i j h
    have hv : P p q v = v := by
        change P p (r249Base p k) (D p (V p k i) (V p k j)) = _
        rw [omegaHaarCompletion_reminimize_difference,r249_eval_fixed,r249_eval_fixed]
        rfl
    have ht : P p q t = S p (L k) v := by
        change P p q (A p (P p (K p k i) v) (P p (K p k j) v)) = _
        change P p q (P p (K p k i) v) = S p (L k) (V p k i) at hi
        change P p q (P p (K p k j) v) = S p (-L k) (V p k j) at hj
        rw [omegaHaarCompletion_reminimize_add,hi,hj]
        apply omegaHaarCompletion_pair_ext p
        intro w
        change _ = B p w (S p (L k) (D p (V p k i) (V p k j)))
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg,neg_mul]
    apply omegaHaarCompletion_pair_ext p
    intro w
    change B p w (R p q (A p (S p a v) (S p b (D p t (S p (L k) v))))) =
        B p w (A p (S p a v) (S p (-b) (D p t (S p (L k) v))))
    unfold omegaHaarCompletion_reflection
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_difference,hv,ht,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,omegaRealTwo_mul_eq_add,
        add_neg_cancel,mul_zero,add_zero,neg_add,neg_mul]
    rw [add_assoc,← add_assoc _ (- (a * B p w v)),add_neg_cancel,zero_add]

theorem ff_transfer_silent_step (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (b : F) :
    let a := (𝟙 + -L k)*b
    let y := ffTransferInput p k i j (-a) b
    ffTransferOut p k i j (-a) b = Z p ∧
    R p (K p k i) y = ffTransferInput p k i j a (-b) ∧
    R p (r249Base p k) (R p (K p k i) y) = ffTransferInput p k i j a b := by
    let a := (𝟙 + -L k)*b
    have hz := (ff_transfer_zero_iff p k i j h (-a) b).2.mpr rfl
    have hr : R p (K p k i) (ffTransferInput p k i j (-a) b) = ffTransferInput p k i j a (-b) := by
        rw [ff_transfer_map p k i j h,hz,omegaHaarCompletion_add_zero]
        apply omegaHaarCompletion_pair_ext p
        intro w
        unfold a
        simp only [ffTransferKeep,ffTransferInput,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
        let u := PE.var o
        let l := PE.var (s o)
        let t := PE.var (s (s o))
        let z := PE.var (s (s (s o)))
        let c := (PE.one+ -l)*u
        exact polyCheck_sound (lookup [b,L k,B p w (ffTransferSum p k i j),B p w (ffTransferV p k i j)])
            (show polyCheck ((-c+ -(l*u))*(t+ -z)) (c*z+ (-u)*(t+ -(l*z))) = true from by decide +kernel)
    refine ⟨hz,hr,?_⟩
    rw [hr,ff_transfer_base_flip p k i j h,neg_neg]

theorem ff_transfer_silent_ratio (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (b : F) :
    let a := (𝟙 + -L k)*b
    let y := ffTransferInput p k i j (-a) b
    let c := (𝟙 + 𝟙 : F)
    E p (ffTransferOut p k i j a b) = ((c*c)*(L k*(𝟙 + -L k)))*E p y := by
    let a := (𝟙 + -L k)*b
    dsimp only
    rw [(ff_transfer_ledger p k i j h a b).2.2.1,ff_transfer_input_energy p k i j h]
    let u := PE.var o
    let l := PE.var (s o)
    let e := PE.var (s (s o))
    let t := (PE.one+ -l)*u
    let c := PE.one+PE.one
    let r := l*(PE.one+ -l)
    exact polyCheck_sound (lookup [b,L k,E p (ffTransferV p k i j)])
        (show polyCheck (((t+t)*(t+t))*(l*e)) (((c*c)*r)*(((-t)*(-t)+(u*u)*r)*e)) = true
            from by decide +kernel)

theorem ff_transfer_fixed_word (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (a b : F)
    (hz : ffTransferOut p k i j a b = Z p)
    (he : 𝟘 < E p (ffTransferInput p k i j a b)) :
    let y := ffTransferInput p k i j a b
    let y' := ffTransferInput p k i j (-a) b
    R p (r249Base p k) (R p (K p k i) y) = y' ∧
    R p (K p k i) y' = A p (ffTransferKeep p k i j (-a) b) (ffTransferOut p k i j (-a) b) ∧
    𝟘 < E p (ffTransferOut p k i j (-a) b) := by
    have ha := (ff_transfer_zero_iff p k i j h a b).2.mp hz
    rw [ha,neg_neg]
    refine ⟨(ff_transfer_silent_step p k i j h b).2.2,ff_transfer_map p k i j h _ _,?_⟩
    rw [ff_transfer_silent_ratio p k i j h b]
    rw [ha] at he
    obtain ⟨hl,ht,_⟩ := ff_transfer_positive p k i j h
    have h₁ : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
    have h₂ := TreeR.add_lt_add_right 𝟙 h₁
    rw [zero_add] at h₂
    have hc := TreeR.lt_trans h₁ h₂
    exact TreeR.mul_pos (TreeR.mul_pos (TreeR.mul_pos hc hc) (TreeR.mul_pos hl ht)) he

theorem ff_transfer_sign_orbit (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) :
    let a := 𝟙 + -L k
    let y := ffTransferInput p k i j (-a) 𝟙
    ffTransferOut p k i j (-a) 𝟙 = Z p ∧
    R p (K p k i) y = ffTransferInput p k i j a (-𝟙) ∧
    R p (r249Base p k) (R p (K p k i) y) = ffTransferInput p k i j a 𝟙 ∧
    𝟘 < E p (ffTransferOut p k i j a 𝟙) := by
    have hr := ff_transfer_silent_step p k i j h 𝟙
    dsimp only at hr
    rw [mul_one] at hr
    exact ⟨hr.1,hr.2.1,hr.2.2,(ff_transfer_sign_control p k i j h).2.2⟩

end LocalStar.Rootless
