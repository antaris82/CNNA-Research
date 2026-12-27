import Phase3_0269.SixArmDecision

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision

namespace CNNA.FiniteGain

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => nativeOutletSurvival
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion

def gain (b n : TreeN) : F := 𝟙 + -cl104Pow (R b) n
def scale (t : F) (z : C) : C := (t*z.1,t*z.2)
def linear (a q : F) (x y : C) : C :=
    (a*x.1 + -(q*y.1),a*x.2 + -(q*y.2))

theorem gain_zero (b : TreeN) : gain b o = 𝟘 := add_neg_cancel _

theorem gain_next (b n : TreeN) :
        gain b (s n) = cl104A b * cl104A b * gain b n + cl104Beta b * cl104Beta b := by
    rw [gain,gain,cl104_pow_succ,left_distrib,mul_one,mul_neg,add_comm _ (cl104Beta b * _),
        ← add_assoc,cl104_beta_sq]
    rfl

theorem gain_nonneg (b n : TreeN) : 𝟘 ≤ gain b n := by
    induction n with
    | nil =>
        change 𝟘 ≤ gain b o
        rw [gain_zero]
        exact TreeR.le_refl _
    | cons d n ih =>
        cases d
        change 𝟘 ≤ gain b (s n)
        rw [gain_next]
        exact c109_add_nonneg (c109_mul_nonneg (c109_mul_self_nonneg _) ih) (c109_mul_self_nonneg _)

theorem gain_pos (b n : TreeN) : 𝟘 < gain b (s n) := by
    rw [gain_next]
    have h : 𝟘 < cl104Beta b * cl104Beta b := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have ht := TreeR.add_le_add_right (cl104Beta b * cl104Beta b)
        (c109_mul_nonneg (c109_mul_self_nonneg (cl104A b)) (gain_nonneg b n))
    rw [zero_add] at ht
    exact TreeR.lt_of_lt_of_le h ht

theorem next_active (b : TreeN) (u : C) (w : State) (n : TreeN) :
        (run b u w (s n)).x =
        M u (linear (cl104A b) (cl104Beta b) (run b u w n).x (w.inlet n)) := by
    change (collision b u ((run b u w n).x,(run b u w n).inlet o)).1 = _
    rw [inlet_clock,TreeN.add_zero]
    rfl

theorem scale_norm (t : F) (z : C) : D (scale t z) = t*t*D z := by
    change (t*z.1)*(t*z.1) + (t*z.2)*(t*z.2) = t*t*(z.1*z.1+z.2*z.2)
    rw [left_distrib,mul_mul_mul_comm t t,mul_mul_mul_comm t t]

private theorem residual (a q f x y : F) :
        f*((a*a*f+q*q)*(y*y)) + (a*a*f+q*q)*(x*x) =
        f*((a*x+ -(q*y))*(a*x+ -(q*y))) +
            (q*x+a*f*y)*(q*x+a*f*y) := by
    let A := PE.var o
    let Q := PE.var (s o)
    let T := PE.var (s (s o))
    let X := PE.var (s (s (s o)))
    let Y := PE.var (s (s (s (s o))))
    let Z := A*X+ -(Q*Y)
    let W := Q*X+A*T*Y
    let G := A*A*T+Q*Q
    exact polyCheck_sound (lookup [a,q,f,x,y]) (show polyCheck
        (T*(G*(Y*Y))+G*(X*X)) (T*(Z*Z)+W*W) = true from by decide +kernel)

private theorem local_bound (a q f e : F) (x y : C)
        (hf : 𝟘 < f) (hx : D x ≤ f*e) :
        D (linear a q x y) ≤ (a*a*f+q*q)*(D y + e) := by
    let g := a*a*f+q*q
    have hg : 𝟘 ≤ g := c109_add_nonneg
        (c109_mul_nonneg (c109_mul_self_nonneg _) (TreeR.le_of_lt hf)) (c109_mul_self_nonneg _)
    have haux (l r : F) : f*((a*l+ -(q*r))*(a*l+ -(q*r))) ≤ f*(g*(r*r))+g*(l*l) := by
        unfold g
        rw [residual]
        have h := TreeR.add_le_add_left (f*((a*l+ -(q*r))*(a*l+ -(q*r))))
            (c109_mul_self_nonneg (q*l+a*f*r))
        rw [add_zero] at h
        exact h
    have h := TreeR.add_le_add (haux x.1 y.1) (haux x.2 y.2)
    rw [← left_distrib,add_add_add_comm,← left_distrib,← left_distrib,← left_distrib] at h
    change f*D (linear a q x y) ≤ f*(g*D y)+g*D x at h
    have h' := TreeR.le_trans h (TreeR.add_le_add_left _ (TreeR.mul_le_mul_of_nonneg_left hg hx))
    rw [mul_left_comm g f,← left_distrib,← left_distrib] at h'
    exact TreeR.le_of_not_lt (fun hc => (TreeR.le_iff_not_lt _ _).1 h' (TreeR.mul_lt_mul_of_pos_left hf hc))

theorem driven_bound (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (w : State) (hw : w.x = czero) (n : TreeN) :
        D (run b u w n).x ≤ gain b n * inputPrefix w.inlet n := by
    induction n with
    | nil =>
        change D w.x ≤ gain b o * 𝟘
        rw [hw,mul_zero]
        change 𝟘*𝟘 + (𝟘 : F)*𝟘 ≤ 𝟘
        rw [zero_mul,zero_add]
        exact TreeR.le_refl _
    | cons d n ih =>
        cases d
        change D (run b u w (s n)).x ≤ gain b (s n) * (D (w.inlet n)+inputPrefix w.inlet n)
        rw [next_active,r173Rotation_norm_mul,hu,one_mul,gain_next]
        cases n with
        | nil =>
            have h : linear (cl104A b) (cl104Beta b) czero (w.inlet o) =
                    scale (-(cl104Beta b)) (w.inlet o) := by
                unfold linear scale czero
                simp only [mul_zero,zero_add,neg_mul]
            change D (linear (cl104A b) (cl104Beta b) w.x (w.inlet o)) ≤
                (cl104A b*cl104A b*gain b o+cl104Beta b*cl104Beta b) * (D (w.inlet o)+𝟘)
            rw [hw,h,scale_norm,neg_mul,mul_neg,neg_neg,gain_zero,mul_zero,zero_add,add_zero]
            exact TreeR.le_refl _
        | cons d n =>
            cases d
            exact local_bound _ _ _ _ _ _ (gain_pos b n) ih

theorem prefix_agree (b : TreeN) (u : C) (w v : State) (hw : w.x = v.x)
        (n : TreeN) (ha : ∀ i, TreeN.PathLT i n → w.inlet i = v.inlet i) :
        (run b u w n).x = (run b u v n).x ∧ inputPrefix w.inlet n = inputPrefix v.inlet n := by
    induction n with
    | nil => exact ⟨hw,rfl⟩
    | cons d n ih =>
        cases d
        have h := ha n (TreeN.lt_succ_self n)
        have h' := ih (fun i hi => ha i (TreeN.lt_trans hi (TreeN.lt_succ_self n)))
        change (run b u w (s n)).x = (run b u v (s n)).x ∧
            D (w.inlet n)+inputPrefix w.inlet n = D (v.inlet n)+inputPrefix v.inlet n
        rw [next_active,next_active,h,h'.1,h'.2]
        exact ⟨rfl,rfl⟩

private theorem target_linear (a q f : F) (z : C) :
        linear a q (scale f (scale a z)) (scale (-q) z) = scale (a*a*f+q*q) z := by
    have h (x : F) : a*(f*(a*x)) + -(q*((-q)*x)) = (a*a*f+q*q)*x := by
        let A := PE.var o
        let Q := PE.var (s o)
        let T := PE.var (s (s o))
        let X := PE.var (s (s (s o)))
        exact polyCheck_sound (lookup [a,q,f,x]) (show polyCheck
            (A*(T*(A*X)) + -(Q*((-Q)*X))) ((A*A*T+Q*Q)*X) = true from by decide +kernel)
    exact Prod.ext (h z.1) (h z.2)

private theorem scale_turn (t : F) (u v : C) :
        M u (scale t v) = scale t (M u v) := by
    unfold r173RotationMul scale
    dsimp only
    rw [left_distrib,left_distrib,mul_neg,mul_left_comm u.1 t,mul_left_comm u.2 t,
        mul_left_comm u.2 t,mul_left_comm u.1 t]

theorem extremizer_stream (b : TreeN) (u : C) (hu : r173RotationUnit u) (n : TreeN) (z : C) :
        ∃ w : State, w.x = czero ∧ (run b u w n).x = scale (gain b n) z ∧
            inputPrefix w.inlet n = gain b n * D z := by
    induction n generalizing z with
    | nil =>
        refine ⟨prepare czero,rfl,?_,?_⟩
        · change czero = scale (gain b o) z
          rw [gain_zero,scale,zero_mul,zero_mul]
          rfl
        · change 𝟘 = gain b o * D z
          rw [gain_zero,zero_mul]
    | cons d n ih =>
        cases d
        let y := M (I u) z
        let a := cl104A b
        let q := cl104Beta b
        obtain ⟨w,hw,hx,he⟩ := ih (scale a y)
        let v : State := ⟨w.x,fun j => if j=n then scale (-q) y else w.inlet j,w.stored⟩
        have ha : ∀ i, TreeN.PathLT i n → v.inlet i = w.inlet i :=
            fun i hi => ite_eq_right (TreeN.ne_of_lt hi)
        have hv : v.inlet n = scale (-q) y := ite_eq_left rfl
        obtain ⟨ht,hg⟩ := prefix_agree b u v w rfl n ha
        refine ⟨v,hw,?_,?_⟩
        · change (run b u v (s n)).x = scale (gain b (s n)) z
          rw [next_active,ht,hx,hv,target_linear,scale_turn,gain_next]
          unfold y
          rw [cancel_turn u hu]
        · have hy : D y = D z := by
              unfold y
              rw [r173Rotation_norm_mul,r173Rotation_inv_unit u hu,one_mul]
          change D (v.inlet n) + inputPrefix v.inlet n = gain b (s n)*D z
          rw [hv,hg,he,scale_norm,scale_norm,hy,neg_mul,mul_neg,neg_neg,gain_next,
              right_distrib,add_comm,← mul_assoc,mul_comm (gain b n)]

theorem target_stream (b : TreeN) (u : C) (hu : r173RotationUnit u) (n : TreeN) (z : C) :
        ∃ w : State, w.x = czero ∧ (run b u w (s n)).x = z ∧
            gain b (s n) * inputPrefix w.inlet (s n) = D z := by
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr (gain_pos b n))
    obtain ⟨w,hw,hx,he⟩ := extremizer_stream b u hu (s n) (scale i z)
    refine ⟨w,hw,?_,?_⟩
    · rw [hx,scale,scale,← mul_assoc,← mul_assoc,hi,one_mul,one_mul]
    · rw [he,scale_norm,← mul_assoc,← mul_assoc,mul_mul_mul_comm (gain b (s n)) (gain b (s n)),hi,one_mul,one_mul]

def coast (b : TreeN) (u x : C) (n : TreeN) : C := (run b u (prepare x) n).x

theorem error_eq (b : TreeN) (u : C) (w : State) (n : TreeN) :
        c106Diff (run b u w n).x (coast b u w.x n) = (run b u (driven w) n).x := by
    rw [split_active]
    have h (x y : F) : x+y+ -x = y := by
        rw [add_comm x y,add_assoc,add_neg_cancel,add_zero]
    exact Prod.ext (h _ _) (h _ _)

theorem error_bound (b : TreeN) (u : C) (hu : r173RotationUnit u) (w : State) (n : TreeN) :
        D (c106Diff (run b u w n).x (coast b u w.x n)) ≤ gain b n * inputPrefix w.inlet n := by
    rw [error_eq]
    exact driven_bound b u hu (driven w) rfl n

theorem omega_bound (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (j n : TreeN) :
        D (c106Diff (SixArm.bank p c (SixArm.path p c b u x (j+n)))
            (coast b u (SixArm.bank p c (SixArm.path p c b u x j)) n)) ≤
        gain b n * inputPrefix (SixArm.inlet p c (SixArm.path p c b u x j)) n := by
    change D (c106Diff (SixArm.read p c (SixArm.path p c b u x (j+n))).x
            (coast b u (SixArm.read p c (SixArm.path p c b u x j)).x n)) ≤
        gain b n * inputPrefix (SixArm.read p c (SixArm.path p c b u x j)).inlet n
    rw [SixArm.read_path p c b u hu,SixArm.read_path p c b u hu,run_concat]
    exact error_bound b u hu _ n

theorem omega_target (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x y : C) (n : TreeN) :
        ∃ X : V p, SixArm.bank p c X = x ∧ SixArm.tape p c X = (fun _ => czero) ∧
            (∀ i, TreeN.PathLE (s n) i → SixArm.inlet p c X i = czero) ∧
            SixArm.bank p c (SixArm.path p c b u X (s n)) = y ∧
            gain b (s n) * inputPrefix (SixArm.inlet p c X) (s n) =
                D (c106Diff y (coast b u x (s n))) ∧
            omegaHaarCompletion_pair p X X = D x + inputPrefix (SixArm.inlet p c X) (s n) := by
    obtain ⟨w,hw,hy,he⟩ := target_stream b u hu n (c106Diff y (coast b u x (s n)))
    let X := preparePrefix p c x w.inlet (s n)
    obtain ⟨hbank,htape,hi,ht⟩ := omega_prefix_realization p c x w.inlet (s n)
    obtain ⟨hr,hs⟩ := prefix_agree b u (driven (SixArm.read p c X)) w hw.symm (s n) hi
    change inputPrefix (SixArm.inlet p c X) (s n) = inputPrefix w.inlet (s n) at hs
    refine ⟨X,hbank,htape,ht,?_,?_,?_⟩
    · change (SixArm.read p c (SixArm.path p c b u X (s n))).x = y
      rw [SixArm.read_path p c b u hu,split_active,hr,hy]
      change cadd (coast b u (SixArm.bank p c X) (s n)) (c106Diff y (coast b u x (s n))) = y
      change SixArm.bank p c X = x at hbank
      rw [hbank]
      have h (z t : F) : z+(t+ -z) = t := by
          rw [add_comm z _,add_assoc,neg_add_cancel,add_zero]
      exact Prod.ext (h _ _) (h _ _)
    · rw [hs,he]
    · rw [hs]
      exact prefix_prepare_energy _ _ _ _ _

def splice (p : N) (c : SixArm.Site) (x : V p) (j : TreeN) (a : Stream) : TreeN → V p
    | [] => x
    | _::n => SixArm.replace p c (splice p c x j a n) (j+n) (a n)

theorem splice_frame (p : N) (c : SixArm.Site) (x : V p) (j : TreeN) (a : Stream) (n : TreeN) :
        let y := splice p c x j a n
        SixArm.bank p c y = SixArm.bank p c x ∧ SixArm.tape p c y = SixArm.tape p c x ∧
        (∀ i, TreeN.PathLT i j → SixArm.inlet p c y i = SixArm.inlet p c x i) ∧
        (∀ i, TreeN.PathLE (j+n) i → SixArm.inlet p c y i = SixArm.inlet p c x i) ∧
        (∀ i, TreeN.PathLT i n → SixArm.inlet p c y (j+i) = a i) := by
    induction n with
    | nil => exact ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun i h => False.elim (TreeN.not_lt_zero i h)⟩
    | cons d n ih =>
        cases d
        obtain ⟨hb,ht,hp,hl,ha⟩ := ih
        dsimp only [splice]
        rw [SixArm.same_source,SixArm.same_tape]
        refine ⟨hb,ht,?_,?_,?_⟩
        · intro i hi
          have h := TreeN.ne_of_lt (TreeN.lt_of_lt_of_le hi (TreeN.le_add j n))
          rw [SixArm.other_inlet p c _ h,hp i hi]
        · intro i hi
          have h := TreeN.add_lt_add_left j (TreeN.lt_succ_self n)
          have hh := TreeN.lt_of_lt_of_le h hi
          rw [SixArm.other_inlet p c _ (Ne.symm (TreeN.ne_of_lt hh)),hl i (TreeN.le_of_lt hh)]
        · intro i hi
          rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hi) with e|e
          · rw [e,SixArm.same_inlet]
          · rw [SixArm.other_inlet p c _ (TreeN.ne_of_lt (TreeN.add_lt_add_left j e)),ha i e]

local notation "B" => omegaHaarCompletion_pair

theorem splice_energy (p : N) (c : SixArm.Site) (x : V p) (j : TreeN) (a : Stream) (n : TreeN) :
        let y := splice p c x j a n
        B p y y + inputPrefix (fun k => SixArm.inlet p c x (j+k)) n = B p x x + inputPrefix a n := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        have h := replace_energy p c (splice p c x j a n) (j+n) (a n)
        rw [(splice_frame p c x j a n).2.2.2.1 (j+n) (TreeN.le_refl _)] at h
        dsimp only [splice,inputPrefix]
        rw [← add_assoc,h,add_assoc,add_comm (D (a n)),← add_assoc,ih,add_assoc,add_comm _ (D (a n))]

def common (p : N) (c : SixArm.Site) (j : TreeN) (x y : V p) : Prop :=
    SixArm.bank p c y = SixArm.bank p c x ∧ SixArm.tape p c y = SixArm.tape p c x ∧
        (∀ i, TreeN.PathLT i j → SixArm.inlet p c y i = SixArm.inlet p c x i)

def atBank (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (x : V p) (j : TreeN) :=
    SixArm.bank p c (SixArm.path p c b u x j)

def budget (p : N) (c : SixArm.Site) (x : V p) (j n : TreeN) :=
    inputPrefix (fun k => SixArm.inlet p c x (j+k)) n

theorem bank_read (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (j : TreeN) :
        atBank p c b u x j = (run b u (SixArm.read p c x) j).x :=
    congrArg State.x (SixArm.read_path p c b u hu x j)

theorem common_bank (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x y : V p) (j : TreeN) (hh : common p c j x y) :
        atBank p c b u y j = atBank p c b u x j := by
    rw [bank_read p c b u hu,bank_read p c b u hu]
    exact (prefix_agree b u (SixArm.read p c y) (SixArm.read p c x) hh.1 j hh.2.2).1

theorem common_bound (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x y : V p) (j n : TreeN) (hh : common p c j x y) :
        D (c106Diff (atBank p c b u y (j+n)) (coast b u (atBank p c b u x j) n)) ≤
            gain b n * budget p c y j n := by
    rw [← common_bank p c b u hu x y j hh,bank_read p c b u hu,bank_read p c b u hu,run_concat]
    have h := error_bound b u hu (run b u (SixArm.read p c y) j) n
    rw [funext (inlet_clock b u (SixArm.read p c y) j)] at h
    exact h

theorem common_target (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (j n : TreeN) (z : C) :
        ∃ y : V p, common p c j x y ∧
            (∀ i, TreeN.PathLE (j+s n) i → SixArm.inlet p c y i = SixArm.inlet p c x i) ∧
            atBank p c b u y (j+s n) = z ∧
            gain b (s n) * budget p c y j (s n) =
                D (c106Diff z (coast b u (atBank p c b u x j) (s n))) ∧
            B p y y + budget p c x j (s n) = B p x x + budget p c y j (s n) := by
    obtain ⟨w,hw,hz,he⟩ := target_stream b u hu n (c106Diff z (coast b u (atBank p c b u x j) (s n)))
    let y := splice p c x j w.inlet (s n)
    obtain ⟨hb,ht,hp,hl,ha⟩ := splice_frame p c x j w.inlet (s n)
    have hh : common p c j x y := ⟨hb,ht,hp⟩
    let v := run b u (SixArm.read p c y) j
    have hi : ∀ i, TreeN.PathLT i (s n) → (driven v).inlet i = w.inlet i := by
        intro i l
        exact (inlet_clock b u (SixArm.read p c y) j i).trans (ha i l)
    obtain ⟨hr,hs⟩ := prefix_agree b u (driven v) w hw.symm (s n) hi
    have hi' : v.inlet = (fun i => SixArm.inlet p c y (j+i)) := funext (inlet_clock b u _ j)
    change inputPrefix v.inlet (s n) = _ at hs
    rw [hi'] at hs
    change budget p c y j (s n) = inputPrefix w.inlet (s n) at hs
    refine ⟨y,hh,hl,?_,?_,?_⟩
    · have hbank : v.x = atBank p c b u x j :=
          (bank_read p c b u hu y j).symm.trans (common_bank p c b u hu x y j hh)
      rw [bank_read p c b u hu,run_concat]
      change (run b u v (s n)).x = z
      rw [split_active,hr,hz,hbank]
      have h (a t : F) : a+(t+ -a) = t := by
          rw [add_comm a _,add_assoc,neg_add_cancel,add_zero]
      exact Prod.ext (h _ _) (h _ _)
    · rw [hs,he]
    · rw [hs]
      exact splice_energy _ _ _ _ _ _

theorem reachable_iff (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (j n : TreeN) (z : C) (e : F) :
        (∃ y : V p, common p c j x y ∧
            (∀ i, TreeN.PathLE (j+s n) i → SixArm.inlet p c y i = SixArm.inlet p c x i) ∧
            atBank p c b u y (j+s n) = z ∧ budget p c y j (s n) ≤ e) ↔
        D (c106Diff z (coast b u (atBank p c b u x j) (s n))) ≤ gain b (s n)*e := by
    constructor
    · rintro ⟨y,h,_,hz,he⟩
      rw [← hz]
      exact TreeR.le_trans (common_bound p c b u hu x y j (s n) h)
          (TreeR.mul_le_mul_of_nonneg_left (gain_nonneg b _) he)
    · intro he
      obtain ⟨y,h,ht,hz,hg,_⟩ := common_target p c b u hu x j n z
      rw [← hg] at he
      refine ⟨y,h,ht,hz,TreeR.le_of_not_lt ?_⟩
      exact fun ha => (TreeR.le_iff_not_lt _ _).1 he (TreeR.mul_lt_mul_of_pos_left (gain_pos b n) ha)

theorem cancellation_iff (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (j n : TreeN) (e : F) :
        (∃ y : V p, common p c j x y ∧
            (∀ i, TreeN.PathLE (j+s n) i → SixArm.inlet p c y i = SixArm.inlet p c x i) ∧
            atBank p c b u y (j+s n) = czero ∧ budget p c y j (s n) ≤ e) ↔
        cl104Pow (R b) (s n) * D (atBank p c b u x j) ≤ gain b (s n)*e := by
    have h (z : C) : D (c106Diff czero z) = D z := by
        unfold c106Diff czero r173RotationNorm
        simp only [zero_add,neg_mul,mul_neg,neg_neg]
    rw [reachable_iff p c b u hu,h,coast,quiet_power b u hu]

theorem budget_attained (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (j n : TreeN) (e : F) (he : 𝟘 ≤ e) :
        ∃ y : V p, common p c j x y ∧
            (∀ i, TreeN.PathLE (j+s n) i → SixArm.inlet p c y i = SixArm.inlet p c x i) ∧
            budget p c y j (s n) = e ∧
            D (c106Diff (atBank p c b u y (j+s n)) (coast b u (atBank p c b u x j) (s n))) =
                gain b (s n) * e := by
    let a := r84C_sqrtR (gain b (s n)*e)
    let g := coast b u (atBank p c b u x j) (s n)
    let z : C := (a+g.1,g.2)
    have h : D (c106Diff z g) = gain b (s n)*e := by
        change ((a+g.1)+ -g.1)*((a+g.1)+ -g.1) + (g.2+ -g.2)*(g.2+ -g.2) = _
        rw [add_assoc,add_neg_cancel,add_zero,add_neg_cancel,zero_mul,add_zero]
        exact r84C_sqrtR_square _ (c109_mul_nonneg (gain_nonneg b _) he)
    obtain ⟨y,hc,ht,hz,hg,_⟩ := common_target p c b u hu x j n z
    have hm := hg.trans h
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr (gain_pos b n))
    have h' := congrArg (fun t => i*t) hm
    rw [← mul_assoc,← mul_assoc,mul_comm i,hi,one_mul,one_mul] at h'
    refine ⟨y,hc,ht,h',?_⟩
    rw [hz]
    exact h

end CNNA.FiniteGain
