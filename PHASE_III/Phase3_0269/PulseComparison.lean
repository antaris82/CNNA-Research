import Phase3_0269.SixArmBudget
import Phase3_0269.SameEnergy

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.ExteriorChoice

namespace CNNA.PulseComparison

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "t₃" => s (s (s o))

variable (p : N) (c : SixArm.Site) (b : TreeN)

def energies (x : V p) (n : TreeN) : F × F × F :=
    let y := SixArm.path p c b (rotor b) x n
    let z := SixArm.path p c b (rotor b) x (s n)
    (D (SixArm.bank p c y),D (SixArm.inlet p c y o),D (SixArm.tape p c z o))

theorem exterior_read (d : Bool) (n : TreeN) :
        energies p c b (SixArm.prepared_exterior p c b d) n =
            (D (atTick b d n).x,D ((atTick b d n).inlet o),
            D (pulse b (rotor b) (start b d) n)) := by
    let y := SixArm.prepared_exterior p c b d
    let f := fun k => SixArm.read p c (SixArm.path p c b (rotor b) y k)
    have h (k : TreeN) : f k = atTick b d k := by
        unfold f y atTick
        rw [SixArm.read_path p c b _ (rotor_unit b),SixArm.reads_exterior]
    change (D (f n).x,D ((f n).inlet o),D ((f (s n)).stored o)) = _
    rw [h,h]
    rfl

theorem beyond_three (d : Bool) (k : TreeN) :
        (atTick b d (t₃+k)).x = czero ∧
        (atTick b d (t₃+k)).inlet = blank ∧
        pulse b (rotor b) (start b d) (t₃+k) = czero := by
    unfold atTick
    rw [run_concat,pulse_concat,terminal]
    let w := finish (first b d) (middle b d) (last d)
    have hq : quiet w := fun _ => rfl
    have hz : w.x = czero := rfl
    refine ⟨silent_active b (rotor b) w hq hz k,funext (quiet_run b (rotor b) w hq k),?_⟩
    rw [emission b (rotor b) w hq,hz,outletPhase,r173Rotation_mul_comm czero,cmul_zero,cmul_zero]

theorem tick_coordinates (n : TreeN) :
        D (atTick b false n).x = D (atTick b true n).x ∧
        D (pulse b (rotor b) (start b false) n) = D (pulse b (rotor b) (start b true) n) := by
    obtain ⟨ha,hb⟩ := identical_active b
    obtain ⟨hf,hm,hl⟩ := identical_output b
    obtain ⟨fa,ma,la⟩ := delivered b false
    obtain ⟨ft,mt,lt⟩ := delivered b true
    cases n with
    | nil =>
        change D (start b false).x = D (start b true).x ∧ _
        rw [same_source,same_source]
        exact ⟨rfl,(congrArg r173RotationNorm fa).trans (hf.trans (congrArg r173RotationNorm ft).symm)⟩
    | cons a n =>
        cases a
        cases n with
        | nil =>
            refine ⟨ha,?_⟩
            exact (congrArg r173RotationNorm ma).trans (hm.trans (congrArg r173RotationNorm mt).symm)
        | cons a n =>
            cases a
            cases n with
            | nil =>
                refine ⟨hb,?_⟩
                exact (congrArg r173RotationNorm la).trans (hl.trans (congrArg r173RotationNorm lt).symm)
            | cons a k =>
                cases a
                have ht : s (s (s k)) = t₃+k := by
                    rw [TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,TreeN.zero_add]
                change D (atTick b false (s (s (s k)))).x = D (atTick b true (s (s (s k)))).x ∧
                    D (pulse b (rotor b) (start b false) (s (s (s k)))) =
                    D (pulse b (rotor b) (start b true) (s (s (s k))))
                rw [ht,(beyond_three b false k).1,(beyond_three b true k).1,
                    (beyond_three b false k).2.2,(beyond_three b true k).2.2]
                exact ⟨rfl,rfl⟩

theorem same_entire_history :
        energies p c b (SixArm.prepared_exterior p c b false) =
            energies p c b (SixArm.prepared_exterior p c b true) := by
    funext n
    obtain ⟨hx,hy⟩ := tick_coordinates b n
    have hi := input_at b n hx (tick_coordinates b (s n)).1 hy
    rw [exterior_read,exterior_read,hx,hi,hy]

theorem joint_exterior_obstruction (k : TreeN) :
        let x := SixArm.prepared_exterior p c b false
        let y := SixArm.prepared_exterior p c b true
        let n := t₃+k
        SixArm.bank p c x = SixArm.bank p c y ∧
        SixArm.tape p c x = blank ∧ SixArm.tape p c y = blank ∧
        energies p c b x = energies p c b y ∧
        SixArm.bank p c (SixArm.path p c b (rotor b) x n) = czero ∧
        SixArm.bank p c (SixArm.path p c b (rotor b) y n) = czero ∧
        SixArm.score p c b (rotor b) minus x n = 𝟘 ∧
        SixArm.score p c b (rotor b) plus y n = 𝟘 ∧
        𝟙+𝟙 ≤ SixArm.score p c b (rotor b) plus x n ∧
        𝟙+𝟙 ≤ SixArm.score p c b (rotor b) minus y n := by
    obtain ⟨hx,ht⟩ := SixArm.same_local p c b false
    obtain ⟨hy,hu⟩ := SixArm.same_local p c b true
    exact ⟨hx.trans hy.symm,ht,hu,same_entire_history p c b,
        (exterior_terminal_silent p c b false k).1,(exterior_terminal_silent p c b true k).1,
        (exterior_dark_forever p c b k).1,(exterior_dark_forever p c b k).2,
        exterior_bright_forever p c b k⟩

theorem no_energy_only_rule (k : TreeN) :
        ¬ ∃ f : C → Stream → (TreeN → F × F × F) → F, ∀ x : V p,
          SixArm.tape p c x = blank →
          f (SixArm.bank p c x) (SixArm.tape p c x) (energies p c b x) =
            SixArm.score p c b (rotor b) plus x (t₃+k) := by
    rintro ⟨f,hf⟩
    obtain ⟨hb,ht,hu,he,_,_,_,hz,hg,_⟩ := joint_exterior_obstruction p c b k
    have h := hf _ ht
    rw [hb,ht,← hu,he,hf _ hu,hz] at h
    rw [← h] at hg
    have ho := TreeR.zero_lt_one (K:=QStar)
    have hh := TreeR.add_le_add_right (𝟙 : F) (TreeR.le_of_lt ho)
    rw [zero_add] at hh
    exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le ho (TreeR.le_trans hh hg))

def floor (b : TreeN) : F := gap b (rotor b)*gap b (rotor b)

theorem first_two_equal (w : State)
        (h₀ : w.inlet o = czero) (h₁ : w.inlet (s o) = czero) (f : C → F) :
        book f b (rotor b) w (s (s o)) =
            book f b (rotor b) (JointStep.prepare w.x) (s (s o)) := by
    let T := collision b (rotor b)
    change f (T ((T (w.x,w.inlet o)).1,w.inlet (s o))).2 + (f (T (w.x,w.inlet o)).2 + 𝟘) = _
    rw [h₀,h₁]
    rfl

theorem two_quiet_caps (x : C) (hx : r173RotationUnit x) :
        book plus b (rotor b) (JointStep.prepare x) (s (s o)) ≤ 𝟙 ∧
        book minus b (rotor b) (JointStep.prepare x) (s (s o)) ≤ 𝟙 := by
    have H : D (JointStep.prepare x).x + inputPrefix (JointStep.prepare x).inlet (s (s o)) = 𝟙 := by
        change D x + (D czero + (D czero + 𝟘)) = 𝟙
        have h : D czero = 𝟘 := by unfold r173RotationNorm czero; rw [zero_mul,zero_add]
        change D x = 𝟙 at hx
        rw [h,add_zero,add_zero,add_zero,hx]
    have hl := prefix_plus_bound b _ (rotor_unit b) (JointStep.prepare x) (s (s o))
    have hr := prefix_minus_bound b _ (rotor_unit b) (JointStep.prepare x) (s (s o))
    rw [H] at hl hr
    exact ⟨hl,hr⟩

theorem two_floors (w : State) (hx : r173RotationUnit w.x)
        (h₀ : w.inlet o = czero) (h₁ : w.inlet (s o) = czero) :
        let l := book plus b (rotor b) w (s (s o))
        let r := book minus b (rotor b) w (s (s o))
        floor b ≤ l*r ∧ floor b ≤ l ∧ floor b ≤ r := by
    dsimp only
    rw [first_two_equal b w h₀ h₁ plus,first_two_equal b w h₀ h₁ minus]
    have hg := two_tick_gap b (rotor b) (JointStep.prepare w.x) (quiet_prepare w.x) hx
    obtain ⟨hl,hr⟩ := two_quiet_caps b w.x hx
    have hL := TreeR.mul_le_mul_of_nonneg_left
        (book_nonneg plus plus_nonneg b (rotor b) (JointStep.prepare w.x) (s (s o))) hr
    have hR := TreeR.mul_le_mul_of_nonneg_left
        (book_nonneg minus minus_nonneg b (rotor b) (JointStep.prepare w.x) (s (s o))) hl
    rw [mul_one] at hL
    rw [mul_one,mul_comm] at hR
    exact ⟨hg,TreeR.le_trans hg hL,TreeR.le_trans hg hR⟩

theorem after_two (w : State) (f : C → F) (hf : ∀ z, 𝟘 ≤ f z) (n : TreeN) :
        book f b (rotor b) w (s (s o)) ≤ book f b (rotor b) w (s (s n)) := by
    have ht : s (s n) = s (s o)+n := by rw [TreeN.succ_add,TreeN.succ_add,TreeN.zero_add]
    rw [ht,book_concat]
    have ha := TreeR.add_le_add_right (book f b (rotor b) w (s (s o)))
        (book_nonneg f hf b (rotor b) (run b (rotor b) w (s (s o))) n)
    rw [zero_add] at ha
    exact ha

theorem protected_floors (x : V p) (hx : r173RotationUnit (SixArm.bank p c x))
        (h₀ : SixArm.inlet p c x o = czero) (h₁ : SixArm.inlet p c x (s o) = czero)
        (n : TreeN) :
        let l := SixArm.score p c b (rotor b) plus x (s (s n))
        let r := SixArm.score p c b (rotor b) minus x (s (s n))
        𝟘 < floor b ∧ floor b ≤ l*r ∧ floor b ≤ l ∧ floor b ≤ r := by
    dsimp only
    rw [SixArm.score_eq p c b _ (rotor_unit b),SixArm.score_eq p c b _ (rotor_unit b)]
    let w := SixArm.read p c x
    obtain ⟨hg,hl,hr⟩ := two_floors b w hx h₀ h₁
    have hL := after_two b w plus plus_nonneg n
    have hR := after_two b w minus minus_nonneg n
    have hm := TreeR.mul_le_mul_of_nonneg_left
        (book_nonneg plus plus_nonneg b (rotor b) w (s (s o))) hR
    have hn := TreeR.mul_le_mul_of_nonneg_left
        (book_nonneg minus minus_nonneg b (rotor b) w (s (s n))) hL
    rw [mul_comm (book minus _ _ _ _),mul_comm (book minus _ _ _ _)] at hn
    exact ⟨native_gap_pos b,TreeR.le_trans hg (TreeR.le_trans hm hn),
        TreeR.le_trans hl hL,TreeR.le_trans hr hR⟩

def pullPair (b : TreeN) (v : C) := undo b (rotor b) (czero,v)

def release (v : C) : V p :=
    preparePrefix p c (pullPair b v).1 (push (pullPair b v).2 blank) (s o)

def done (v : C) : State := ⟨czero,blank,push v blank⟩

theorem release_read (v : C) :
        SixArm.read p c (release p c b v) = back b (rotor b) (done v) := by
    unfold release preparePrefix
    rw [SixArm.read_assign]
    congr 1
    funext j
    cases j with
    | nil => rfl
    | cons d n => cases d; rfl

theorem release_energy (v : C) :
        B p (release p c b v) (release p c b v) = D v := by
    unfold release
    rw [prefix_prepare_energy]
    have ht := collision_total b _ (rotor_unit b) (pullPair b v)
    rw [pullPair,collision_undo b _ (rotor_unit b)] at ht
    change D czero+D v = _ at ht
    have hz : D czero = 𝟘 := by unfold r173RotationNorm czero; rw [zero_mul,zero_add]
    rw [hz,zero_add] at ht
    change D (pullPair b v).1 + (D (pullPair b v).2 + 𝟘) = D v
    rw [add_zero]
    exact ht.symm

theorem release_bank (v : C) (hv : r173RotationUnit v) :
        D (SixArm.bank p c (release p c b v)) = cl104Beta b * cl104Beta b := by
    change D (SixArm.read p c (release p c b v)).x = _
    rw [release_read]
    change D (pull b czero v) = _
    have he : pull b czero v = r173RotationMul (creal (cl104Beta b)) v := by
        rw [pull_last,creal_scale]
        rfl
    change D v = 𝟙 at hv
    rw [he,r173Rotation_norm_mul,hv,mul_one]
    exact c106_scalar_norm _

theorem release_later (v : C) (n : TreeN) :
        SixArm.bank p c (SixArm.path p c b (rotor b) (release p c b v) (s n)) = czero ∧
        SixArm.inlet p c (SixArm.path p c b (rotor b) (release p c b v) (s n)) = blank ∧
        SixArm.score p c b (rotor b) plus (release p c b v) (s n) = plus v ∧
        SixArm.score p c b (rotor b) minus (release p c b v) (s n) = minus v := by
    let x := release p c b v
    have ht : s n = (s o)+n := by rw [TreeN.succ_add,TreeN.zero_add]
    have hr : run b (rotor b) (SixArm.read p c x) (s o) = done v := by
        unfold x
        rw [release_read]
        exact step_back b _ (rotor_unit b) _
    have hq : quiet (done v) := fun _ => rfl
    have hz : (done v).x = czero := rfl
    have hs (f : C → F) (hf : f czero=𝟘) :
            SixArm.score p c b (rotor b) f x (s n) = f v := by
        rw [SixArm.score_eq p c b _ (rotor_unit b),ht,book_concat,hr,
            silent_book b _ _ hq hz f hf n,zero_add,← final_read,hr]
        change f v + 𝟘 = _
        rw [add_zero]
    have hp : plus czero=𝟘 := by unfold plus czero; rw [zero_add,zero_mul,zero_mul]
    have hm : minus czero=𝟘 := by unfold minus czero; rw [neg_zero,zero_add,zero_mul,zero_mul]
    refine ⟨?_,?_,hs plus hp,hs minus hm⟩
    · change (SixArm.read p c (SixArm.path p c b (rotor b) x (s n))).x = _
      rw [SixArm.read_path p c b _ (rotor_unit b),ht,run_concat,hr]
      exact silent_active b _ _ hq hz n
    · change (SixArm.read p c (SixArm.path p c b (rotor b) x (s n))).inlet = _
      rw [SixArm.read_path p c b _ (rotor_unit b),ht,run_concat,hr]
      exact funext (quiet_run b _ _ hq n)

theorem split_unit (l r : F) (hl : 𝟘 ≤ l) (hr : 𝟘 ≤ r) (ht : l+r = 𝟙) :
        ∃ v : C, r173RotationUnit v ∧ plus v = l ∧ minus v = r := by
    let a := r84C_sqrtR (l+l)
    let d := r84C_sqrtR (r+r)
    let v : C := ((a+d)*c109Half,(a+ -d)*c109Half)
    have ha : a*a = l+l := r84C_sqrtR_square _ (c109_add_nonneg hl hl)
    have hd : d*d = r+r := r84C_sqrtR_square _ (c109_add_nonneg hr hr)
    have h₁ : v.1 + v.2 = a := by
        change (a+d)*c109Half+(a+ -d)*c109Half = a
        rw [← right_distrib,add_add_add_comm,add_neg_cancel,add_zero,right_distrib,
            ← left_distrib,c109_half_double,mul_one]
    have h₂ : v.1 + -v.2 = d := by
        change (a+d)*c109Half+ -((a+ -d)*c109Half) = d
        rw [← neg_mul,neg_add,neg_neg,← right_distrib,add_add_add_comm,add_neg_cancel,
            zero_add,right_distrib,← left_distrib,c109_half_double,mul_one]
    have hL : plus v = l := by
        rw [plus,h₁,ha,right_distrib,← left_distrib,c109_half_double,mul_one]
    have hR : minus v = r := by
        rw [minus,h₂,hd,right_distrib,← left_distrib,c109_half_double,mul_one]
    refine ⟨v,?_,hL,hR⟩
    change D v = 𝟙
    rw [← split,hL,hR,ht]

theorem all_one_tick_splits (l r : F) (hl : 𝟘 ≤ l) (hr : 𝟘 ≤ r) (ht : l+r = 𝟙) :
        ∃ x : V p, B p x x = 𝟙 ∧ SixArm.tape p c x = blank ∧
        D (SixArm.bank p c x) = cl104Beta b * cl104Beta b ∧
        𝟘 < D (SixArm.bank p c x) ∧ (∀ j, SixArm.inlet p c x (s j) = czero) ∧
        ∀ n : TreeN, SixArm.bank p c (SixArm.path p c b (rotor b) x (s n)) = czero ∧
            SixArm.inlet p c (SixArm.path p c b (rotor b) x (s n)) = blank ∧
            SixArm.score p c b (rotor b) plus x (s n) = l ∧
            SixArm.score p c b (rotor b) minus x (s n) = r := by
    obtain ⟨v,hv,hL,hR⟩ := split_unit l r hl hr ht
    have H := release_bank p c b v hv
    refine ⟨release p c b v,(release_energy p c b v).trans hv,?_,H,?_,?_,?_⟩
    · change (SixArm.read p c (release p c b v)).stored = _
      rw [release_read]
      rfl
    · rw [H,cl104_beta_sq_rational,← ofQ_zero]
      exact ofQ_lt_ofQ (cl104_beta_sq_pos b)
    · intro j
      change (SixArm.read p c (release p c b v)).inlet (s j) = _
      rw [release_read]
      rfl
    · intro n
      obtain ⟨hx,hi,hp,hm⟩ := release_later p c b v n
      exact ⟨hx,hi,hp.trans hL,hm.trans hR⟩

theorem finite_exact_tie :
        ∃ x : V p, B p x x = 𝟙 ∧ SixArm.tape p c x = blank ∧
        𝟘 < D (SixArm.bank p c x) ∧ (∀ j, SixArm.inlet p c x (s j) = czero) ∧
        ∀ n : TreeN, SixArm.bank p c (SixArm.path p c b (rotor b) x (s n)) = czero ∧
            SixArm.score p c b (rotor b) plus x (s n) = c109Half ∧
            SixArm.score p c b (rotor b) minus x (s n) = c109Half := by
    have hh := TreeR.le_of_lt c109_half_pos
    obtain ⟨x,he,ht,_,hb,hi,h⟩ := all_one_tick_splits p c b c109Half c109Half hh hh c109_half_double
    exact ⟨x,he,ht,hb,hi,fun n => ⟨(h n).1,(h n).2.2⟩⟩

theorem unique_coordinates (x : V p) (v : C) :
        (SixArm.bank p c (SixArm.step p c b (rotor b) x) = czero ∧
        SixArm.tape p c (SixArm.step p c b (rotor b) x) o = v) ↔
        (SixArm.bank p c x,SixArm.inlet p c x o) = pullPair b v := by
    rw [SixArm.read_bank,SixArm.read_fresh p c b _ (rotor_unit b)]
    constructor
    · rintro ⟨hl,hr⟩
      have h := undo_collision b _ (rotor_unit b) (SixArm.bank p c x,SixArm.inlet p c x o)
      rw [← h]
      exact congrArg (undo b (rotor b)) (Prod.ext hl hr)
    · intro he
      rw [he,pullPair,collision_undo b _ (rotor_unit b)]
      exact ⟨rfl,rfl⟩

theorem pull_scaling (v : C) :
        pullPair b v = (r173RotationMul (creal (cl104Beta b)) v,
            r173RotationMul (creal (cl104A b)) v) := by
    unfold pullPair undo turn
    dsimp only
    rw [cmul_zero,creal_scale,creal_scale]
    unfold mix transpose parallel r173RotationMul r173RotationInv rotor czero
    simp only [mul_zero,zero_add,neg_mul,neg_neg]
    rfl

theorem unique_cost (x : V p) (v : C)
        (hb : SixArm.bank p c (SixArm.step p c b (rotor b) x) = czero)
        (hp : SixArm.tape p c (SixArm.step p c b (rotor b) x) o = v) :
        D (SixArm.bank p c x) = (cl104Beta b * cl104Beta b)*D v ∧
        D (SixArm.inlet p c x o) = (cl104A b * cl104A b)*D v := by
    have h := (unique_coordinates p c b x v).mp ⟨hb,hp⟩
    rw [pull_scaling] at h
    obtain ⟨hl,hr⟩ := Prod.mk.inj h
    have hz (t : F) : D (creal t) = t*t := c106_scalar_norm _
    rw [hl,hr,r173Rotation_norm_mul,r173Rotation_norm_mul,hz,hz]
    exact ⟨rfl,rfl⟩

theorem release_tick (v : C) :
        SixArm.bank p c (SixArm.step p c b (rotor b) (release p c b v)) = czero ∧
        SixArm.tape p c (SixArm.step p c b (rotor b) (release p c b v)) o = v := by
    apply (unique_coordinates p c b _ v).mpr
    change ((SixArm.read p c (release p c b v)).x,
        (SixArm.read p c (release p c b v)).inlet o) = _
    rw [release_read]
    rfl

theorem release_cost (v : C) (hv : r173RotationUnit v) :
        energies p c b (release p c b v) o = (cl104Beta b * cl104Beta b,cl104A b * cl104A b,𝟙) := by
    obtain ⟨hb,hp⟩ := release_tick p c b v
    obtain ⟨h₁,h₂⟩ := unique_cost p c b _ v hb hp
    change D v = 𝟙 at hv
    change (D (SixArm.bank p c (release p c b v)),D (SixArm.inlet p c (release p c b v) o),
        D (SixArm.tape p c (SixArm.step p c b (rotor b) (release p c b v)) o)) = _
    rw [h₁,h₂,hp,hv,mul_one,mul_one]

theorem release_zeros (v : C) (n : TreeN) :
        energies p c b (release p c b v) (s n) = (𝟘,𝟘,𝟘) := by
    obtain ⟨hx,hi,_,_⟩ := release_later p c b v n
    let y := SixArm.path p c b (rotor b) (release p c b v) (s n)
    have hq : quiet (SixArm.read p c y) := fun j => congrFun hi j
    have hp : SixArm.tape p c (SixArm.step p c b (rotor b) y) o = czero := by
        change (SixArm.read p c (SixArm.step p c b (rotor b) y)).stored o = _
        rw [SixArm.read_step p c b _ (rotor_unit b),(clean_step b _ _ hq).2]
        change r173RotationMul (creal (cl104Beta b))
            (SixArm.bank p c (SixArm.path p c b (rotor b) (release p c b v) (s n))) = _
        rw [hx,cmul_zero]
    have hz : D czero = 𝟘 := by unfold r173RotationNorm czero; rw [zero_mul,zero_add]
    change (D (SixArm.bank p c y),D (SixArm.inlet p c y o),D (SixArm.tape p c (SixArm.step p c b (rotor b) y) o)) = _
    rw [hp]
    unfold y
    rw [hx,hi,hz]
    exact congrArg (fun t => (𝟘,t,𝟘)) hz

theorem release_same_history (v w : C) (hv : r173RotationUnit v) (hw : r173RotationUnit w) :
        energies p c b (release p c b v) = energies p c b (release p c b w) := by
    funext n
    cases n with
    | nil => exact (release_cost p c b v hv).trans (release_cost p c b w hw).symm
    | cons d n =>
        cases d
        exact (release_zeros p c b v n).trans (release_zeros p c b w n).symm

end CNNA.PulseComparison
