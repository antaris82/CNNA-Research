import Phase3_0270.AtomTests

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.NativeEuler

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => cl104Pow
local notation "R" => nativeOutletSurvival
local notation "cn" => (natCast : TreeN → Q)
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 600000

def count (n : TreeN) : F := ofQ (cn n)

theorem cnt0 : count o = 𝟘 := ofQ_zero
theorem cnts (n : TreeN) : count (s n) = 𝟙 + count n := by
    change ofQ (𝟙 + cn n) = _
    rw [ofQ_add,ofQ_one]
    rfl

theorem cnt_nn (n : TreeN) : 𝟘 ≤ count n := by
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (TOField.natCast_nonneg _)

private theorem nn1 : (𝟘 : F) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one

private theorem scaleR {a b x : F} (hx : 𝟘 ≤ x) (h : a ≤ b) : a*x ≤ b*x := by
    rw [mul_comm,mul_comm b]
    exact TreeR.mul_le_mul_of_nonneg_left hx h

private theorem more (x : F) {y : F} (hy : 𝟘 ≤ y) : x ≤ x+y := by
    have h := TreeR.add_le_add_left x hy
    rw [add_zero] at h
    exact h

private theorem contract {x r : F} (hx : 𝟘 ≤ x) (hr : r ≤ 𝟙) : r*x ≤ x := by
    have h := scaleR hx hr
    rw [one_mul] at h
    exact h

private theorem cancel {x y z : F} (h : x+z ≤ y+z) : x ≤ y := by
    have hh := TreeR.add_le_add_right (-z) h
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hh
    exact hh

private theorem minus_le {x : F} (hx : 𝟘 ≤ x) : 𝟙 + -x ≤ 𝟙 := by
    have h := TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg hx)
    rw [neg_zero,add_zero] at h
    exact h

theorem pow_add (r : F) (m n : TreeN) : P r (m+n) = P r m * P r n := by
    induction n with
    | nil =>
        change P r (m+o) = P r m * P r o
        rw [TreeN.add_zero,cl104_pow_zero,mul_one]
    | cons h n ih =>
        cases h
        change P r (m+s n) = P r m * P r (s n)
        rw [TreeN.add_succ,cl104_pow_succ,ih,cl104_pow_succ,mul_left_comm]

theorem pow_mul (r : F) (m n : TreeN) : P r (m*n) = P (P r m) n := by
    induction n with
    | nil =>
        change P r (m*o) = P (P r m) o
        rw [TreeN.mul_zero]
        rfl
    | cons h n ih =>
        cases h
        change P r (m*s n) = P (P r m) (s n)
        rw [TreeN.mul_succ,pow_add,ih,cl104_pow_succ]

theorem pow_unit {r : F} (hr : 𝟘 ≤ r) (hr' : r ≤ 𝟙) (n : TreeN) :
        𝟘 ≤ P r n ∧ P r n ≤ 𝟙 := by
    induction n with
    | nil => exact ⟨nn1,TreeR.le_refl _⟩
    | cons h n ih => exact ⟨c109_mul_nonneg hr ih.1,TreeR.le_trans (contract ih.1 hr') ih.2⟩

theorem pow_le {x y e : F} (hx : 𝟘 ≤ x) (hx' : x ≤ 𝟙) (hy : 𝟘 ≤ y) (hy' : y ≤ 𝟙)
        (he : 𝟘 ≤ e) (h : x ≤ y+e) (n : TreeN) : P x n ≤ P y n + count n*e := by
    induction n with
    | nil =>
        change (𝟙 : F) ≤ 𝟙 + count o*e
        rw [cnt0,zero_mul,add_zero]
        exact TreeR.le_refl _
    | cons j n ih =>
        cases j
        have h1 := scaleR (pow_unit hx hx' n).1 h
        rw [right_distrib,mul_comm e] at h1
        have h2 := TreeR.mul_le_mul_of_nonneg_left hy ih
        rw [left_distrib] at h2
        have h3 := contract (c109_mul_nonneg (cnt_nn n) he) hy'
        have h4 := contract he (pow_unit hx hx' n).2
        change x*P x n ≤ y*P y n + count (s n)*e
        rw [cnts,right_distrib,one_mul,add_comm e,← add_assoc]
        exact TreeR.le_trans h1 (TreeR.add_le_add
            (TreeR.le_trans h2 (TreeR.add_le_add_left _ h3)) h4)

theorem bounds (a : F) (ha : 𝟘 ≤ a) (ha' : a ≤ 𝟙) (n : TreeN) :
        let v := P (𝟙 + -a) n
        let t := count n*a
        𝟙 ≤ v+t ∧ v+t ≤ 𝟙 + t*t := by
    induction n with
    | nil =>
        change (𝟙 : F) ≤ 𝟙 + count o*a ∧ 𝟙 + count o*a ≤ 𝟙 + count o*a*(count o*a)
        rw [cnt0,zero_mul,add_zero,zero_mul,add_zero]
        exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
    | cons j n ih =>
        cases j
        let v := P (𝟙 + -a) n
        let t := count n*a
        have ht : 𝟘 ≤ t := c109_mul_nonneg (cnt_nn n) ha
        have hv : v ≤ 𝟙 := (pow_unit (c109_sub_nonneg_of_le ha') (minus_le ha) n).2
        have e : P (𝟙 + -a) (s n) + count (s n)*a = (v+t)+(𝟙 + -v)*a := by
            rw [cnts,right_distrib,one_mul,cl104_pow_succ]
            change (𝟙 + -a)*v + (a+t) = _
            rw [right_distrib,one_mul,neg_mul,right_distrib,one_mul,neg_mul,mul_comm a,
                add_comm a t,add_add_add_comm,add_comm (-(v*a))]
        have h : 𝟙 + -v ≤ t := by
            have hh := TreeR.add_le_add_right (-v) ih.1
            change 𝟙 + -v ≤ v+t + -v at hh
            rw [add_comm v,add_assoc,add_neg_cancel,add_zero] at hh
            exact hh
        constructor
        · change 𝟙 ≤ P (𝟙 + -a) (s n) + count (s n)*a
          rw [e]
          exact TreeR.le_trans ih.1 (more _ (c109_mul_nonneg (c109_sub_nonneg_of_le hv) ha))
        · change P (𝟙 + -a) (s n) + count (s n)*a ≤ 𝟙 + count (s n)*a*(count (s n)*a)
          rw [e,cnts,right_distrib 𝟙 (count n) a,one_mul]
          have h1 := TreeR.add_le_add ih.2 (scaleR ha h)
          change v+t+(𝟙 + -v)*a ≤ 𝟙 + t*t + t*a at h1
          rw [add_assoc 𝟙,← left_distrib,add_comm t a] at h1
          exact TreeR.le_trans h1 (TreeR.add_le_add_left _
              (scaleR (c109_add_nonneg ha ht) (by rw [add_comm a]; exact more _ ha)))


theorem divide (n : TreeN) :
        ∃ i : F, 𝟘 ≤ i ∧ i ≤ 𝟙 ∧ count (s n)*i = 𝟙 := by
    have h : (𝟙 : Q) ≤ cn (s n) := by
        have h1 := TOField.add_le_add_left 𝟙 (TOField.natCast_nonneg (K:=Q) n)
        rw [add_zero] at h1
        exact h1
    have hp : (𝟘 : Q) < cn (s n) := TOField.lt_of_lt_of_le TOField.zero_lt_one h
    refine ⟨ofQ (inv (cn (s n))),?_,?_,?_⟩
    · rw [← ofQ_zero]
      exact ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos hp))
    · have h1 := TOField.inv_le_inv TOField.zero_lt_one h
      rw [inv_one] at h1
      rw [← ofQ_one]
      exact ofQ_le_ofQ h1
    · rw [count,← ofQ_mul,mul_inv_cancel' (LocalStar.ne_zero_of_pos hp),ofQ_one]

theorem compare (a b e : F) (ha : 𝟘 ≤ a) (ha' : a ≤ 𝟙)
        (hb : 𝟘 ≤ b) (hb' : b ≤ 𝟙) (he : 𝟘 ≤ e)
        (n m : TreeN) (h : count m*b ≤ count n*a+e) :
        P (𝟙 + -a) n ≤ P (𝟙 + -b) m + count m*(b*b) + e := by
    have hj : 𝟘 ≤ count m*(b*b) := c109_mul_nonneg (cnt_nn m) (c109_mul_self_nonneg _)
    cases n with
    | nil =>
        change count m*b ≤ count o*a+e at h
        rw [cnt0,zero_mul,zero_add] at h
        exact TreeR.le_trans (bounds b hb hb' m).1 (TreeR.add_le_add (more _ hj) h)
    | cons j l =>
        cases j
        let n := s l
        obtain ⟨i,hi,hi',heq⟩ := divide l
        change count n*i = 𝟙 at heq
        have ht := c109_mul_nonneg hi hb
        have ht' := TreeR.le_trans (contract hb hi') hb'
        let q := 𝟙 + -(i*b)
        have hq : 𝟘 ≤ q := c109_sub_nonneg_of_le ht'
        have hq' : q ≤ 𝟙 := minus_le ht
        have hu := TreeR.mul_le_mul_of_nonneg_left hi h
        change i*(count m*b) ≤ i*(count n*a+e) at hu
        rw [mul_left_comm,left_distrib,← mul_assoc i (count n),mul_comm i (count n),heq,one_mul] at hu
        have h1 : 𝟙 + -a ≤ P q m+i*e := by
            have hh := TreeR.le_trans (bounds (i*b) ht ht' m).1 (TreeR.add_le_add_left (P q m) hu)
            apply cancel (z:=a)
            rw [add_assoc 𝟙,neg_add_cancel,add_zero,add_assoc,add_comm (i*e)]
            exact hh
        have h2 : P q n ≤ (𝟙 + -b)+b*b := by
            have hh := (bounds (i*b) ht ht' n).2
            change P q n + count n*(i*b) ≤ 𝟙 + count n*(i*b)*(count n*(i*b)) at hh
            rw [← mul_assoc (count n),heq,one_mul] at hh
            apply cancel (z:=b)
            rw [add_assoc (𝟙 + -b),add_comm (b*b),← add_assoc,add_assoc 𝟙,neg_add_cancel,add_zero]
            exact hh
        have hpm := pow_unit hq hq' m
        have hpn := pow_unit hq hq' n
        have hx := pow_le (c109_sub_nonneg_of_le ha') (minus_le ha) hpm.1 hpm.2
            (c109_mul_nonneg hi he) h1 n
        have hy := pow_le hpn.1 hpn.2 (c109_sub_nonneg_of_le hb') (minus_le hb)
            (c109_mul_self_nonneg b) h2 m
        rw [← mul_assoc (count n),heq,one_mul,← pow_mul,TreeN.mul_comm,pow_mul] at hx
        exact TreeR.le_trans hx (TreeR.add_le_add_right e hy)


def euler (x : F) (i : TreeN) : F := P (𝟙 + -(x*E i)) (twoPow i)

def ExpNeg (x y : F) : Prop := ConvergesTo (euler x) y

private theorem eps_nn (k : TreeN) : 𝟘 ≤ E k := by
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (eps_nonneg _)

theorem exact_count (x : F) (i : TreeN) : count (twoPow i)*(x*E i) = x := by
    change ofQ (cn (twoPow i)) * (x * ofQ (eps i)) = x
    rw [mul_left_comm,← ofQ_mul,natCast_twoPow_mul_eps,ofQ_one,mul_one]

theorem exact_error (x : F) (i : TreeN) :
        count (twoPow i)*((x*E i)*(x*E i)) = x*x*E i := by
    rw [← mul_assoc,exact_count,mul_assoc]

theorem threshold (x : F) (hx : 𝟘 ≤ x) :
        ∃ j, ∀ i, j ≤ₚ i → x*E i ≤ 𝟙 := by
    obtain ⟨j,hj⟩ := dyadic x o
    change x*E j ≤ ofQ (eps o) at hj
    rw [eps_zero,ofQ_one] at hj
    exact ⟨j,fun _ h => TreeR.le_trans
        (TreeR.mul_le_mul_of_nonneg_left hx (ofQ_le_ofQ (eps_le_eps h))) hj⟩

theorem error_mod (x : F) :
        ∃ j, ∀ k i, j+k ≤ₚ i → x*x*E i ≤ E k := by
    obtain ⟨j,hj⟩ := threshold (x*x) (c109_mul_self_nonneg x)
    refine ⟨j,?_⟩
    intro k i hi
    have h := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg x)
        (ofQ_le_ofQ (eps_le_eps hi))
    rw [eps_add,ofQ_mul,← mul_assoc (x*x)] at h
    exact TreeR.le_trans h (contract (eps_nn k) (hj j (TreeN.le_refl j)))

theorem euler_cauchy (x : F) (hx : 𝟘 ≤ x) : ∃ μ, RCauchyMod (euler x) μ := by
    obtain ⟨l,hl⟩ := threshold x hx
    obtain ⟨m,hm⟩ := error_mod x
    refine ⟨fun k => TreeN.maxN l (m+k),?_⟩
    intro k i j hi hj
    have h := compare (x*E i) (x*E j) 𝟘
        (c109_mul_nonneg hx (eps_nn i)) (hl i (TreeN.le_of_maxN_le_left hi))
        (c109_mul_nonneg hx (eps_nn j)) (hl j (TreeN.le_of_maxN_le_left hj))
        (TreeR.le_refl _) (twoPow i) (twoPow j)
        (by rw [exact_count,exact_count,add_zero]; exact TreeR.le_refl _)
    rw [add_zero,exact_error] at h
    exact TreeR.le_trans h (TreeR.add_le_add_left _ (hm k j (TreeN.le_of_maxN_le_right hj)))

local notation "SeqQ" => CSeq QStar

def powerName (z : SeqQ) : TreeN → SeqQ
    | [] => constSeq 𝟙
    | _::n => mulSeq z (powerName z n)

theorem power_name (z : SeqQ) (n : TreeN) : mkR (powerName z n) = P (mkR z) n := by
    induction n with
    | nil => exact ofQ_one
    | cons j n ih =>
        cases j
        change mkR z * mkR (powerName z n) = mkR z * P (mkR z) n
        rw [ih]

def eulerName (z : SeqQ) (i : TreeN) : SeqQ :=
    powerName (addSeq (constSeq 𝟙) (negSeq (mulSeq z (constSeq (eps i))))) (twoPow i)

theorem euler_name (z : SeqQ) (i : TreeN) : mkR (eulerName z i) = euler (mkR z) i := by
    rw [eulerName,power_name]
    change P (ofQ 𝟙 + -((mkR z)*E i)) (twoPow i) = _
    rw [ofQ_one]
    rfl

theorem exp_exists (x : F) (hx : 𝟘 ≤ x) : ∃ y, ExpNeg x y := by
    obtain ⟨μ,hμ⟩ := euler_cauchy x hx
    obtain ⟨z,hz⟩ := TreeR.exists_rep x
    exact SixArmDecision.limit_of_named_mod (euler x) (eulerName z)
        (fun i => by rw [euler_name,hz]) μ hμ

theorem exp_unique {x y z : F} (h : ExpNeg x y) (g : ExpNeg x z) : y = z :=
    TreeR.limit_unique h g


theorem estimate (x y : F) (hx : 𝟘 ≤ x) (hy : ExpNeg x y) (a e : F) (n : TreeN)
        (ha : 𝟘 ≤ a) (ha' : a ≤ 𝟙) (he : 𝟘 ≤ e)
        (h : count n*a ≤ x+e) (g : x ≤ count n*a+e) :
        P (𝟙 + -a) n ≤ y+e ∧ y ≤ P (𝟙 + -a) n + count n*(a*a) + e := by
    obtain ⟨l,hl⟩ := threshold x hx
    obtain ⟨m,hm⟩ := error_mod x
    constructor
    · apply TreeR.le_of_forall_le_add_eps
      intro k
      obtain ⟨j,hj⟩ := hy (s k)
      let r := TreeN.maxN l (m+s k)
      let i := TreeN.maxN r j
      have hir : r ≤ₚ i := TreeN.le_maxN_left _ _
      have h1 := compare a (x*E i) e ha ha'
          (c109_mul_nonneg hx (eps_nn i)) (hl i (TreeN.le_of_maxN_le_left hir))
          he n (twoPow i) (by rw [exact_count]; exact g)
      rw [exact_error] at h1
      have h2 := TreeR.add_le_add_right e (TreeR.add_le_add
          (hj i (TreeN.le_maxN_right _ _)).1 (hm _ i (TreeN.le_of_maxN_le_right hir)))
      rw [add_assoc y,half,add_assoc y,add_comm (E k),← add_assoc] at h2
      exact TreeR.le_trans h1 h2
    · apply TreeR.le_of_forall_le_add_eps
      intro k
      obtain ⟨j,hj⟩ := hy k
      let i := TreeN.maxN l j
      have h1 := compare (x*E i) a e
          (c109_mul_nonneg hx (eps_nn i)) (hl i (TreeN.le_maxN_left _ _))
          ha ha' he (twoPow i) n (by rw [exact_count]; exact h)
      exact TreeR.le_trans (hj i (TreeN.le_maxN_right _ _)).2 (TreeR.add_le_add_right _ h1)

theorem euler_error (x y : F) (hx : 𝟘 ≤ x) (hy : ExpNeg x y)
        (n : TreeN) (i : F) (hi : 𝟘 ≤ i) (hinv : count n*i = 𝟙)
        (hs : x*i ≤ 𝟙) :
        P (𝟙 + -(x*i)) n ≤ y ∧ y ≤ P (𝟙 + -(x*i)) n + x*x*i := by
    have hc : count n*(x*i) = x := by rw [mul_left_comm,hinv,mul_one]
    have h := estimate x y hx hy (x*i) 𝟘 n (c109_mul_nonneg hx hi) hs (TreeR.le_refl _)
        (by rw [hc,add_zero]; exact TreeR.le_refl _)
        (by rw [hc,add_zero]; exact TreeR.le_refl _)
    rw [add_zero,add_zero,← mul_assoc (count n),hc,← mul_assoc x] at h
    exact h

theorem limit_nn {u : TreeN → F} {x : F} (h : ConvergesTo u x) (hu : ∀ i, 𝟘 ≤ u i) :
        𝟘 ≤ x := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨j,hj⟩ := h k
    exact TreeR.le_trans (hu j) (hj j (TreeN.le_refl _)).1

theorem power_limit (n : TreeN → TreeN) (a : TreeN → F)
        (ha : ∀ i, 𝟘 ≤ a i) (ha' : ∀ i, a i ≤ 𝟙) (hs : ConvergesTo a 𝟘)
        (x y : F) (h : ConvergesTo (fun i => count (n i)*a i) x) (hy : ExpNeg x y) :
        ConvergesTo (fun i => P (𝟙 + -a i) (n i)) y := by
    have hx := limit_nn h (fun i => c109_mul_nonneg (cnt_nn (n i)) (ha i))
    have herr := TreeR.converges_mul h hs
    rw [mul_zero] at herr
    intro k
    obtain ⟨j,hj⟩ := h (s k)
    obtain ⟨l,hl⟩ := herr (s k)
    refine ⟨TreeN.maxN j l,?_⟩
    intro i hi
    have hu := hj i (TreeN.le_of_maxN_le_left hi)
    have hv := (hl i (TreeN.le_of_maxN_le_right hi)).1
    change count (n i)*a i*a i ≤ 𝟘 + E (s k) at hv
    rw [mul_assoc,zero_add] at hv
    have he := estimate x y hx hy (a i) (E (s k)) (n i)
        (ha i) (ha' i) (eps_nn _) hu.1 hu.2
    have h1 := TreeR.le_trans he.1 (more _ (eps_nn (s k)))
    have h2 := TreeR.le_trans he.2 (TreeR.add_le_add_right _ (TreeR.add_le_add_left _ hv))
    rw [add_assoc,half] at h1 h2
    exact ⟨h1,h2⟩


theorem emission_zero : ConvergesTo (fun b => 𝟙 + -R b) 𝟘 := by
    have hh := fixed_window_mass_limit (s o)
    have he : (fun b => sumRL (omegaChildPrefix (s o)) (outletMass (R b))) =
            (fun b => 𝟙 + -R b) := by
        funext b
        rw [outlet_mass_prefix,cl104_pow_succ,cl104_pow_zero,mul_one]
    rw [he] at hh
    exact hh

theorem scaled_rate (n : TreeN → TreeN) (τ : F)
        (hn : ConvergesTo (fun b => EarlyInlet.scaledTime b (n b)) τ) :
        ConvergesTo (fun b => count (n b)*(𝟙 + -R b)) (ofQ sixteenQ * τ) := by
    have h := TreeR.converges_mul native_scaled_emission_limit hn
    have he : (fun b => scaleArity b * (𝟙 + -R b) * EarlyInlet.scaledTime b (n b)) =
            (fun b => count (n b)*(𝟙 + -R b)) := by
        funext b
        rw [mul_comm _ (EarlyInlet.scaledTime _ _),← mul_assoc]
        unfold EarlyInlet.scaledTime scaleArity count
        rw [← ofQ_mul,mul_assoc (cn (n b))]
        have h1 : (c109T b*c109T b) * (r249P b*r249P b) = 𝟙 := by
            rw [mul_comm,mul_mul_mul_comm (r249P b) (r249P b) (c109T b),c109_Pt,mul_one]
        rw [h1,mul_one]
    rw [he] at h
    exact h

theorem scaled_survival (n : TreeN → TreeN) (τ y : F)
        (hn : ConvergesTo (fun b => EarlyInlet.scaledTime b (n b)) τ)
        (hy : ExpNeg (ofQ sixteenQ * τ) y) :
        ConvergesTo (fun b => P (R b) (n b)) y := by
    have h := power_limit n (fun b => 𝟙 + -R b)
        (fun b => c109_sub_nonneg_of_le (TreeR.le_of_lt (native_outlet_survival_interval b).2))
        (fun b => minus_le (TreeR.le_of_lt (native_outlet_survival_interval b).1))
        emission_zero _ y (scaled_rate n τ hn) hy
    have he : (fun b => P (𝟙 + -(𝟙 + -R b)) (n b)) = (fun b => P (R b) (n b)) := by
        funext b
        rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    rw [he] at h
    exact h

theorem scaled_gain (n : TreeN → TreeN) (τ y : F)
        (hn : ConvergesTo (fun b => EarlyInlet.scaledTime b (n b)) τ)
        (hy : ExpNeg (ofQ sixteenQ * τ) y) :
        ConvergesTo (fun b => gain b (n b)) (𝟙 + -y) :=
    TreeR.converges_add (omegaRealConverges_constant 𝟙)
        (TreeR.converges_neg (scaled_survival n τ y hn hy))

theorem sixteen_pos : (𝟘 : F) < ofQ sixteenQ := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (TOField.mul_pos (TOField.mul_pos c109_two_pos c109_two_pos)
        (TOField.mul_pos c109_two_pos c109_two_pos))

theorem scaled_exists (n : TreeN → TreeN) (τ : F)
        (hn : ConvergesTo (fun b => EarlyInlet.scaledTime b (n b)) τ) :
        ∃ y, ExpNeg (ofQ sixteenQ * τ) y ∧
            ConvergesTo (fun b => gain b (n b)) (𝟙 + -y) := by
    have ht := limit_nn hn (fun b => EarlyInlet.time_nonneg b (n b))
    obtain ⟨y,hy⟩ := exp_exists _ (c109_mul_nonneg (TreeR.le_of_lt sixteen_pos) ht)
    exact ⟨y,hy,scaled_gain n τ y hn hy⟩


theorem pow_pos {r : F} (h : 𝟘 < r) (n : TreeN) : 𝟘 < P r n := by
    induction n with
    | nil => exact TreeR.zero_lt_one
    | cons j n ih => exact TreeR.mul_pos h ih

theorem exp_pos (x y : F) (hx : 𝟘 ≤ x) (hy : ExpNeg x y) : 𝟘 < y := by
    obtain ⟨j,hj⟩ := dyadic x (s o)
    have h1 := half o
    change E (s o) + E (s o) = ofQ (eps o) at h1
    rw [eps_zero,ofQ_one] at h1
    have h2 : E (s o) ≤ 𝟙 + -(x*E j) := by
        have h := TreeR.add_le_add_left (E (s o)) hj
        rw [h1] at h
        have g := TreeR.add_le_add_right (-(x*E j)) h
        rw [add_assoc,add_neg_cancel,add_zero] at g
        exact g
    have hp : 𝟘 < E (s o) := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    have hs : x*E j ≤ 𝟙 := TreeR.le_trans hj
        (by rw [← h1]; exact more _ (eps_nn _))
    have hi : count (twoPow j)*E j = 𝟙 := by
        rw [count,← ofQ_mul,natCast_twoPow_mul_eps,ofQ_one]
    exact TreeR.lt_of_lt_of_le (pow_pos (TreeR.lt_of_lt_of_le hp h2) (twoPow j))
        (euler_error x y hx hy _ _ (eps_nn j) hi hs).1

theorem bernoulli (a : F) (ha : 𝟘 ≤ a) (ha' : a ≤ 𝟙) (n : TreeN) :
        let v := P (𝟙 + -a) n
        v + v*(count n*a) ≤ 𝟙 := by
    induction n with
    | nil =>
        change (𝟙 : F) + 𝟙*(count o*a) ≤ 𝟙
        rw [cnt0,zero_mul,mul_zero,add_zero]
        exact TreeR.le_refl _
    | cons j n ih =>
        cases j
        let v := P (𝟙 + -a) n
        let z := (𝟙 + -a)*v
        have hv : 𝟘 ≤ v := (pow_unit (c109_sub_nonneg_of_le ha') (minus_le ha) n).1
        have hz : z ≤ v := contract hv (minus_le ha)
        have e : z + v*a = v := by
            unfold z
            rw [right_distrib,one_mul,neg_mul,mul_comm a,add_assoc,neg_add_cancel,add_zero]
        have h1 := TreeR.add_le_add_left z (scaleR ha hz)
        rw [e] at h1
        have h2 := scaleR (c109_mul_nonneg (cnt_nn n) ha) hz
        change z + z*(count (s n)*a) ≤ 𝟙
        rw [cnts,right_distrib,one_mul,left_distrib,← add_assoc]
        exact TreeR.le_trans (TreeR.add_le_add h1 h2) ih

theorem exp_bound (x y : F) (hx : 𝟘 ≤ x) (hy : ExpNeg x y) : y*x ≤ 𝟙 + -y := by
    obtain ⟨l,hl⟩ := threshold x hx
    have h := TreeR.converges_add hy (TreeR.converges_mul hy (omegaRealConverges_constant x))
    have h1 : y + y*x ≤ 𝟙 := by
        apply TreeR.le_of_forall_le_add_eps
        intro k
        obtain ⟨m,hm⟩ := h k
        let n := TreeN.maxN l m
        have hb := bernoulli (x*E n) (c109_mul_nonneg hx (eps_nn n))
            (hl n (TreeN.le_maxN_left _ _)) (twoPow n)
        change euler x n + euler x n * (count (twoPow n) * (x*E n)) ≤ 𝟙 at hb
        rw [exact_count] at hb
        exact TreeR.le_trans (hm n (TreeN.le_maxN_right _ _)).2 (TreeR.add_le_add_right _ hb)
    have h2 := TreeR.add_le_add_right (-y) h1
    rw [add_comm y,add_assoc,add_neg_cancel,add_zero] at h2
    exact h2

theorem gain_pos_of_exp (x y : F) (hx : 𝟘 < x) (hy : ExpNeg x y) : 𝟘 < 𝟙 + -y :=
    TreeR.lt_of_lt_of_le (TreeR.mul_pos (exp_pos x y (TreeR.le_of_lt hx) hy) hx)
        (exp_bound x y (TreeR.le_of_lt hx) hy)

theorem scaled_positive (τ y : F) (ht : 𝟘 < τ) (hy : ExpNeg (ofQ sixteenQ * τ) y) :
        𝟘 < y ∧ 𝟘 < 𝟙 + -y := by
    have hp := TreeR.mul_pos sixteen_pos ht
    exact ⟨exp_pos _ y (TreeR.le_of_lt hp) hy,gain_pos_of_exp _ y hp hy⟩

end CNNA.NativeEuler
