import BornRate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain
open CNNA.BornSparse CNNA.BornBounds
open CNNA.BornQuantile CNNA.BornOutcome
namespace CNNA.BornGrowth

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
local notation "R" => (TreeR.natR : TreeN → F)
local notation "T" => nativeOutletSurvival
local infix:50 " <ₚ " => TreeN.PathLT

theorem relative (b k : TreeN) (q : TreeN → F) (d : F)
        (hs : Sparse q k) (hd : 𝟘 ≤ d) (hw : Within (gain b) q d) :
        𝟙 ≤ R k * (d+d) + R k * gain b (s o) := by
    have h := all_late hw (peak b) hs hd (gain_nonneg b _)
    rw [add_comm (gain b (s o)),left_distrib] at h
    exact h

theorem sharp (k : TreeN → TreeN) (hk : ∀ b, o <ₚ k b)
        (h : ConvergesTo (fun b => R (k b)*gain b (s o)) 𝟘) (j : TreeN) :
        ∃ M : TreeN, ∀ b, M ≤ₚ b →
        (Sparse (calendar b (k b)) (k b) ∧ Within (gain b) (calendar b (k b)) (radius (k b)) ∧
            R (k b)*(radius (k b)+radius (k b)) = 𝟙) ∧
        ∀ q d, Sparse q (k b) → 𝟘 ≤ d → Within (gain b) q d → 𝟙 ≤ R (k b)*(d+d)+ E j := by
    obtain ⟨M,hM⟩ := h j
    refine ⟨M,?_⟩
    intro b hb
    obtain ⟨h0,h1,_⟩ := prefix_rounding b (k b) (hk b)
    have hg := (hM b hb).1
    rw [zero_add] at hg
    exact ⟨⟨h0,h1,radius_eq (hk b)⟩,fun q d hs hd hw =>
        TreeR.le_trans (relative b (k b) q d hs hd hw) (TreeR.add_le_add_left _ hg)⟩

def stopped (b k n : TreeN) : F := if n <ₚ k then gain b n else 𝟙
def flag (k n : TreeN) : Bool := if n <ₚ k then true else false

theorem flagged (k n : TreeN) : hits (flag k) n ≤ₚ n ∧ hits (flag k) n ≤ₚ k := by
    induction n with
    | nil => exact ⟨TreeN.zero_le _,TreeN.zero_le _⟩
    | cons z n ih =>
        cases z
        change hits (flag k) (s n) ≤ₚ s n ∧ hits (flag k) (s n) ≤ₚ k
        rw [step_hits,flag]
        rcases TreeN.le_or_lt k n with h|h
        · rw [ite_eq_right (TreeN.not_lt_of_le h)]
          exact ⟨TreeN.le_trans ih.1 (TreeN.le_succ n),ih.2⟩
        · rw [ite_eq_left h]
          have he := TreeN.succ_le_of_lt (TreeN.lt_succ_of_le ih.1)
          exact ⟨he,TreeN.le_trans he (TreeN.succ_le_of_lt h)⟩

theorem approximation (b k : TreeN) (hk : o <ₚ k) :
        Sparse (stopped b k) k ∧ Within (gain b) (stopped b k) (cl104Pow (T b) k) ∧
        ∀ n, stopped b k n ≤ stopped b k (s n) := by
    have off {n : TreeN} (h : k ≤ₚ n) : stopped b k n = 𝟙 := ite_eq_right (TreeN.not_lt_of_le h)
    have on {n : TreeN} (h : n <ₚ k) : stopped b k n = gain b n := ite_eq_left h
    have aux (n : TreeN) : gain b n ≤ stopped b k n := by
        rcases TreeN.le_or_lt k n with h|h
        · rw [off h]
          exact gain_le b n
        · rw [on h]
          exact TreeR.le_refl _
    refine ⟨⟨(on hk).trans (gain_zero b),⟨k,fun _ h => off h⟩,flag k,?_,fun n => (flagged k n).2⟩,?_,?_⟩
    · intro n hn
      rcases TreeN.le_or_lt k n with h|h
      · rw [off h,off (TreeN.le_trans h (TreeN.le_succ n))]
      · rw [flag,ite_eq_left h] at hn
        cases hn
    · intro n
      have hh := TreeR.add_le_add_left (stopped b k n) (OmegaTerminalDecision.reserve_nonnegative b k)
      rw [add_zero] at hh
      refine ⟨TreeR.le_trans (aux n) hh,?_⟩
      rcases TreeN.le_or_lt k n with h|h
      · rw [off h,gain,add_assoc]
        have e := TreeR.add_le_add_left 𝟙 ((TreeR.nonneg_iff _).2 (FixedOmega.pow_anti b h))
        rw [add_zero,add_comm (cl104Pow (T b) k)] at e
        exact e
      · rw [on h] at hh ⊢
        exact hh
    · intro n
      rcases TreeN.le_or_lt k n with h|h
      · rw [off h,off (TreeN.le_trans h (TreeN.le_succ n))]
        exact TreeR.le_refl _
      · rw [on h]
        exact TreeR.le_trans (FixedOmega.gain_mono b (TreeN.le_succ n)) (aux (s n))

theorem power_add (r : F) (m n : TreeN) :
        cl104Pow r (m+n) = cl104Pow r m * cl104Pow r n := by
    induction n with
    | nil =>
        change cl104Pow r (m+o) = cl104Pow r m * 𝟙
        rw [TreeN.add_zero,mul_one]
    | cons u n ih =>
        cases u
        change cl104Pow r (m+s n) = cl104Pow r m * cl104Pow r (s n)
        rw [TreeN.add_succ,cl104_pow_succ,cl104_pow_succ,ih,← mul_assoc,mul_comm r, mul_assoc]

theorem times_tail (b n : TreeN) :
        R n * cl104Pow (T b) n ≤ ofQ (inv (cl104BetaSqQ b)) := by
    let t := cl104BetaSqQ b
    have ht := cl104_beta_sq_pos b
    have hr : 𝟘 ≤ 𝟙 + -t := by
        rw [show t = cl104BetaSqQ b from rfl,cl104_one_sub_betaSq]
        exact mul_self_nonneg _
    have h := cl104_bernoulli t (TOField.le_of_lt ht) hr n
    have hinc := TOField.add_le_add_right (natCast n*t) (TOField.zero_le_one (K := QStar))
    rw [zero_add] at hinc
    have hh := TOField.le_trans (TOField.mul_le_mul_of_nonneg_left (cl104_powQ_nonneg _ hr n) hinc) h
    have hl := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos ht)) hh
    unfold t at hl
    rw [mul_assoc,mul_assoc,mul_inv_cancel' (LocalStar.ne_zero_of_pos ht),
        mul_one,one_mul,mul_comm,cl104_one_sub_betaSq] at hl
    have hx := ofQ_le_ofQ hl
    rw [ofQ_mul,cl104_powQ_ofQ,← native_outlet_survival_value] at hx
    exact hx

def cost (b : TreeN) : TreeN := archBound (inv (cl104BetaSqQ b))
def half_count (b : TreeN) : TreeN := TreeN.maxN (s b) (delay b (cost b) (s b))
def fast (b : TreeN) : TreeN := half_count b + half_count b

theorem faster (b : TreeN) : b <ₚ fast b := by
    have h : b <ₚ half_count b := TreeN.lt_of_succ_le (TreeN.le_maxN_left _ _)
    have h1 := TreeN.add_le_add_left (half_count b) (TreeN.zero_le (half_count b))
    rw [TreeN.add_zero] at h1
    exact TreeN.lt_of_lt_of_le h h1

theorem scaled_tail (b : TreeN) : R (fast b) * cl104Pow (T b) (fast b) ≤ E b := by
    let n := half_count b
    have h : delay b (cost b) (s b) ≤ₚ n := TreeN.le_maxN_right _ _
    have hx := TreeR.le_trans (times_tail b n) (ofQ_le_ofQ (le_archBound _))
    have hh := delayed_mass b (cost b) (s b) n h _ hx
    rw [mul_comm (cl104Pow (T b) n),mul_assoc,← power_add] at hh
    have ht := TreeR.add_le_add hh hh
    rw [← right_distrib,← natR_add,ReducedScores.half] at ht
    exact ht

theorem countersequence :
        (∀ b, b <ₚ fast b ∧ Sparse (stopped b (fast b)) (fast b) ∧
            Within (gain b) (stopped b (fast b)) (cl104Pow (T b) (fast b)) ∧
            ∀ n, stopped b (fast b) n ≤ stopped b (fast b) (s n)) ∧
        ConvergesTo (fun b => R (fast b)*cl104Pow (T b) (fast b)) 𝟘 := by
    refine ⟨fun b => ⟨faster b,approximation b _ (TreeN.lt_of_le_of_lt (TreeN.zero_le b) (faster b))⟩,?_⟩
    intro j
    refine ⟨j,?_⟩
    intro b hb
    rw [zero_add]
    refine ⟨TreeR.le_trans (scaled_tail b) (ofQ_le_ofQ (eps_le_eps hb)),?_⟩
    exact add_nn (c109_mul_nonneg (cast_nn _) (OmegaTerminalDecision.reserve_nonnegative b _))
        (by rw [← ofQ_zero]; exact ofQ_le_ofQ (eps_nonneg _))

def density (k : TreeN → TreeN) (b : TreeN) : F := R (k b)*ofQ (c109T b*c109T b)

theorem thin (k : TreeN → TreeN) (h : ConvergesTo (density k) 𝟘) :
        ConvergesTo (fun b => R (k b)*gain b (s o)) 𝟘 := by
    have hc := TreeR.converges_mul h native_scaled_emission_limit
    have he : (fun b => density k b * (scaleArity b * (𝟙 + -T b))) =
            fun b => R (k b)*gain b (s o) := by
        apply funext
        intro b
        have hp : (r249P b*r249P b)*(c109T b*c109T b) = 𝟙 := by
            rw [mul_mul_mul_comm,c109_Pt,one_mul]
        rw [density,scaleArity,mul_assoc,← mul_assoc (ofQ (c109T b * c109T b)),
            mul_comm (ofQ (c109T b * c109T b)),← ofQ_mul,hp,ofQ_one,one_mul,gain,
            cl104_pow_succ,cl104_pow_zero,mul_one]
    rw [zero_mul,he] at hc
    exact hc

theorem arity_thin : ConvergesTo (fun b => R (r248Arity b)*gain b (s o)) 𝟘 := by
    have e : density r248Arity = fun b => ofQ (c109T b) := by
        apply funext
        intro b
        change ofQ (r249P b)*ofQ (c109T b*c109T b) = _
        rw [← ofQ_mul,← mul_assoc,c109_Pt,one_mul]
    exact thin r248Arity (by rw [e]; exact native_inverse_arity_converges)

theorem dichotomy {q : TreeN → F} (h : Sparse q TreeN.one) (n : TreeN) :
        q n = 𝟘 ∨ q n = 𝟙 := by
    obtain ⟨hz,⟨j,hj⟩,m,hm,hc⟩ := h
    rcases TreeN.eq_or_lt_of_le (TreeN.zero_le (hits m n)) with h0|h1
    · exact Or.inl (no_hit hz hm n h0.symm)
    have stable (l : TreeN) (hl : n ≤ₚ l) : q l = q n ∧ o <ₚ hits m l := by
        induction l with
        | nil =>
            have e : n = o := TreeN.le_antisymm hl (TreeN.zero_le _)
            subst n
            exact ⟨rfl,h1⟩
        | cons z l ih =>
            cases z
            change n ≤ₚ s l at hl
            rcases TreeN.eq_or_lt_of_le hl with he|ht
            · subst n
              exact ⟨rfl,h1⟩
            obtain ⟨hq,hp⟩ := ih (TreeN.le_of_lt_succ ht)
            change q (s l) = q n ∧ o <ₚ hits m (s l)
            rw [step_hits]
            cases e : m l with
            | false => exact ⟨(hm l e).trans hq,hp⟩
            | true =>
                have hh := hc (s l)
                rw [step_hits,e] at hh
                exact False.elim (TreeN.not_lt_of_le (TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hh)) hp)
    exact Or.inr (((stable (TreeN.maxN j n) (TreeN.le_maxN_right _ _)).1).symm.trans
        (hj _ (TreeN.le_maxN_left _ _)))

local notation "H" => (ofQ ffDRPResidueHalf : F)

theorem one_best {p r q : TreeN → F} {d : F}
        (sr : Sparse r TreeN.one) (wr : Within p r H)
        (sq : Sparse q TreeN.one) (wq : Within p q d) : Within p r d := by
    intro n
    have hh : H + H = 𝟙 := by rw [← ofQ_add,half_sum,ofQ_one]
    have use_d (h : H ≤ d) := And.intro
        (TreeR.le_trans (wr n).1 (TreeR.add_le_add_left _ h))
        (TreeR.le_trans (wr n).2 (TreeR.add_le_add_left _ h))
    have same (e : r n = q n) : p n ≤ r n+d ∧ r n ≤ p n+d := by
        rw [e]
        exact wq n
    rcases dichotomy sr n with hr|hr <;> rcases dichotomy sq n with hq|hq
    · exact same (hr.trans hq.symm)
    · apply use_d
      have h := (wr n).1
      have g := (wq n).2
      rw [hr,zero_add] at h
      rw [hq] at g
      have e := TreeR.le_trans g (TreeR.add_le_add_right d h)
      rw [← hh,add_comm H d] at e
      exact drop_right e
    · apply use_d
      have h := (wr n).2
      have g := (wq n).1
      rw [hr,← hh] at h
      rw [hq,zero_add] at g
      exact TreeR.le_trans (drop_right h) g
    · exact same (hr.trans hq.symm)

theorem one_exact (b : TreeN) (q : TreeN → F) (d : F)
        (hs : Sparse q TreeN.one) (hw : Within (gain b) q d) :
        Within (gain b) (calendar b TreeN.one) d := by
    obtain ⟨h0,h1,_⟩ := prefix_rounding b TreeN.one (TreeN.zero_lt_succ _)
    rw [radius_one] at h1
    exact one_best h0 h1 hs hw

end CNNA.BornGrowth
