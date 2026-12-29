import TimeOpt

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.SeriesD2Scale

namespace CNNA.D2TimeSchedule
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "P" => TreeN.PathLT
local notation "qnum" => (natCast : TreeN → QStar)
local notation "T" => CNNA.EarlyInlet.scaledTime

def floorBound (t : Q) : TreeN → TreeN
    | [] => []
    | _::n => if t ≤ qnum n then floorBound t n else n

theorem floor_bound (t : Q) (h0 : 𝟘≤t) (m : TreeN) (hm : t≤qnum m) :
        qnum (floorBound t m)≤t ∧ t≤qnum (floorBound t m)+𝟙 := by
    induction m with
    | nil =>
      change 𝟘≤t ∧ t≤(𝟘:Q)+𝟙
      rw [zero_add]
      exact ⟨h0,TOField.le_trans hm TOField.zero_le_one⟩
    | cons c n ih =>
      cases c
      change qnum (if t≤qnum n then floorBound t n else n)≤t ∧ t≤qnum (if t≤qnum n then floorBound t n else n)+𝟙
      split
      · next h => exact ih h
      · next h =>
        have hh : qnum n ≤ t := TOField.le_of_lt ((TOField.lt_or_le (qnum n) t).resolve_right h)
        change t≤𝟙+qnum n at hm
        rw [add_comm] at hm
        exact ⟨hh,hm⟩

def rounded (t : Q) : TreeN := s (floorBound t (archBound t))

theorem rounded_bound (t : Q) (ht : 𝟘≤t) :
        t≤qnum (rounded t) ∧ qnum (rounded t)≤t+𝟙 := by
    have h := floor_bound t ht (archBound t) (le_archBound t)
    change t≤𝟙+qnum (floorBound t (archBound t)) ∧ 𝟙+qnum (floorBound t (archBound t))≤t+𝟙
    rw [add_comm 𝟙 (qnum (floorBound t (archBound t)))]
    exact ⟨h.2,TOField.add_le_add_right _ h.1⟩

def positiveApprox (c : CSeq Q) (b : TreeN) : Q :=
    if approxAt c b ≤ 𝟘 then 𝟘 else approxAt c b

theorem positive_approx_nonneg (c : CSeq Q) (b : TreeN) : 𝟘≤positiveApprox c b := by
    unfold positiveApprox
    split
    · exact TOField.le_refl _
    · next h => exact TOField.le_of_lt ((TOField.lt_or_le 𝟘 (approxAt c b)).resolve_right h)

theorem positive_approx_converges (c : CSeq Q) (hc : 𝟘≤mkR c) :
    ConvergesTo (fun b => ofQ (positiveApprox c b)) (mkR c) := by
    intro k
    refine ⟨k,fun b hb => ?_⟩
    have h := approxAt_close c b
    have he := ofQ_le_ofQ (eps_le_eps (K:=Q) hb)
    change mkR c≤ofQ (approxAt c b)+ofQ (eps b) ∧ ofQ (approxAt c b)≤mkR c+ofQ (eps b) at h
    change ofQ (positiveApprox c b)≤mkR c+ofQ (eps k) ∧ mkR c≤ofQ (positiveApprox c b)+ofQ (eps k)
    unfold positiveApprox
    split
    · next hq =>
      rw [ofQ_zero,zero_add]
      have hek : (𝟘:F)≤ofQ (eps (K:=Q) k) := by rw [← ofQ_zero]; exact ofQ_le_ofQ (eps_nonneg _)
      have hq' := ofQ_le_ofQ hq
      rw [ofQ_zero] at hq'
      have h1 := TreeR.le_trans h.1 (TreeR.add_le_add_right _ hq')
      rw [zero_add] at h1
      exact ⟨c109_add_nonneg hc hek,TreeR.le_trans h1 he⟩
    · exact ⟨TreeR.le_trans h.2 (TreeR.add_le_add_left _ he),TreeR.le_trans h.1 (TreeR.add_le_add_left _ he)⟩

def schedule (c : CSeq Q) (b : TreeN) : TreeN :=
    rounded (positiveApprox c b*(r249P b*r249P b))

theorem schedule_positive (c : CSeq Q) (b : TreeN) : P o (schedule c b) := TreeN.zero_lt_succ _

theorem schedule_bounds (c : CSeq Q) (b : TreeN) :
    ofQ (positiveApprox c b)≤T b (schedule c b) ∧
    T b (schedule c b)≤ofQ (positiveApprox c b)+ofQ (c109T b*c109T b) := by
    let a := positiveApprox c b
    let w := r249P b*r249P b
    let d := c109T b*c109T b
    have h0 : 𝟘≤a*w := TOField.mul_nonneg (positive_approx_nonneg c b) (mul_self_nonneg _)
    have h := rounded_bound (a*w) h0
    have hd : 𝟘≤d := mul_self_nonneg _
    have e : w*d=𝟙 := by
      unfold w d
      rw [mul_mul_mul_comm (r249P b) (r249P b) (c109T b),c109_Pt,mul_one]
    have h1 := TOField.mul_le_mul_of_nonneg_right hd h.1
    have h2 := TOField.mul_le_mul_of_nonneg_right hd h.2
    rw [mul_assoc,e,mul_one] at h1
    rw [right_distrib,one_mul,mul_assoc,e,mul_one] at h2
    constructor
    · exact ofQ_le_ofQ h1
    · rw [← ofQ_add]
      exact ofQ_le_ofQ h2

theorem schedule_converges (c : CSeq Q) (hc : 𝟘≤mkR c) :
        ConvergesTo (fun b => T b (schedule c b)) (mkR c) := by
    let f := fun b => T b (schedule c b)+ -(ofQ (positiveApprox c b))
    have hg := TreeR.converges_mul native_inverse_arity_converges native_inverse_arity_converges
    rw [zero_mul] at hg
    have he : (fun b => ofQ (c109T b)*ofQ (c109T b))=fun b => ofQ (c109T b*c109T b) := by
      funext b; rw [ofQ_mul]
    rw [he] at hg
    have hf : ConvergesTo f 𝟘 := by
      apply CNNA.SeriesD2Final.squeeze hg
      · intro b
        exact c109_sub_nonneg_of_le (schedule_bounds c b).1
      · intro b
        have h := TreeR.add_le_add_right (-(ofQ (positiveApprox c b))) (schedule_bounds c b).2
        rwa [add_right_comm,add_neg_cancel,zero_add] at h
    have hh := TreeR.converges_add hf (positive_approx_converges c hc)
    rw [zero_add] at hh
    have hev : (fun b => f b+ofQ (positiveApprox c b))=fun b => T b (schedule c b) := by
      funext b
      unfold f
      rw [add_assoc,neg_add_cancel,add_zero]
    rwa [hev] at hh

theorem any_nonnegative_duration (τ : F) (hτ : 𝟘≤τ) :
    ∃ n : TreeN → TreeN, (∀ b, P o (n b)) ∧ ConvergesTo (fun b => T b (n b)) τ := by
    obtain ⟨c,hc⟩ := TreeR.exists_rep τ
    rw [← hc] at hτ ⊢
    exact ⟨schedule c,schedule_positive c,schedule_converges c hτ⟩

end CNNA.D2TimeSchedule
