import Phase3_0271.D3LampCutoff

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperEWaiting.ActualCode
open CNNA.PaperEWaiting.LampCutoff CNNA.PaperEWaiting CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration
open CNNA.PaperELag

namespace CNNA.PaperEWaiting.LampCutoffLimit

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable (p : N) (g : FFLateralSite)
include p g

theorem bracket_step (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (n : TreeN) :
    lo K G m n≤lo K G m (s n) ∧ hi K G m (s n)≤hi K G m n := by
  let ab:=brackets K G m n
  let d:=mid ab.1 ab.2
  have hv := bracket_valid p g K G m hk hg n
  have hmid := mid_bounds hv.2.1
  letI := test K G m (qconst d)
  by_cases h : Lit K G m (qconst d)
  · have e : brackets K G m (s n)=(d,ab.2) := split_left K G m ab h
    unfold lo hi
    rw [e]
    exact ⟨hmid.1,TOField.le_refl _⟩
  · have e : brackets K G m (s n)=(ab.1,d) := split_right K G m ab h
    unfold lo hi
    rw [e]
    exact ⟨TOField.le_refl _,hmid.2⟩

theorem bracket_nested_add (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (n k : TreeN) :
    lo K G m n≤lo K G m (n+k) ∧ hi K G m (n+k)≤hi K G m n := by
  induction k with
  | nil =>
    change lo K G m n≤lo K G m (n+o) ∧ hi K G m (n+o)≤hi K G m n
    rw [TreeN.add_zero]
    exact ⟨TOField.le_refl _,TOField.le_refl _⟩
  | cons i k ih =>
    cases i
    change lo K G m n≤lo K G m (n+s k) ∧ hi K G m (n+s k)≤hi K G m n
    rw [TreeN.add_succ]
    have h := bracket_step p g K G m hk hg (n+k)
    exact ⟨TOField.le_trans ih.1 h.1,TOField.le_trans h.2 ih.2⟩

theorem bracket_nested (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) {n j : TreeN}
    (h : TreeN.PathLE n j) : lo K G m n≤lo K G m j ∧ hi K G m j≤hi K G m n := by
  obtain ⟨k,e⟩ := TreeN.exists_of_le h
  rw [e]
  exact bracket_nested_add p g K G m hk hg n k

theorem bracket_modulus (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) :
    IsModulus (lo K G m) (fun k => k) := by
  intro k a b ha hb
  have ha' := bracket_nested p g K G m hk hg ha
  have hb' := bracket_nested p g K G m hk hg hb
  have va := bracket_valid p g K G m hk hg a
  have vb := bracket_valid p g K G m hk hg b
  have vk := bracket_valid p g K G m hk hg k
  have ua := TOField.le_trans va.2.1 ha'.2
  have ub := TOField.le_trans vb.2.1 hb'.2
  apply TOField.abs_le_of
  · have h := TOField.add_le_add ha'.1 (TOField.neg_le_neg ub)
    have e : lo K G m k+ -hi K G m k = -eps k := by
      rw [← vk.2.2.2.2.2,neg_add,neg_neg,add_comm]
    rwa [e] at h
  · have h := TOField.add_le_add ua (TOField.neg_le_neg hb'.1)
    rwa [vk.2.2.2.2.2] at h

def cutoffName (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) : CSeq Q :=
    ⟨lo K G m,fun k => k,bracket_modulus p g K G m hk hg⟩

def cutoff (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) : F := mkR (cutoffName p g K G m hk hg)

theorem cutoff_bracket (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (n : TreeN) :
    ofQ (lo K G m n)≤cutoff p g K G m hk hg ∧ cutoff p g K G m hk hg≤ofQ (hi K G m n) := by
  let c := cutoffName p g K G m hk hg
  constructor
  · change ofQ (lo K G m n)≤mkR c
    show RNonneg (mkR c+ -ofQ (lo K G m n))
    exact rnonneg_mk (c:=addSeq c (negSeq (constSeq (lo K G m n))))
      (seqNonneg_of_eventually_nonneg n (fun j hj => sub_nonneg_of_le (bracket_nested p g K G m hk hg hj).1))
  · change mkR c≤ofQ (hi K G m n)
    show RNonneg (ofQ (hi K G m n)+ -mkR c)
    exact rnonneg_mk (c:=addSeq (constSeq (hi K G m n)) (negSeq c))
      (seqNonneg_of_eventually_nonneg n (fun j hj => sub_nonneg_of_le
        (TOField.le_trans (bracket_valid p g K G m hk hg j).2.1 (bracket_nested p g K G m hk hg hj).2)))

theorem cutoff_near (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (n : TreeN) :
    cutoff p g K G m hk hg≤ofQ (lo K G m n)+ofQ (eps n) ∧
      ofQ (hi K G m n)≤cutoff p g K G m hk hg+ofQ (eps n) := by
  have h := cutoff_bracket p g K G m hk hg n
  have hw := (bracket_valid p g K G m hk hg n).2.2.2.2.2
  have e : hi K G m n=lo K G m n+eps n := by
    have e := congrArg (fun x : Q => x+lo K G m n) hw
    rwa [add_assoc,neg_add_cancel,add_zero,add_comm (eps n)] at e
  have eq := congrArg ofQ e
  rw [ofQ_add] at eq
  exact ⟨eq ▸ h.2,by rw [eq]; exact TreeR.add_le_add_right _ h.1⟩

theorem cutoff_range (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) :
    𝟘≤cutoff p g K G m hk hg ∧ cutoff p g K G m hk hg≤𝟙 := by
  have h := cutoff_bracket p g K G m hk hg o
  change ofQ (𝟘:Q)≤cutoff p g K G m hk hg ∧ cutoff p g K G m hk hg≤ofQ (𝟙:Q) at h
  rwa [ofQ_zero,ofQ_one] at h

theorem below_cutoff_lit (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (v : Quad) (hv : 𝟘≤eval v)
    (h : eval v<cutoff p g K G m hk hg) : Lit K G m v := by
  letI := test K G m v
  by_cases hP : Lit K G m v
  · exact hP
  · have hh : cutoff p g K G m hk hg≤eval v := by
      apply TreeR.le_of_forall_le_add_eps
      intro n
      have hn := cutoff_near p g K G m hk hg n
      have hl : ofQ (lo K G m n)≤eval v := by
        apply TreeR.le_of_not_lt
        intro he
        have hL : eval v≤eval (qconst (lo K G m n)) := by rw [eval_const]; exact TreeR.le_of_lt he
        exact hP (lit_down p g K G m v _ (TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one hk))
          (TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) hg) hv hL (bracket_valid p g K G m hk hg n).2.2.2.1)
      exact TreeR.le_trans hn.1 (TreeR.add_le_add_right _ hl)
    exact False.elim (TreeR.not_lt_of_le hh h)

theorem lit_le_cutoff (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (v : Quad)
    (h : Lit K G m v) : eval v≤cutoff p g K G m hk hg := by
  apply TreeR.le_of_forall_le_add_eps
  intro n
  have hn := cutoff_near p g K G m hk hg n
  have hv := bracket_valid p g K G m hk hg n
  have hu : eval v≤ofQ (hi K G m n) := by
    apply TreeR.le_of_not_lt
    intro ht
    have h0 : 𝟘≤eval (qconst (hi K G m n)) := by
      rw [eval_const,← ofQ_zero]
      exact ofQ_le_ofQ (TOField.le_trans hv.1 hv.2.1)
    have he : eval (qconst (hi K G m n))≤eval v := by rw [eval_const]; exact TreeR.le_of_lt ht
    exact hv.2.2.2.2.1 (lit_down p g K G m _ v (TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one hk))
      (TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) hg) h0 he h)
  exact TreeR.le_trans hu hn.2

end CNNA.PaperEWaiting.LampCutoffLimit
