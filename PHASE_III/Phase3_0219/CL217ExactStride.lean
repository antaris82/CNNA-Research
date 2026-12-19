import Phase3_0219.CL217Grid
import Phase3_0219.CL217VisibleStride
import Rootless_Global.G93TreeNStrongInduction
-- CL-217 (claim 8979821f1a494eeca003083b2bdc8f4d): accepted candidate file candidates/CL-217/8979821f1a494eeca003083b2bdc8f4d/ExactStrideDraft.lean, body verbatim; integrated as native module Phase3_0219.CL217ExactStride; import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.ExactStride
open StrideGrid VisibleStride

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "F" => TreeR QStar

def pair (z : Q) (n : TreeN) : Q × Q :=
  UnaryPath.iterate (fun r : Q × Q => (r.2, z*r.2 + -r.1)) n (𝟘,𝟙)

def C (z : Q) (n : TreeN) : Q := (pair z n).2

theorem lift_pair (z : Q) (n : TreeN) :
    (ofQ (pair z n).1, ofQ (pair z n).2) = coeffPair (ofQ z) n := by
  induction n with
  | nil =>
    change (ofQ (𝟘 : Q), ofQ (𝟙 : Q)) = ((𝟘 : F), (𝟙 : F))
    rw [ofQ_zero, ofQ_one]
  | cons c n ih =>
    cases c
    change (ofQ (pair z n).2, ofQ (z * (pair z n).2 + -(pair z n).1)) =
      ((coeffPair (ofQ z) n).2, ofQ z * (coeffPair (ofQ z) n).2 +
       -(coeffPair (ofQ z) n).1)
    rw [← ih,ofQ_add,ofQ_mul,ofQ_neg]

theorem clear (f : TreeN → Q) (n : TreeN) :
    ∃ d, TreeN.PathLT o d ∧ ∀ i, TreeN.PathLE i n → Integral (natCast d * f i) := by
  induction n with
  | nil =>
    obtain ⟨d,hd,h⟩ := den (f o)
    refine ⟨d,hd,?_⟩
    intro i hi
    rw [TreeN.le_antisymm hi (TreeN.zero_le i)]
    exact h
  | cons c n ih =>
    cases c
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨e,he,g⟩ := den (f (s n))
    refine ⟨d*e,TreeN.mul_pos hd he,?_⟩
    intro i hi
    rw [natCast_mul]
    rcases TreeN.eq_or_lt_of_le hi with eq | lt
    · rw [eq,mul_assoc]
      exact int_mul (int_nat d) g
    · rw [mul_comm (natCast d),mul_assoc]
      exact int_mul (int_nat e) (h i (TreeN.le_of_lt_succ lt))

theorem shifted (z t : Q) (ht : Integral t) (n : TreeN) (hz : C z n = 𝟘) (a : Q)
    (h : ∀ i, TreeN.PathLE i n → Integral (a * C z i)) (i : TreeN) (hi : TreeN.PathLE i n) :
    Integral (a * (z + t) * C z i) := by
  rcases TreeN.eq_or_lt_of_le hi with eq | lt
  · rw [eq,hz,mul_zero]
    exact int_zero
  have hn := h (s i) (TreeN.succ_le_of_lt lt)
  have hc := h i hi
  have hk : Integral (a * (z * C z i)) := by
    cases i with
    | nil =>
      change Integral (a * (z * 𝟙 + -𝟘)) at hn
      rw [neg_zero,add_zero] at hn
      exact hn
    | cons c j =>
      cases c
      change Integral (a * (z * C z (s j) + -C z j)) at hn
      have hp := h j (TreeN.le_of_lt (TreeN.lt_of_succ_le hi))
      have ht := int_add hn hp
      rw [← left_distrib,add_assoc,neg_add_cancel,add_zero] at ht
      exact ht
  rw [mul_assoc,right_distrib,left_distrib,mul_comm t,← mul_assoc a (C z i)]
  exact int_add hk (int_mul hc ht)

private theorem scale_lt (a b c : Q) (ha : 𝟘 < a) (h : b < c) : a*b < a*c :=
  TOField.lt_of_le_of_ne (TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt ha)
    (TOField.le_of_lt h)) (fun e => TOField.ne_of_lt h
      (mul_left_cancel' (LocalStar.ne_zero_of_pos ha) e))

theorem no_zero (z t : Q) (ht : Integral t) (lo : 𝟘 < z + t) (hi : z + t < 𝟙) (n : TreeN) :
    C z n ≠ 𝟘 := by
  intro hz
  let Good := fun d : TreeN => TreeN.PathLT o d ∧
    ∀ i, TreeN.PathLE i n → Integral (natCast d * C z i)
  have bad : ∀ d, ¬ Good d := by
    apply omegaTreeN_strong_induction
    intro d ih hd
    have hu := shifted z t ht n hz (natCast d) hd.2
    have hd' : (𝟘 : Q) < natCast d := natCast_pos hd.1
    have hv := hu o (TreeN.zero_le n)
    change Integral (natCast d * (z + t) * 𝟙) at hv
    rw [mul_one] at hv
    obtain ⟨e,he,eq⟩ := asNat hv (TOField.mul_pos hd' lo)
    have hl := scale_lt _ _ _ hd' hi
    rw [mul_one,← eq] at hl
    have hed : TreeN.PathLT e d := by
      rcases TreeN.le_or_lt d e with h | h
      · exact False.elim (TOField.not_lt_of_le (natCast_le h) hl)
      · exact h
    apply ih e hed
    refine ⟨he,?_⟩
    rw [eq]
    exact hu
  obtain ⟨d,hd,h⟩ := clear (C z) n
  exact bad d ⟨hd,h⟩

theorem quarter (b : TreeN) :
    r249Lambda b (s b) TreeN.one < r242HalfQ*r242HalfQ := by
  have hp := r249C_iP_pos b
  have he := TOField.le_of_lt hp
  have hsq := TOField.mul_le_mul he (r249C_iP_le_half b) he (r249C_iP_le_half b)
  have hh : r249M b < r249P b := by
    change r249M b < 𝟙 + r249M b
    rw [add_comm]
    exact TOField.lt_add_of_pos_right TOField.zero_lt_one
  have hr := scale_lt _ _ _ hp hh
  have hq : (𝟘 : Q) < r249P b := natCast_pos (TreeN.zero_lt_succ _)
  rw [mul_comm _ (r249P b),mul_inv_cancel' (LocalStar.ne_zero_of_pos hq),
    mul_comm _ (r249M b)] at hr
  have hl := scale_lt _ _ _ (TOField.mul_pos hp hp) hr
  rw [mul_one] at hl
  rw [p3cy_adjacent_lambda_exact]
  exact TOField.lt_of_lt_of_le hl hsq

theorem coefficient_nonzero (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) :
    coeff (omegaRealTwo*slope (ofQ (r249Lambda b (s b) TreeN.one))) n ≠ 𝟘 := by
  let l := r249Lambda b (s b) TreeN.one
  let z := (l+l + -𝟙) + (l+l + -𝟙)
  have hs : ofQ z = omegaRealTwo*slope (ofQ l) := by
    unfold z slope
    rw [omegaRealTwo_mul_eq_add,omegaRealTwo_mul_eq_add,ofQ_add,ofQ_add,
      ofQ_add,ofQ_neg,ofQ_one]
  have hz : z + (𝟙+𝟙) = l+l+(l+l) := by
    rw [← add_assoc]
    unfold z
    rw [add_assoc _ (l+l + -𝟙) 𝟙,add_assoc (l+l) (-𝟙) 𝟙,neg_add_cancel,add_zero,
      add_comm (l+l + -𝟙),add_assoc (l+l) (l+l + -𝟙),add_assoc (l+l) (-𝟙) 𝟙,
      neg_add_cancel,add_zero]
  have ht : 𝟘 < l := (p3cy_adjacent_angle_strict b c).1
  have twice {x y : Q} (h : x < y) : x+x < y+y :=
    TOField.add_lt_add_of_lt_of_le h (TOField.le_of_lt h)
  have h1 := twice (twice ht)
  rw [zero_add,zero_add] at h1
  have h2 := twice (twice (quarter b))
  have hval : r242HalfQ*r242HalfQ+r242HalfQ*r242HalfQ+
      (r242HalfQ*r242HalfQ+r242HalfQ*r242HalfQ) ≤ 𝟙 := by
    have he : r242HalfQ+r242HalfQ = 𝟙 := (eps_succ_add (K := QStar) TreeN.zero).trans eps_zero
    rw [← right_distrib,he,one_mul,he]
    exact TOField.le_refl _
  have h3 := TOField.lt_of_lt_of_le h2 hval
  have aux : C z n ≠ 𝟘 := no_zero z (𝟙+𝟙) (int_add int_one int_one) (by rw [hz]; exact h1) (by rw [hz]; exact h3) n
  have hl : ofQ (C z n) = coeff (omegaRealTwo*slope (ofQ l)) n := by
    rw [← hs]
    exact congrArg Prod.snd (lift_pair z n)
  intro h
  exact aux (ofQ_injective ((hl.trans h).trans ofQ_zero.symm))

theorem all_positive_strides (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b))
    (n : TreeN) :
    let a := r249Base p b
    let d := r249Deep p b (s b) [c]
    let P := omegaHaarCompletion_reminimize p a
    let H := OmegaHaarNamedEnergyCompletion p
    ¬ ∃ L : H → H, ∀ x, P (omegaHaarCompletion_responseIterate p a d (s n) x) = L (P x) :=
  adjacent_stride p b c n (coefficient_nonzero b c n)

end LocalStar.Rootless.ExactStride
