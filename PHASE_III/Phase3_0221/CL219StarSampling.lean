import Phase3_0219.CL217ExactStride
import Phase3_0221.CL219StarResonance

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.StarSampling

open StrideGrid StarCompression VisibleStride ExactStride

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar

def four (x : Q) : Q := x+x+(x+x)

theorem nonzero (x : Q) (hx : 𝟘 < x) (hb : x+x < 𝟙) (hne : four x ≠ 𝟙)
    (n : TreeN) : coeff (omegaRealTwo*slope (ofQ x)) n ≠ 𝟘 := by
  let z := (x+x + -𝟙) + (x+x + -𝟙)
  have hs : ofQ z = omegaRealTwo*slope (ofQ x) := by
    unfold z slope
    rw [omegaRealTwo_mul_eq_add,omegaRealTwo_mul_eq_add,ofQ_add,ofQ_add,
      ofQ_add,ofQ_neg,ofQ_one]
  have h1 : z + 𝟙 = four x + -𝟙 := by
    unfold z four
    rw [add_assoc _ (x+x + -𝟙) 𝟙,add_assoc (x+x) (-𝟙) 𝟙,neg_add_cancel,add_zero,
      add_comm (x+x + -𝟙),← add_assoc]
  have h2 : z + (𝟙+𝟙) = four x := by
    rw [← add_assoc,h1,add_assoc,neg_add_cancel,add_zero]
  have twice {a b : Q} (h : a < b) : a+a < b+b :=
    TOField.add_lt_add_of_lt_of_le h (TOField.le_of_lt h)
  have hc : C z n ≠ 𝟘 := by
    rcases TOField.le_or_lt 𝟙 (four x) with h | h
    · have hlt := TOField.lt_of_le_of_ne h (fun e => hne e.symm)
      have lo := TOField.add_lt_add_right (-𝟙) hlt
      have hi := TOField.add_lt_add_right (-𝟙) (twice hb)
      rw [add_neg_cancel] at lo
      rw [add_sub_cancel_right] at hi
      apply no_zero z 𝟙 int_one
      · rw [h1]
        exact lo
      · rw [h1]
        exact hi
    · have lo := twice (twice hx)
      rw [zero_add,zero_add] at lo
      apply no_zero z (𝟙+𝟙) (int_add int_one int_one)
      · rw [h2]
        exact lo
      · rw [h2]
        exact h
  have hl : ofQ (C z n) = coeff (omegaRealTwo*slope (ofQ x)) n := by
    rw [← hs]
    exact congrArg Prod.snd (lift_pair z n)
  intro h
  exact hc (ofQ_injective ((hl.trans h).trans ofQ_zero.symm))

theorem all_nonresonant (p : OmegaNode o) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hne : four (gain k m) ≠ 𝟙) (n : TreeN) :
    let P := omegaHaarCompletion_reminimize p (r249Base p k)
    let H := OmegaHaarNamedEnergyCompletion p
    ¬ ∃ L : H → H, ∀ x, P (StarStride.orbit p k m (s n) x) = L (P x) := by
  have hb := twice_lt_one k m hkm
  rw [right_distrib,one_mul] at hb
  exact StarStride.obstruction p k m hkm n (nonzero _ (gain_bound k m hkm).1 hb hne n)

theorem resonant_loss :
    coeff (ofQ (-𝟙 : Q)) TreeN.two = 𝟘 := by
  change coeff (ofQ (-𝟙 : Q)) (s (s o)) = 𝟘
  rw [coeff_next]
  change ofQ (-𝟙 : Q) * coeff (ofQ (-𝟙 : Q)) TreeN.one + -coeff (ofQ (-𝟙 : Q)) o = 𝟘
  rw [coeff_one,coeff_zero,ofQ_neg,ofQ_one,neg_mul_neg,one_mul,add_neg_cancel]

theorem three_period (n : TreeN) :
    coeff (-𝟙) (s (s (s n))) = coeff (-𝟙) n := by
  rw [coeff_next,coeff_next,neg_mul,one_mul,neg_mul,one_mul,neg_add,neg_neg,neg_neg,
      add_comm (coeff (-𝟙) (s n)),add_sub_cancel_right]

theorem zero_only (n : TreeN) (hc : coeff (-𝟙) n = 𝟘) :
    ∃ j, s n = (s TreeN.two) * j := by
  revert hc
  refine omegaTreeN_strong_induction (fun i => coeff (-𝟙) i = 𝟘 →
    ∃ j, s i = (s TreeN.two) * j) ?_ n
  intro i ih h
  cases i with
  | nil => exact False.elim (TreeR.zero_ne_one h.symm)
  | cons c i =>
    cases c
    cases i with
    | nil =>
      change coeff (-𝟙) TreeN.one = 𝟘 at h
      rw [coeff_one] at h
      have hh := congrArg Neg.neg h
      rw [neg_neg,neg_zero] at hh
      exact False.elim (TreeR.zero_ne_one hh.symm)
    | cons c i =>
      cases c
      cases i with
      | nil => exact ⟨TreeN.one,rfl⟩
      | cons c i =>
        cases c
        change coeff (-𝟙) (s (s (s i))) = 𝟘 at h
        rw [three_period] at h
        have hlt : TreeN.PathLT i (s (s (s i))) :=
          TreeN.lt_succ_of_le (TreeN.le_of_lt (TreeN.lt_succ_of_le
            (TreeN.le_of_lt (TreeN.lt_succ_self i))))
        obtain ⟨j,hj⟩ := ih i hlt h
        refine ⟨s j,?_⟩
        rw [TreeN.mul_succ,← hj]
        rfl

theorem required (p : OmegaNode o) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (n : TreeN) :
    let P := omegaHaarCompletion_reminimize p (r249Base p k)
    let H := OmegaHaarNamedEnergyCompletion p
    (∃ L : H → H, ∀ x, P (StarStride.orbit p k m (s n) x) = L (P x)) →
      four (gain k m) = 𝟙 ∧ ∃ j, s n = (s TreeN.two) * j := by
  intro P H he
  have hn : ¬ four (gain k m) ≠ 𝟙 :=
    fun h => all_nonresonant p k m hkm h n he
  have hq : four (gain k m) = 𝟙 :=
    TOField.le_antisymm (TOField.le_of_not_lt (fun h => hn (Ne.symm (TOField.ne_of_lt h))))
      (TOField.le_of_not_lt (fun h => hn (TOField.ne_of_lt h)))
  refine ⟨hq,zero_only n ?_⟩
  let x := gain k m
  have hz : (x+x + -𝟙) + (x+x + -𝟙) = -𝟙 := by
    rw [add_add_add_comm]
    change four (gain k m) + (-𝟙 + -𝟙) = -𝟙
    rw [hq,← add_assoc,add_neg_cancel,zero_add]
  have hr : omegaRealTwo*slope (ofQ x) = -𝟙 := by
    have hu := congrArg ofQ hz
    rw [ofQ_add,ofQ_add,ofQ_add,ofQ_neg,ofQ_one] at hu
    unfold slope
    rw [omegaRealTwo_mul_eq_add,omegaRealTwo_mul_eq_add]
    exact hu
  have hnot : ¬ coeff (-𝟙) n ≠ 𝟘 := by
    intro hne
    rw [← hr] at hne
    exact StarStride.obstruction p k m hkm n hne he
  have heq : ∀ i, coeff (-𝟙) i = 𝟘 ∨ coeff (-𝟙) i = 𝟙 ∨ coeff (-𝟙) i = -𝟙 := by
    apply omegaTreeN_strong_induction
    intro i ih
    cases i with
    | nil => exact Or.inr (Or.inl rfl)
    | cons c i =>
      cases c
      cases i with
      | nil => exact Or.inr (Or.inr (coeff_one (-𝟙)))
      | cons c i =>
        cases c
        cases i with
        | nil =>
          left
          have h := resonant_loss
          rw [ofQ_neg,ofQ_one] at h
          exact h
        | cons c i =>
          cases c
          have hlt : TreeN.PathLT i (s (s (s i))) :=
            TreeN.lt_succ_of_le (TreeN.le_of_lt (TreeN.lt_succ_of_le
              (TreeN.le_of_lt (TreeN.lt_succ_self i))))
          exact (three_period i).symm ▸ ih i hlt
  rcases heq n with h | h | h
  · exact h
  · exact False.elim (hnot fun e => TreeR.zero_ne_one (e.symm.trans h))
  · apply False.elim
    apply hnot
    intro e
    have hn' := congrArg Neg.neg (e.symm.trans h)
    rw [neg_zero,neg_neg] at hn'
    exact TreeR.zero_ne_one hn'

theorem classification (p : OmegaNode o) (k m : TreeN) (hkm : TreeN.PathLT k m)
    (n : TreeN) :
    let P := omegaHaarCompletion_reminimize p (r249Base p k)
    let H := OmegaHaarNamedEnergyCompletion p
    (∃ L : H → H, ∀ x, P (StarStride.orbit p k m (s n) x) = L (P x)) ↔
      four (gain k m) = 𝟙 ∧ ∃ j, s n = (s TreeN.two) * j := by
  intro P H
  constructor
  · exact required p k m hkm n
  · intro ⟨hq,j,hj⟩
    rw [hj]
    exact StarResonance.triples p k m hkm hq j

end LocalStar.Rootless.StarSampling

namespace LocalStar.Rootless.StarSampling

open PolyId StarCompression
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero

private theorem arity_clear (k m : TreeN) :
    r249M m * (r249P k * gain k m) = r249P m + -r249P k := by
    have hp : r249P k ≠ 𝟘 := TField.natCast_succ_ne_zero (s k)
    have hm : r249M m ≠ 𝟘 := TField.natCast_succ_ne_zero m
    unfold gain
    rw [← mul_assoc (r249P k),mul_inv_cancel' hp,one_mul,mul_left_comm,mul_inv_cancel' hm,mul_one]

private theorem finite_test (k m : TreeN) (eq : four (r249P m + -r249P k) = r249M m * r249P k) :
    four (gain k m) = 𝟙 := by
    apply mul_left_cancel' (TField.natCast_succ_ne_zero (K := QStar) (s k))
    change r249P k * four (gain k m) = r249P k * 𝟙
    apply mul_left_cancel' (TField.natCast_succ_ne_zero (K := QStar) m)
    change r249M m * (r249P k * four (gain k m)) = r249M m * (r249P k * 𝟙)
    have h := arity_clear k m
    unfold four
    simp only [left_distrib,h,mul_one]
    exact eq

def seven : TreeN := s (s (s (s (s TreeN.two))))

theorem binary_triple : four (gain o TreeN.one) = 𝟙 := by
    apply finite_test
    let a := PE.one + (PE.one + PE.zero)
    let b := PE.one + a
    let c := b + -a
    have hc : polyCheck (c+c+(c+c)) (a*a) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup []) hc

theorem ternary_nine : four (gain TreeN.one seven) = 𝟙 := by
    apply finite_test
    let a := PE.one + (PE.one + (PE.one + PE.zero))
    let g := PE.one + (PE.one + (PE.one + (PE.one + (PE.one + a))))
    let b := PE.one + g
    let c := b + -a
    have hc : polyCheck (c+c+(c+c)) (g*a) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup []) hc

private theorem arity_required (k m : TreeN) (eq : four (gain k m) = 𝟙) :
    four (r249P m + -r249P k) = r249M m * r249P k := by
    have h := arity_clear k m
    have he := congrArg (fun x => r249M m * (r249P k * x)) eq
    unfold four at he
    simp only [left_distrib,h,mul_one] at he
    exact he

theorem arity_affine (k m : TreeN) (eq : four (gain k m) = 𝟙) :
    (natCast (s (s TreeN.two)) + -r249P k) * r249P m = (r249P k + r249P k) + r249P k := by
    have h := arity_required k m eq
    rw [← r249_p_minus_one] at h
    let a := PE.var o
    let b := PE.var TreeN.one
    let c := b + -a
    let l := PE.one + (PE.one + (PE.one + (PE.one + PE.zero)))
    have hc : polyCheck ((l + -a)*b) (((c+c+(c+c)) + -((b + -PE.one)*a)) + ((a+a)+a)) = true := by decide +kernel
    have he : (natCast (s (s TreeN.two)) + -r249P k) * r249P m =
        (four (r249P m + -r249P k) + -((r249P m + -𝟙)*r249P k)) + ((r249P k+r249P k)+r249P k) :=
        polyCheck_sound (ρ := lookup [r249P k,r249P m]) hc
    rw [he,h,add_neg_cancel,zero_add]

private theorem arity_cases (k m : TreeN) (eq : four (gain k m) = 𝟙) :
    (k = o ∧ m = TreeN.one) ∨ (k = TreeN.one ∧ m = seven) := by
    have h := arity_affine k m eq
    have h₀ : (𝟘 : QStar) < r249P k := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have h₁ : (𝟘 : QStar) < r249P m := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have h₂ : TreeN.PathLT (r248Arity k) (s (s TreeN.two)) := by
        rcases TreeN.le_or_lt (s (s TreeN.two)) (r248Arity k) with hk | hk
        · have hh := TOField.add_le_add_right (-r249P k) (TOField.natCast_le (K := QStar) hk)
          change natCast (s (s TreeN.two)) + -r249P k ≤ r249P k + -r249P k at hh
          rw [add_neg_cancel] at hh
          have hg := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt h₁) hh
          rw [zero_mul,h] at hg
          have hp := TOField.lt_add_of_pos_right (x := r249P k) h₀
          exact False.elim (TOField.not_lt_of_le hg
            (TOField.lt_trans (TOField.lt_trans h₀ hp) (TOField.lt_add_of_pos_right h₀)))
        · exact hk
    have hi := TOField.natCast_lt (K := QStar) h₂
    have hj := TOField.add_lt_add_right (-r249P k) hi
    change r249P k + -r249P k < natCast (s (s TreeN.two)) + -r249P k at hj
    rw [add_neg_cancel] at hj
    have hu (b : TreeN) (hb : four (gain k b) = 𝟙) : m = b := by
        have hp := mul_left_cancel' (LocalStar.ne_zero_of_pos hj) (h.trans (arity_affine k b hb).symm)
        have he : s (s m) = s (s b) := TOField.natCast_injective hp
        exact (List.cons.inj (List.cons.inj he).2).2
    cases k with
    | nil => exact Or.inl ⟨rfl,hu _ binary_triple⟩
    | cons i k =>
      cases i
      cases k with
      | nil => exact Or.inr ⟨rfl,hu _ ternary_nine⟩
      | cons j k =>
        cases j
        have hk (a b : TreeN) (h : TreeN.PathLE a b) := TreeN.succ_le_of_lt (TreeN.lt_succ_of_le h)
        have hn : TreeN.PathLE (s (s TreeN.two)) (r248Arity (s (s k))) := hk _ _ (hk _ _ (hk _ _ (hk _ _ (TreeN.zero_le k))))
        exact False.elim (TOField.not_lt_of_le (TOField.natCast_le hn) hi)

theorem arity_iff (k m : TreeN) :
    four (gain k m) = 𝟙 ↔ (k = o ∧ m = TreeN.one) ∨ (k = TreeN.one ∧ m = seven) := by
    refine ⟨arity_cases k m,?_⟩
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact binary_triple
    · exact ternary_nine

end LocalStar.Rootless.StarSampling
