import TreeAnalysis.CompletenessStrength

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

section
variable {K : Type} [TOField K]

def p3afBisectLeft (f : K → Bool) : TreeN → K
  | [] => 𝟘
  | _ :: n =>
    let l := p3afBisectLeft f n
    let m := l + eps (TreeN.succ n)
    if f l = f m then m else l

def p3afBisectRight (f : K → Bool) (n : TreeN) : K := p3afBisectLeft f n + eps n

theorem p3af_bisect_left_zero (f : K → Bool) : p3afBisectLeft f TreeN.zero = 𝟘 := rfl

theorem p3af_bisect_right_zero (f : K → Bool) : p3afBisectRight f TreeN.zero = 𝟙 := by
  unfold p3afBisectRight
  rw [p3af_bisect_left_zero,TOField.eps_zero,zero_add]

theorem p3af_bisect_left_step (f : K → Bool) (n : TreeN) :
    p3afBisectLeft f (TreeN.succ n) =
      if f (p3afBisectLeft f n) = f (p3afBisectLeft f n + eps (TreeN.succ n))
      then p3afBisectLeft f n + eps (TreeN.succ n) else p3afBisectLeft f n := rfl

theorem p3af_bisect_right_step (f : K → Bool) (n : TreeN) :
    p3afBisectRight f (TreeN.succ n) =
      if f (p3afBisectLeft f n) = f (p3afBisectLeft f n + eps (TreeN.succ n))
      then p3afBisectRight f n else p3afBisectLeft f n + eps (TreeN.succ n) := by
  unfold p3afBisectRight
  rw [p3af_bisect_left_step]
  by_cases h : f (p3afBisectLeft f n) = f (p3afBisectLeft f n + eps (TreeN.succ n))
  · rw [ite_eq_left h,ite_eq_left h,add_assoc,TOField.eps_succ_add]
  · rw [ite_eq_right h,ite_eq_right h]

theorem p3af_bisect_order (f : K → Bool) (n : TreeN) :
    p3afBisectLeft f n ≤ p3afBisectRight f n :=
  TOField.le_add_of_nonneg_right (eps_nonneg n)

theorem p3af_bisect_nested_step (f : K → Bool) (n : TreeN) :
    p3afBisectLeft f n ≤ p3afBisectLeft f (TreeN.succ n) ∧
    p3afBisectRight f (TreeN.succ n) ≤ p3afBisectRight f n := by
  rw [p3af_bisect_left_step,p3af_bisect_right_step]
  by_cases h : f (p3afBisectLeft f n) = f (p3afBisectLeft f n + eps (TreeN.succ n))
  · rw [ite_eq_left h,ite_eq_left h]
    exact ⟨TOField.le_add_of_nonneg_right (eps_nonneg _),TOField.le_refl _⟩
  · rw [ite_eq_right h,ite_eq_right h]
    exact ⟨TOField.le_refl _,TOField.add_le_add_left _ (eps_succ_le n)⟩

theorem p3af_bisect_nested (f : K → Bool) {k n : TreeN} (h : TreeN.PathLE k n) :
    p3afBisectLeft f k ≤ p3afBisectLeft f n ∧ p3afBisectRight f n ≤ p3afBisectRight f k := by
  obtain ⟨j,hj⟩ := TreeN.exists_of_le h
  rw [hj]
  clear h hj
  induction j with
  | nil =>
    rw [show k + [] = k from TreeN.add_zero k]
    exact ⟨TOField.le_refl _,TOField.le_refl _⟩
  | cons c j ih =>
    have he : k + c :: j = TreeN.succ (k+j) := by rw [UnaryPath.cons_eq_extend,TreeN.add_succ]
    rw [he]
    have hs := p3af_bisect_nested_step f (k+j)
    exact ⟨TOField.le_trans ih.1 hs.1,TOField.le_trans hs.2 ih.2⟩

theorem p3af_bisect_unit (f : K → Bool) (n : TreeN) :
    (𝟘 ≤ p3afBisectLeft f n ∧ p3afBisectLeft f n ≤ 𝟙) ∧
    (𝟘 ≤ p3afBisectRight f n ∧ p3afBisectRight f n ≤ 𝟙) := by
  have h := p3af_bisect_nested f (TreeN.zero_le n)
  rw [p3af_bisect_left_zero,p3af_bisect_right_zero] at h
  have ho := p3af_bisect_order f n
  exact ⟨⟨h.1,TOField.le_trans ho h.2⟩,⟨TOField.le_trans h.1 ho,h.2⟩⟩

theorem p3af_bisect_bits (f : K → Bool) (h : f 𝟘 ≠ f 𝟙) (n : TreeN) :
    f (p3afBisectLeft f n) ≠ f (p3afBisectRight f n) := by
  induction n with
  | nil =>
    change f (p3afBisectLeft f TreeN.zero) ≠ f (p3afBisectRight f TreeN.zero)
    rw [p3af_bisect_left_zero,p3af_bisect_right_zero]
    exact h
  | cons c n ih =>
    cases c
    change f (p3afBisectLeft f (TreeN.succ n)) ≠ f (p3afBisectRight f (TreeN.succ n))
    rw [p3af_bisect_left_step,p3af_bisect_right_step]
    by_cases he : f (p3afBisectLeft f n) = f (p3afBisectLeft f n + eps (TreeN.succ n))
    · rw [ite_eq_left he,ite_eq_left he]
      exact fun hz => ih (he.trans hz)
    · rw [ite_eq_right he,ite_eq_right he]
      exact he

theorem p3af_bisect_modulus (f : K → Bool) : IsModulus (p3afBisectLeft f) (fun k => k) := by
  intro k m n hm hn
  have hm' := p3af_bisect_nested f hm
  have hn' := p3af_bisect_nested f hn
  have h1 := TOField.le_trans (p3af_bisect_order f m) hm'.2
  have h2 := TOField.le_trans (p3af_bisect_order f n) hn'.2
  have ha : p3afBisectLeft f m ≤ p3afBisectLeft f n + eps k :=
    TOField.le_trans h1 (TOField.add_le_add_right (eps k) hn'.1)
  have hb : p3afBisectLeft f n ≤ p3afBisectLeft f m + eps k :=
    TOField.le_trans h2 (TOField.add_le_add_right (eps k) hm'.1)
  apply TOField.abs_le_of
  · have hh := TOField.add_le_add_right (-eps k) hb
    rw [add_assoc,add_neg_cancel,add_zero] at hh
    have hz := TOField.add_le_add_right (-p3afBisectLeft f n) hh
    rw [add_right_comm,add_neg_cancel,zero_add] at hz
    exact hz
  · have hh := TOField.add_le_add_right (-p3afBisectLeft f n) ha
    rw [add_right_comm,add_neg_cancel,zero_add] at hh
    exact hh

def p3afBisectName (f : K → Bool) : CSeq K := ⟨p3afBisectLeft f,fun k => k,p3af_bisect_modulus f⟩

def p3afBisectLimit (f : K → Bool) : TreeR K := mkR (p3afBisectName f)

theorem p3af_bisect_left_close (f : K → Bool) {k n : TreeN} (h : TreeN.PathLE k n) :
    RClose (ofQ (p3afBisectLeft f n)) (p3afBisectLimit f) (eps k) :=
  TreeR.mkR_close_seq (p3afBisectName f) h

theorem p3af_bisect_limit_unit (f : K → Bool) :
    𝟘 ≤ p3afBisectLimit f ∧ p3afBisectLimit f ≤ 𝟙 := by
  constructor
  · apply TreeR.le_of_forall_le_add_eps
    intro k
    exact TreeR.le_trans (TreeR.ofQ_le_ofQ (p3af_bisect_unit f k).1.1)
      (p3af_bisect_left_close f (TreeN.le_refl k)).1
  · apply TreeR.le_of_forall_le_add_eps
    intro k
    exact TreeR.le_trans (p3af_bisect_left_close f (TreeN.le_refl k)).2
      (TreeR.add_le_add_right (ofQ (eps k)) (TreeR.ofQ_le_ofQ (p3af_bisect_unit f k).1.2))

theorem p3af_bisect_width_close (f : K → Bool) (n : TreeN) :
    RClose (ofQ (p3afBisectRight f n)) (ofQ (p3afBisectLeft f n)) (eps n) := by
  constructor
  · rw [p3afBisectRight,TreeR.ofQ_add]
    exact TreeR.le_refl _
  · exact TreeR.le_trans (TreeR.ofQ_le_ofQ (p3af_bisect_order f n))
      (TreeR.rclose_self _ _ (eps_nonneg n)).1

theorem p3af_bisect_right_close (f : K → Bool) (k : TreeN) :
    RClose (ofQ (p3afBisectRight f (TreeN.succ k))) (p3afBisectLimit f) (eps k) := by
  have h := TreeR.rclose_trans (p3af_bisect_width_close f (TreeN.succ k))
    (p3af_bisect_left_close f (TreeN.le_refl (TreeN.succ k)))
  rw [eps_succ_add] at h
  exact h

theorem p3af_rational_bits_rigid (f : K → Bool)
    (h : ∀ z : TreeR K, 𝟘 ≤ z → z ≤ 𝟙 → ∃ k : TreeN, ∃ c : Bool,
      ∀ q : K, 𝟘 ≤ q → q ≤ 𝟙 → RClose z (ofQ q) (eps k) → f q = c) : f 𝟘 = f 𝟙 := by
  by_cases he : f 𝟘 = f 𝟙
  · exact he
  · let z := p3afBisectLimit f
    have hz := p3af_bisect_limit_unit f
    obtain ⟨k,c,hc⟩ := h z hz.1 hz.2
    let n := TreeN.succ k
    have hu := p3af_bisect_unit f n
    have hl := hc (p3afBisectLeft f n) hu.1.1 hu.1.2
      (TreeR.rclose_symm (p3af_bisect_left_close f (TreeN.le_succ k)))
    have hr := hc (p3afBisectRight f n) hu.2.1 hu.2.2
      (TreeR.rclose_symm (p3af_bisect_right_close f k))
    exact False.elim (p3af_bisect_bits f he n (hl.trans hr.symm))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3afBisectLeft
#print axioms LocalStar.Rootless.p3afBisectRight
#print axioms LocalStar.Rootless.p3af_bisect_left_zero
#print axioms LocalStar.Rootless.p3af_bisect_right_zero
#print axioms LocalStar.Rootless.p3af_bisect_left_step
#print axioms LocalStar.Rootless.p3af_bisect_right_step
#print axioms LocalStar.Rootless.p3af_bisect_order
#print axioms LocalStar.Rootless.p3af_bisect_nested_step
#print axioms LocalStar.Rootless.p3af_bisect_nested
#print axioms LocalStar.Rootless.p3af_bisect_unit
#print axioms LocalStar.Rootless.p3af_bisect_bits
#print axioms LocalStar.Rootless.p3af_bisect_modulus
#print axioms LocalStar.Rootless.p3afBisectName
#print axioms LocalStar.Rootless.p3afBisectLimit
#print axioms LocalStar.Rootless.p3af_bisect_left_close
#print axioms LocalStar.Rootless.p3af_bisect_limit_unit
#print axioms LocalStar.Rootless.p3af_bisect_width_close
#print axioms LocalStar.Rootless.p3af_bisect_right_close
#print axioms LocalStar.Rootless.p3af_rational_bits_rigid
