import Phase3_0056.ShellCoefficients
set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem p3bf_double_reorder_cert : polyCheck ((PE.var TreeN.zero) * ((((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ TreeN.zero))) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) (((PE.var TreeN.zero) * (PE.var (TreeN.succ TreeN.zero))) * (((PE.var (TreeN.succ TreeN.zero)) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem p3bf_double_reorder (a h m iq ir : QStar) : (a * (((h * h) * (m * iq)) * (ir * ir))) = ((a * h) * ((h * (m * iq)) * (ir * ir))) :=
  polyCheck_sound (ρ := lookup [a,h,m,iq,ir]) p3bf_double_reorder_cert

private theorem p3bf_telescope_reorder_cert : polyCheck ((((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) + (-((PE.var TreeN.zero) * (PE.var (TreeN.succ TreeN.zero))))) + ((PE.var TreeN.zero) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) (((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) + (-((PE.var TreeN.zero) * ((PE.var (TreeN.succ TreeN.zero)) + (-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem p3bf_telescope_reorder (h iq ir : QStar) : (((ir * ir) + (-(h * iq))) + (h * ir)) = ((ir * ir) + (-(h * (iq + (-ir))))) :=
  polyCheck_sound (ρ := lookup [h,iq,ir]) p3bf_telescope_reorder_cert

private theorem p3bf_telescope_finish_cert : polyCheck (((PE.var TreeN.zero) * (PE.one + (-(PE.var (TreeN.succ TreeN.zero))))) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) ((((PE.var TreeN.zero) + (PE.var TreeN.zero)) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) + (-((PE.var TreeN.zero) * ((PE.one + (PE.var (TreeN.succ TreeN.zero))) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem p3bf_telescope_finish (h iq ir : QStar) : ((h * (𝟙 + (-iq))) * (ir * ir)) = (((h + h) * (ir * ir)) + (-(h * ((𝟙 + iq) * (ir * ir))))) :=
  polyCheck_sound (ρ := lookup [h,iq,ir]) p3bf_telescope_finish_cert

private theorem p3bf_bound_reorder_cert : polyCheck (((PE.var TreeN.zero) * ((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) (((PE.var TreeN.zero) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) * ((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
private theorem p3bf_bound_reorder (h m iq ir : QStar) : ((h * (m * iq)) * (ir * ir)) = ((h * (iq * ir)) * (m * ir)) :=
  polyCheck_sound (ρ := lookup [h,m,iq,ir]) p3bf_bound_reorder_cert

private theorem p3bf_partial_reorder_cert : polyCheck (((((PE.var TreeN.zero) + (-(PE.var (TreeN.succ TreeN.zero)))) + (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) (((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) + (((PE.var TreeN.zero) + (-(PE.var (TreeN.succ TreeN.zero)))) + (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel
private theorem p3bf_partial_reorder (a b c d e : TreeR QStar) : ((((a + (-b)) + c) + d) + e) = ((d + e) + ((a + (-b)) + c)) :=
  polyCheck_sound (ρ := lookup [a,b,c,d,e]) p3bf_partial_reorder_cert

private theorem p3bf_partial_cancel_cert : polyCheck (((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) + (PE.var (TreeN.succ TreeN.zero))) + (((PE.var TreeN.zero) + (-(PE.var (TreeN.succ TreeN.zero)))) + (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) (((PE.var TreeN.zero) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) + (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem p3bf_partial_cancel (a b c d : TreeR QStar) : ((d + b) + ((a + (-b)) + c)) = ((a + d) + c) :=
  polyCheck_sound (ρ := lookup [a,b,c,d]) p3bf_partial_cancel_cert

def p3bfHalfRecip (d : TreeN) : QStar := eps (K := QStar) TreeN.one * inv (r249P d)

def p3bfInvSq (d : TreeN) : QStar := inv (r249P (TreeN.succ d)) * inv (r249P (TreeN.succ d))

private theorem p3bf_two_half_q : ((𝟙+𝟙) : QStar) * eps TreeN.one = 𝟙 := by
  rw [right_distrib,one_mul,show eps (K := QStar) TreeN.one + eps TreeN.one = eps TreeN.zero from eps_succ_add TreeN.zero,eps_zero]

theorem p3bf_double_shell_square (d : TreeN) :
    ((𝟙+𝟙) : QStar) * p3bfShellSquare d = p3bfInvSq d + -p3bfHalfRecip d + p3bfHalfRecip (TreeN.succ d) := by
  let h : QStar := eps TreeN.one
  let m := r249M d
  let q := r249P d
  let r := r249P (TreeN.succ d)
  have hq : q ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) (TreeN.succ d)
  have hr : r ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) (TreeN.succ (TreeN.succ d))
  have hg := p3bb_inv_consecutive q r hq hr rfl
  have hmi : m * inv q = 𝟙 + -inv q := by
    have he : inv q + m*inv q = 𝟙 := by
      calc
        _ = (𝟙+m)*inv q := by rw [right_distrib,one_mul]
        _ = q*inv q := rfl
        _ = _ := mul_inv_cancel' hq
    apply CRing.add_left_cancel (a := inv q)
    rw [he,add_left_comm,add_neg_cancel,add_zero]
  have hprod : inv q * r = 𝟙 + inv q := by
    change inv q * (𝟙+q) = 𝟙 + inv q
    rw [left_distrib,mul_one,inv_mul_cancel' hq,add_comm]
  have hqr : (𝟙+inv q)*inv r = inv q := by
    rw [← hprod,mul_assoc,mul_inv_cancel' hr,mul_one]
  have hqr2 : inv q * inv r = (𝟙+inv q)*(inv r*inv r) := by
    rw [← mul_assoc,hqr]
  have hhalf : h+h=𝟙 := (eps_succ_add (K := QStar) TreeN.zero).trans eps_zero
  change ((𝟙+𝟙) : QStar) * ((h*h)*(m*inv q)*(inv r*inv r)) = (inv r*inv r + -(h*inv q))+h*inv r
  rw [p3bf_double_reorder,p3bf_two_half_q,one_mul,hmi]
  calc
    _ = (h+h)*(inv r*inv r) + -(h*((𝟙+inv q)*(inv r*inv r))) := p3bf_telescope_finish h (inv q) (inv r)
    _ = inv r*inv r + -(h*(inv q*inv r)) := by rw [hhalf,one_mul,← hqr2]
    _ = inv r*inv r + -(h*(inv q + -inv r)) := by rw [hg]
    _ = _ := (p3bf_telescope_reorder h (inv q) (inv r)).symm

theorem p3bf_half_recip_nonneg (d : TreeN) : 𝟘 ≤ p3bfHalfRecip d :=
  TOField.mul_nonneg (eps_nonneg _) (TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ (TreeN.succ d)))))

theorem p3bf_double_shell_nonneg (d : TreeN) : (𝟘 : QStar) ≤ ((𝟙+𝟙) : QStar)*p3bfShellSquare d := by
  have hm : (𝟘 : QStar) ≤ r249M d := TOField.le_of_lt (TOField.natCast_pos (TreeN.zero_lt_succ d))
  have hq : (𝟘 : QStar) ≤ inv (r249P d) := TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ (TreeN.succ d))))
  have hr : (𝟘 : QStar) ≤ inv (r249P (TreeN.succ d)) := TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ (TreeN.succ (TreeN.succ d)))))
  unfold p3bfShellSquare
  rw [p3bf_double_reorder,p3bf_two_half_q,one_mul]
  exact TOField.mul_nonneg (TOField.mul_nonneg (eps_nonneg _) (TOField.mul_nonneg hm hq)) (TOField.mul_nonneg hr hr)

theorem p3bf_double_shell_bound (d : TreeN) :
    ((𝟙+𝟙) : QStar)*p3bfShellSquare d ≤ p3bfHalfRecip d + -p3bfHalfRecip (TreeN.succ d) := by
  let h : QStar := eps TreeN.one
  let m := r249M d
  let q := r249P d
  let r := r249P (TreeN.succ d)
  have hq : (𝟘 : QStar) < q := TOField.natCast_pos (TreeN.zero_lt_succ (TreeN.succ d))
  have hr : (𝟘 : QStar) < r := TOField.natCast_pos (TreeN.zero_lt_succ (TreeN.succ (TreeN.succ d)))
  have hmr : m ≤ r := TOField.natCast_le (TreeN.le_trans (TreeN.le_succ (TreeN.succ d)) (TreeN.le_succ (TreeN.succ (TreeN.succ d))))
  have hmri := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos hr)) hmr
  rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hr)] at hmri
  have hh := TOField.mul_le_mul_of_nonneg_left (TOField.mul_nonneg (eps_nonneg (K := QStar) TreeN.one)
    (TOField.mul_nonneg (TOField.le_of_lt (TOField.inv_pos hq)) (TOField.le_of_lt (TOField.inv_pos hr)))) hmri
  rw [mul_one] at hh
  change ((𝟙+𝟙) : QStar)*((h*h)*(m*inv q)*(inv r*inv r)) ≤ h*inv q + -(h*inv r)
  rw [p3bf_double_reorder,p3bf_two_half_q,one_mul,p3bf_bound_reorder,← mul_neg,← left_distrib,
    p3bb_inv_consecutive q r (LocalStar.ne_zero_of_pos hq) (LocalStar.ne_zero_of_pos hr) rfl]
  exact hh

def p3bfKappaPartial (b n : TreeN) : TreeR QStar :=
  SComplex.sumRL (p3gPrefix n) (fun i => TreeR.ofQ (((𝟙+𝟙) : QStar)*p3bfShellSquare (b+i)))

def p3bfInvSquarePartial (b n : TreeN) : TreeR QStar :=
  SComplex.sumRL (p3gPrefix n) (fun i => TreeR.ofQ (p3bfInvSq (b+i)))

theorem p3bf_partial_formula (b n : TreeN) :
    p3bfKappaPartial b n + TreeR.ofQ (p3bfHalfRecip b) =
      p3bfInvSquarePartial b n + TreeR.ofQ (p3bfHalfRecip (b+n)) := by
  induction n with
  | nil =>
    change (𝟘 : TreeR QStar) + TreeR.ofQ (p3bfHalfRecip b) = 𝟘 + TreeR.ofQ (p3bfHalfRecip (b+TreeN.zero))
    rw [TreeN.add_zero]
  | cons u n ih =>
    cases u
    change (TreeR.ofQ (((𝟙+𝟙) : QStar)*p3bfShellSquare (b+n)) + p3bfKappaPartial b n) + TreeR.ofQ (p3bfHalfRecip b) =
      (TreeR.ofQ (p3bfInvSq (b+n)) + p3bfInvSquarePartial b n) + TreeR.ofQ (p3bfHalfRecip (b+TreeN.succ n))
    rw [TreeN.add_succ,p3bf_double_shell_square,TreeR.ofQ_add,TreeR.ofQ_add,TreeR.ofQ_neg,
      p3bf_partial_reorder,ih,p3bf_partial_cancel]

theorem p3bf_partial_step (b n : TreeN) :
    p3bfKappaPartial b n ≤ p3bfKappaPartial b (TreeN.succ n) ∧
      p3bfKappaPartial b (TreeN.succ n) + TreeR.ofQ (p3bfHalfRecip (b+TreeN.succ n)) ≤
        p3bfKappaPartial b n + TreeR.ofQ (p3bfHalfRecip (b+n)) := by
  let a := TreeR.ofQ (((𝟙+𝟙) : QStar)*p3bfShellSquare (b+n))
  let H := fun d => TreeR.ofQ (p3bfHalfRecip d)
  have hpos : (𝟘 : TreeR QStar) ≤ a := TreeR.ofQ_le_ofQ (p3bf_double_shell_nonneg (b+n))
  have hbound : a ≤ H (b+n) + -H (TreeN.succ (b+n)) := by
    have he := TreeR.ofQ_le_ofQ (p3bf_double_shell_bound (b+n))
    rw [TreeR.ofQ_add,TreeR.ofQ_neg] at he
    exact he
  constructor
  · change p3bfKappaPartial b n ≤ a + p3bfKappaPartial b n
    have hh := TreeR.add_le_add_right (p3bfKappaPartial b n) hpos
    rw [zero_add] at hh
    exact hh
  · change (a+p3bfKappaPartial b n)+H (b+TreeN.succ n) ≤ _
    rw [TreeN.add_succ,add_comm a,add_assoc]
    apply TreeR.add_le_add_left
    have hh := TreeR.add_le_add_right (H (TreeN.succ (b+n))) hbound
    rw [add_assoc,neg_add_cancel,add_zero] at hh
    exact hh

theorem p3bf_partial_tail (b n m : TreeN) (hm : TreeN.PathLE n m) :
    p3bfKappaPartial b n ≤ p3bfKappaPartial b m ∧
      p3bfKappaPartial b m + TreeR.ofQ (p3bfHalfRecip (b+m)) ≤ p3bfKappaPartial b n + TreeR.ofQ (p3bfHalfRecip (b+n)) := by
  obtain ⟨j,rfl⟩ := TreeN.exists_of_le hm
  have hacc : ∀ j : TreeN,
      p3bfKappaPartial b n ≤ p3bfKappaPartial b (n+j) ∧
      p3bfKappaPartial b (n+j) + TreeR.ofQ (p3bfHalfRecip (b+(n+j))) ≤ p3bfKappaPartial b n + TreeR.ofQ (p3bfHalfRecip (b+n)) := by
    intro j
    induction j with
    | nil =>
      rw [show ([] : TreeN) = TreeN.zero from rfl,TreeN.add_zero]
      exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
    | cons u j ih =>
      cases u
      change p3bfKappaPartial b n ≤ p3bfKappaPartial b (n+TreeN.succ j) ∧
        p3bfKappaPartial b (n+TreeN.succ j) + TreeR.ofQ (p3bfHalfRecip (b+(n+TreeN.succ j))) ≤ _
      rw [TreeN.add_succ n j]
      exact ⟨TreeR.le_trans ih.1 (p3bf_partial_step b (n+j)).1,TreeR.le_trans (p3bf_partial_step b (n+j)).2 ih.2⟩
  exact hacc j

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bfHalfRecip
#print axioms LocalStar.Rootless.p3bfInvSq
#print axioms LocalStar.Rootless.p3bf_double_shell_square
#print axioms LocalStar.Rootless.p3bf_half_recip_nonneg
#print axioms LocalStar.Rootless.p3bf_double_shell_nonneg
#print axioms LocalStar.Rootless.p3bf_double_shell_bound
#print axioms LocalStar.Rootless.p3bfKappaPartial
#print axioms LocalStar.Rootless.p3bfInvSquarePartial
#print axioms LocalStar.Rootless.p3bf_partial_formula
#print axioms LocalStar.Rootless.p3bf_partial_step
#print axioms LocalStar.Rootless.p3bf_partial_tail
