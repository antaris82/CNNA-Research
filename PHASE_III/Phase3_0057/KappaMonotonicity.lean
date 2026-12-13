import Phase3_0056.ShellLimit

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3bg_shell_term_pos (d : TreeN) :
    (𝟘 : QStar) < ((𝟙+𝟙) : QStar)*p3bfShellSquare d := by
  have h2 : (𝟘 : QStar) < 𝟙+𝟙 := by
    have hh := TOField.natCast_pos (K := QStar) (TreeN.zero_lt_succ TreeN.one)
    change (𝟘 : QStar) < 𝟙 + natCast TreeN.one at hh
    rw [TOField.natCast_one] at hh
    exact hh
  have hm : (𝟘 : QStar) < r249M d := TOField.natCast_pos (TreeN.zero_lt_succ d)
  have hq : (𝟘 : QStar) < inv (r249P d) := TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ (TreeN.succ d)))
  have hr : (𝟘 : QStar) < inv (r249P (TreeN.succ d)) := TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ (TreeN.succ (TreeN.succ d))))
  unfold p3bfShellSquare
  exact TOField.mul_pos h2 (TOField.mul_pos (TOField.mul_pos (TOField.mul_pos (eps_pos _) (eps_pos _)) (TOField.mul_pos hm hq)) (TOField.mul_pos hr hr))

theorem p3bg_partial_shift (b n : TreeN) :
    p3bfKappaPartial b (TreeN.succ n) =
      TreeR.ofQ (((𝟙+𝟙) : QStar)*p3bfShellSquare b) + p3bfKappaPartial (TreeN.succ b) n := by
  induction n with
  | nil =>
    change TreeR.ofQ (((𝟙+𝟙) : QStar)*p3bfShellSquare (b+TreeN.zero)) + 𝟘 =
      TreeR.ofQ (((𝟙+𝟙) : QStar)*p3bfShellSquare b) + 𝟘
    rw [TreeN.add_zero]
  | cons u n ih =>
    cases u
    change TreeR.ofQ (((𝟙+𝟙) : QStar)*p3bfShellSquare (b+TreeN.succ n)) + p3bfKappaPartial b (TreeN.succ n) =
      TreeR.ofQ (((𝟙+𝟙) : QStar)*p3bfShellSquare b) +
        (TreeR.ofQ (((𝟙+𝟙) : QStar)*p3bfShellSquare (TreeN.succ b+n)) + p3bfKappaPartial (TreeN.succ b) n)
    rw [TreeN.add_succ,TreeN.succ_add,ih,add_left_comm]

theorem p3bg_kappa_step (o o' : OmegaNode TreeN.zero) (b : TreeN)
    (x c : Child (r248Arity b)) (ρ : R248Word b)
    (x' c' : Child (r248Arity (TreeN.succ b))) (ρ' : R248Word (TreeN.succ b)) :
    p3bfKappa o b x ρ c = TreeR.ofQ (((𝟙+𝟙) : QStar)*p3bfShellSquare b) +
      p3bfKappa o' (TreeN.succ b) x' ρ' c' := by
  have h : TreeR.ConvergesTo (fun n => p3bfKappaPartial b (TreeN.succ n)) (p3bfKappa o b x ρ c) := by
    intro k
    obtain ⟨N,hN⟩ := p3bf_kappa_converges o b x ρ c k
    exact ⟨N,fun n hn => hN (TreeN.succ n) (TreeN.le_trans hn (TreeN.le_succ n))⟩
  have h' := TreeR.converges_add
    (omegaRealConverges_constant (TreeR.ofQ (((𝟙+𝟙) : QStar)*p3bfShellSquare b)))
    (p3bf_kappa_converges o' (TreeN.succ b) x' ρ' c')
  have he : (fun n => TreeR.ofQ (((𝟙+𝟙) : QStar)*p3bfShellSquare b) + p3bfKappaPartial (TreeN.succ b) n) =
      (fun n => p3bfKappaPartial b (TreeN.succ n)) := funext (fun n => (p3bg_partial_shift b n).symm)
  rw [he] at h'
  exact TreeR.limit_unique h h'

theorem p3bg_kappa_succ_lt (o o' : OmegaNode TreeN.zero) (b : TreeN)
    (x c : Child (r248Arity b)) (ρ : R248Word b)
    (x' c' : Child (r248Arity (TreeN.succ b))) (ρ' : R248Word (TreeN.succ b)) :
    p3bfKappa o' (TreeN.succ b) x' ρ' c' < p3bfKappa o b x ρ c := by
  have hp := TreeR.ofQ_lt_ofQ (p3bg_shell_term_pos b)
  rw [TreeR.ofQ_zero] at hp
  rw [p3bg_kappa_step o o' b x c ρ x' c' ρ']
  have h := TreeR.add_lt_add_right (p3bfKappa o' (TreeN.succ b) x' ρ' c') hp
  rw [zero_add] at h
  exact h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bg_shell_term_pos
#print axioms LocalStar.Rootless.p3bg_partial_shift
#print axioms LocalStar.Rootless.p3bg_kappa_step
#print axioms LocalStar.Rootless.p3bg_kappa_succ_lt
