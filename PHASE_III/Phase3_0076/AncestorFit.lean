import Phase3_0076.MarkingVector
import LocalStar.WiredBase

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy LocalStar.Wired

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "U" => r163EdgeUnit p
local notation "sc" => omegaHaarCompletion_scale p
local notation "df" => omegaHaarCompletion_difference p
local notation "ad" => omegaHaarCompletion_add p

def p3bzAncestorEdge (v : OmegaNode TreeN.zero) (n : TreeN) : OmegaOrientedEdge TreeN.zero :=
  (omegaParentIter TreeN.zero v (TreeN.succ n),omegaIncoming TreeN.zero (omegaParentIter TreeN.zero v n))

def p3bzAncestorCoeff (q n : TreeN) : TreeR QStar :=
  TreeR.ofQ (pw (inv (natCast (TreeN.succ q))) n)

theorem p3bz_ancestor_coeff_step (q n : TreeN) :
    p3bzAncestorCoeff q (TreeN.succ n) * TreeR.ofQ (natCast (TreeN.succ q)) = p3bzAncestorCoeff q n := by
  unfold p3bzAncestorCoeff
  rw [← TreeR.ofQ_mul,pw_succ,mul_right_comm (inv (natCast (TreeN.succ q))),inv_mul_cancel' (natCast_succ_ne_zero (K := QStar) q),one_mul]

def p3bzAncestorFit (v : OmegaNode TreeN.zero) (q : TreeN) (cs : TreeN → List TreeN) : TreeN → H
  | [] => omegaHaarCompletion_zero p
  | _::n => ad (p3bzAncestorFit v q cs n)
      (sc (p3bzAncestorCoeff q (TreeN.succ n))
        (p3bzLocalFit p (p3bzAncestorEdge v n).1 (p3bzAncestorEdge v n).2 (cs n)))

theorem p3bz_ancestor_fit_vector (v : OmegaNode TreeN.zero) (q : TreeN) (cs : TreeN → List TreeN)
    (hc : ∀ n, countL (cs n) = TreeN.succ q) : ∀ n,
    p3bzAncestorFit p v q cs n = df (U (p3bzAncestorEdge v TreeN.zero))
      (sc (p3bzAncestorCoeff q n) (U (p3bzAncestorEdge v n))) := by
  intro n
  induction n with
  | nil =>
    apply omegaHaarCompletion_pair_ext p
    intro Y
    change E Y (omegaHaarCompletion_zero p) = E Y (df (U (p3bzAncestorEdge v TreeN.zero))
      (sc (TreeR.ofQ (𝟙 : QStar)) (U (p3bzAncestorEdge v TreeN.zero))))
    rw [TreeR.ofQ_one,omegaHaarCompletion_scale_one,omegaHaarCompletion_pair_zero_right,
      omegaHaarCompletion_pair_difference_right,add_neg_cancel]
  | cons z n ih =>
    cases z
    let A := U (p3bzAncestorEdge v TreeN.zero)
    let B := U (p3bzAncestorEdge v n)
    let D := U (p3bzAncestorEdge v (TreeN.succ n))
    let a := p3bzAncestorCoeff q n
    let t := p3bzAncestorCoeff q (TreeN.succ n)
    let Q : TreeR QStar := TreeR.ofQ (natCast (TreeN.succ q))
    have he := p3bz_local_fit_vector p (p3bzAncestorEdge v n).1 (p3bzAncestorEdge v n).2 (cs n)
    rw [hc n] at he
    change p3bzLocalFit p (p3bzAncestorEdge v n).1 (p3bzAncestorEdge v n).2 (cs n) = df (sc Q B) D at he
    change ad (p3bzAncestorFit p v q cs n) (sc t (p3bzLocalFit p (p3bzAncestorEdge v n).1 (p3bzAncestorEdge v n).2 (cs n))) = df A (sc t D)
    rw [ih,he]
    apply omegaHaarCompletion_pair_ext p
    intro Y
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_right]
    change (E Y A + -(a * E Y B)) + t * (Q * E Y B + -E Y D) = E Y A + -(t * E Y D)
    have ht : t*Q = a := p3bz_ancestor_coeff_step q n
    rw [left_distrib,mul_neg,← mul_assoc t Q,ht,add_assoc (E Y A),
      ← add_assoc (-(a*E Y B)),neg_add_cancel,zero_add]

theorem p3bz_ancestor_fit_span (v : OmegaNode TreeN.zero) (q : TreeN) (cs : TreeN → List TreeN)
    (allowed : OmegaNode TreeN.zero → List TreeN → Prop)
    (hn : ∀ n, NodupL (cs n)) (hc : ∀ n, ¬ InL (p3bzAncestorEdge v n).2 (cs n))
    (hq : ∀ n, countL (cs n) = TreeN.succ q)
    (ha : ∀ n D, NodupL D → countL D = TreeN.succ q →
      (∀ d, InL d D → InL d ((p3bzAncestorEdge v n).2::cs n)) → allowed (p3bzAncestorEdge v n).1 D) :
    ∀ n, P3bzMarkSpan p (TreeN.succ q) allowed (p3bzAncestorFit p v q cs n) := by
  intro n
  induction n with
  | nil => exact P3bzMarkSpan.zero
  | cons z n ih =>
    cases z
    exact P3bzMarkSpan.add ih (P3bzMarkSpan.scale _
      (p3bz_local_fit_span p _ allowed _ _ _ (hn n) (hc n) (hq n) (ha n)))

theorem p3bz_ancestor_fit_residual (v : OmegaNode TreeN.zero) (q : TreeN) (cs : TreeN → List TreeN)
    (hc : ∀ n, countL (cs n) = TreeN.succ q) (n : TreeN) :
    df (U (p3bzAncestorEdge v TreeN.zero)) (p3bzAncestorFit p v q cs n) =
      sc (p3bzAncestorCoeff q n) (U (p3bzAncestorEdge v n)) := by
  rw [p3bz_ancestor_fit_vector p v q cs hc n]
  apply omegaHaarCompletion_pair_ext p
  intro Y
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem p3bz_ancestor_fit_energy (v : OmegaNode TreeN.zero) (q : TreeN) (cs : TreeN → List TreeN)
    (hc : ∀ n, countL (cs n) = TreeN.succ q) (n : TreeN) :
    let R := df (U (p3bzAncestorEdge v TreeN.zero)) (p3bzAncestorFit p v q cs n)
    E R R = p3bzAncestorCoeff q n * p3bzAncestorCoeff q n := by
  dsimp only
  rw [p3bz_ancestor_fit_residual p v q cs hc n,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,r163EdgeUnit_pair_self,mul_one]

def p3bzAncestorFresh (v : OmegaNode TreeN.zero) (q n : TreeN) : List TreeN :=
  omegaFreshChildFamily [(p3bzAncestorEdge v n).2] (TreeN.succ q)

theorem p3bz_ancestor_fresh_span (v : OmegaNode TreeN.zero) (q n : TreeN) :
    P3bzMarkSpan p (TreeN.succ q) (fun _ _ => True) (p3bzAncestorFit p v q (p3bzAncestorFresh v q) n) := by
  apply p3bz_ancestor_fit_span
  · intro k
    exact omegaFreshChildFamily_nodup _ _
  · intro k hk
    exact omegaFreshChildFamily_disjoint _ _ _ hk (Or.inl rfl)
  · intro k
    exact omegaFreshChildFamily_count _ _
  · intro _ _ _ _ _
    trivial

theorem p3bz_ancestor_fresh_energy (v : OmegaNode TreeN.zero) (q n : TreeN) :
    let R := df (U (p3bzAncestorEdge v TreeN.zero)) (p3bzAncestorFit p v q (p3bzAncestorFresh v q) n)
    E R R = p3bzAncestorCoeff q n * p3bzAncestorCoeff q n :=
  p3bz_ancestor_fit_energy p v q (p3bzAncestorFresh v q) (fun _ => omegaFreshChildFamily_count _ _) n

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bzAncestorEdge
#print axioms LocalStar.Rootless.p3bzAncestorCoeff
#print axioms LocalStar.Rootless.p3bz_ancestor_coeff_step
#print axioms LocalStar.Rootless.p3bzAncestorFit
#print axioms LocalStar.Rootless.p3bz_ancestor_fit_vector
#print axioms LocalStar.Rootless.p3bz_ancestor_fit_span
#print axioms LocalStar.Rootless.p3bz_ancestor_fit_residual
#print axioms LocalStar.Rootless.p3bz_ancestor_fit_energy
#print axioms LocalStar.Rootless.p3bzAncestorFresh
#print axioms LocalStar.Rootless.p3bz_ancestor_fresh_span
#print axioms LocalStar.Rootless.p3bz_ancestor_fresh_energy
