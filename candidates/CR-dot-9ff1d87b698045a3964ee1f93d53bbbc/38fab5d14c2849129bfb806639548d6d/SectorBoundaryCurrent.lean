import Rootless_Global.G490RealSectorGreenIdentity
import Rootless_Global.G408RealSharpNullCapacity
import LocalStar.PolyIdentity

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless.SectorBoundaryCurrent

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "s" => TreeN.succ
local notation "z" => TreeN.zero
local notation "S" => SComplex.sumRL
local notation "I" => omegaRealIncomingDrop
local notation "W" => omegaSectorCylinderWeight

def cylinderMean (q : TreeN) (root : N) (U : N → F) (n : TreeN) : F :=
  omegaRealCylinderMean q n (fun w => U (omegaSelectedWordNode z root w))

def incomingShell (q : TreeN) (root : N) (U : N → F) (n : TreeN) : F :=
  S (omegaSectorWords q n) (fun w => I U (omegaSelectedWordNode z root w))

theorem mean_zero (q : TreeN) (root : N) (U : N → F) : cylinderMean q root U z = U root := by
  change ofQ (inv (𝟙 : QStar)) * (U root + 𝟘) = U root
  rw [inv_one,ofQ_one,one_mul,add_zero]

theorem mean_add (q : TreeN) (root : N) (U V : N → F) (n : TreeN) :
    cylinderMean q root (fun v => U v + V v) n =
      cylinderMean q root U n + cylinderMean q root V n := by
  unfold cylinderMean omegaRealCylinderMean
  rw [SComplex.sumRL_add,left_distrib]

theorem mean_neg (q : TreeN) (root : N) (U : N → F) (n : TreeN) :
    cylinderMean q root (fun v => -U v) n = -cylinderMean q root U n := by
  unfold cylinderMean omegaRealCylinderMean
  rw [SComplex.sumRL_neg,mul_neg]

private theorem child_sum_const (q : TreeN) (a : F) :
    S (Child.enum q) (fun _ => a) = ofQ (natCast (K := QStar) q)*a := by
  have he : S (Child.enum q) (fun _ => (𝟙 : F)) = ofQ (natCast (K := QStar) q) := by
    change S (Child.enum q) (fun _ => ofQ (𝟙 : QStar)) = _
    rw [SComplex.sumRL_ofQ,sumL_eq_sumList,← FinSum.sumC_eq_fold,LocalStar.sumC_const,mul_one]
  have h := SComplex.sumRL_mul_left a (fun _ : Child q => (𝟙 : F)) (Child.enum q)
  simp only [mul_one,he,mul_comm a (ofQ (natCast (K := QStar) q))] at h
  exact h

theorem incomingShell_succ (b n : TreeN) (root : N) (U : N → F)
    (hK : ∀ v, omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices b)) :
    incomingShell (s b) root U (s n) = incomingShell (s b) root U n := by
  unfold incomingShell
  rw [omegaRealSectorWords_succ_sum]
  apply SComplex.sumRL_congr
  intro w _
  let v := omegaSelectedWordNode z root w
  have he : (fun c : Child (s b) => I U (omegaSelectedWordNode z root (c::w))) =
      fun c => omegaRealEdgeDrop U (v,c.idx) :=
    funext (fun c => omegaRealIncomingDrop_step U v c.idx)
  rw [he]
  have h := hK v
  unfold omegaRealSelectedNodeKirchhoff omegaSelectedChildIndices at h
  rw [omegaRealSum_map] at h
  exact h.symm

theorem incomingShell_constant (b : TreeN) (root : N) (U : N → F)
    (hK : ∀ v, omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices b)) (n : TreeN) :
    incomingShell (s b) root U n = I U root := by
  induction n with
  | nil =>
      change I U root + 𝟘 = I U root
      rw [add_zero]
  | cons c n ih =>
      cases c
      change incomingShell (s b) root U (s n) = I U root
      rw [incomingShell_succ b n root U hK,ih]

theorem adjacent_mean_difference (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (root : N) (U : N → F) :
    cylinderMean q root U n + -cylinderMean q root U (s n) =
      ofQ (W q (s n)) * incomingShell q root U (s n) := by
  let V := fun w : Word (Child q) => U (omegaSelectedWordNode z root w)
  let L := omegaSectorWords q n
  let A := S L V
  let B := S (omegaSectorWords q (s n)) V
  have hraw : incomingShell q root U (s n) = ofQ (natCast (K := QStar) q)*A + -B := by
    unfold incomingShell
    rw [omegaRealSectorWords_succ_sum]
    change S L (fun w => S (Child.enum q) (fun c => I U (omegaStep z (omegaSelectedWordNode z root w) c.idx))) = _
    have hb (w : Word (Child q)) : S (Child.enum q) (fun c => I U (omegaStep z (omegaSelectedWordNode z root w) c.idx)) =
          ofQ (natCast (K := QStar) q)*V w + -(S (Child.enum q) (fun c => V (c::w))) := by
      have he : (fun c : Child q => I U (omegaStep z (omegaSelectedWordNode z root w) c.idx)) =
          fun c => V w + -V (c::w) := funext (fun c =>
        omegaRealIncomingDrop_step U (omegaSelectedWordNode z root w) c.idx)
      rw [he,SComplex.sumRL_add,child_sum_const,SComplex.sumRL_neg]
    calc
      _ = S L (fun w => ofQ (natCast (K := QStar) q)*V w + -(S (Child.enum q) (fun c => V (c::w)))) :=
        SComplex.sumRL_congr _ (fun w _ => hb w)
      _ = _ := by
        rw [SComplex.sumRL_add,SComplex.sumRL_mul_left,SComplex.sumRL_neg]
        congr 1
        exact congrArg Neg.neg (omegaRealSectorWords_succ_sum q n V).symm
  change ofQ (W q n)*A + -(ofQ (W q (s n))*B) =
    ofQ (W q (s n)) * incomingShell q root U (s n)
  rw [hraw,left_distrib,mul_neg,← mul_assoc,← ofQ_mul,omegaSectorCylinderWeight_step_right q hq n]

private theorem accum_expand {K : Type} [CRing K] (m r x y : K) :
    (m + -𝟙)*(r + -y) = (m + -𝟙)*(r + -x) + (m + -𝟙)*(x + -y) := by
  let M := PE.var TreeN.zero
  let R := PE.var TreeN.one
  let X := PE.var TreeN.two
  let Y := PE.var (s TreeN.two)
  let O := PE.one
  have hc : polyCheck ((M+-O)*(R+-Y)) ((M+-O)*(R+-X)+(M+-O)*(X+-Y)) = true := by decide +kernel
  exact polyCheck_sound (lookup [m,r,x,y]) hc

private theorem accum_close {K : Type} [CRing K] (m w d : K) :
    (𝟙 + -(m*w))*d + (m + -𝟙)*(w*d) = (𝟙 + -w)*d := by
  let M := PE.var TreeN.zero
  let J := PE.var TreeN.one
  let D := PE.var TreeN.two
  let O := PE.one
  have hc : polyCheck ((O+ -(M*J))*D+(M+-O)*(J*D)) ((O+-J)*D) = true := by decide +kernel
  exact polyCheck_sound (lookup [m,w,d]) hc

theorem harmonic_finite_mean (b : TreeN) (root : N) (U : N → F)
    (hK : ∀ v, omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices (s b))) (n : TreeN) :
    (ofQ (natCast (K := QStar) (s (s b))) + -𝟙)*(U root + -cylinderMean (s (s b)) root U n) =
      (𝟙 + -ofQ (W (s (s b)) n))*I U root := by
  let q := s (s b)
  let m := ofQ (natCast (K := QStar) q)
  let d := I U root
  let C := cylinderMean q root U
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  induction n with
  | nil =>
      change (m + -𝟙)*(U root + -C z) = (𝟙 + -ofQ (inv (𝟙 : QStar)))*d
      unfold C
      rw [mean_zero,add_neg_cancel,mul_zero,inv_one,ofQ_one,add_neg_cancel,zero_mul]
  | cons c n ih =>
      cases c
      have hw : ofQ (W q n) = m * ofQ (W q (s n)) := by
        unfold m
        rw [← ofQ_mul,omegaSectorCylinderWeight_step q hq]
      have hd : C n + -C (s n) = ofQ (W q (s n))*d := by
        unfold C d q
        rw [adjacent_mean_difference _ _ hq,incomingShell_constant _ _ _ hK]
      change (m + -𝟙)*(U root + -C n) = (𝟙 + -ofQ (W q n))*d at ih
      change (m + -𝟙)*(U root + -C (s n)) = (𝟙 + -ofQ (W q (s n)))*d
      rw [accum_expand m (U root) (C n) (C (s n)),ih,hd,hw]
      exact accum_close m _ d

theorem weight_limit_zero (b : TreeN) :
    TreeR.ConvergesTo (fun n => ofQ (W (s (s b)) n)) 𝟘 := by
  intro k
  refine ⟨k,fun n hn => ⟨?_,?_⟩⟩
  · rw [zero_add]
    apply ofQ_le_ofQ
    rw [omegaSectorCylinderWeight_decay]
    exact TOField.le_trans (omegaNoteBranching_decay_le_eps b n) (eps_le_eps hn)
  · rw [← ofQ_add,← ofQ_zero]
    apply ofQ_le_ofQ
    have hp := TOField.add_le_add (omegaSectorCylinderWeight_nonneg (s (s b)) (natCast_pos (TreeN.zero_lt_succ _)) n)
      (eps_nonneg (K := QStar) k)
    rw [zero_add] at hp
    exact hp

theorem incoming_from_mean_limit (b : TreeN) (v : N) (U : N → F)
    (hK : ∀ x, omegaRealSelectedNodeKirchhoff U x (omegaSelectedChildIndices (s b)))
    (A : F) (hA : TreeR.ConvergesTo (cylinderMean (s (s b)) v U) A) :
    I U v = (ofQ (natCast (K := QStar) (s (s b))) + -𝟙)*(U v + -A) := by
  let q := s (s b)
  let m := ofQ (natCast (K := QStar) q)
  have hl := TreeR.converges_mul (omegaRealConverges_constant (m + -𝟙))
    (TreeR.converges_add (omegaRealConverges_constant (U v)) (TreeR.converges_neg hA))
  have hr := TreeR.converges_mul (TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
    (TreeR.converges_neg (weight_limit_zero b))) (omegaRealConverges_constant (I U v))
  simp only [neg_zero,add_zero,one_mul] at hr
  have he : (fun n => (m + -𝟙)*(U v + -cylinderMean q v U n)) =
      fun n => (𝟙 + -ofQ (W q n))*I U v := funext (harmonic_finite_mean b v U hK)
  rw [he] at hl
  exact (TreeR.limit_unique hl hr).symm

end LocalStar.Rootless.SectorBoundaryCurrent
