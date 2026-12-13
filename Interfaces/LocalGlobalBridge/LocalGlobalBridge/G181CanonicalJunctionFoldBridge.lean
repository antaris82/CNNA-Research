import LocalGlobalBridge.G180CanonicalTheveninScalarBridge
import LocalStar.RationalCanonicalFold

open CSR CRing TField TOField TreeQ ListOps

namespace LocalStar
namespace Rootless

/-- The existing quotient-valued reference sum agrees with the intrinsic
    QStar list sum. This lemma does not assume that all list entries are
    distinct or that they arise from a particular tree. -/
private theorem omegaQuotientFracSum_eq_sumL (fs : List Frac) :
    (RatNF.quotientFracSum (α := ChildOmega) fs : QStar) =
      sumL fs (fun f => (TreeQ.ofF f : QStar)) := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
      change (TreeQ.ofF f : QStar) +
        RatNF.quotientFracSum (α := ChildOmega) rest =
        TreeQ.ofF f + sumL rest (fun z => (TreeQ.ofF z : QStar))
      rw [ih]

/-- Reusable bridge from the normalized fraction fold to the ordinary
    quotient-valued sum. No additional choice principle is needed. -/
theorem omegaCanonicalFracSum_value (fs : List Frac) :
    (TreeQ.ofF (RatNF.canonicalFracSum fs) : QStar) =
      sumL fs (fun f => (TreeQ.ofF f : QStar)) := by
  calc
    (TreeQ.ofF (RatNF.canonicalFracSum fs) : QStar) =
        RatNF.quotientFracSum (α := ChildOmega) fs :=
      RatNF.canonicalFracSum_represents fs
    _ = sumL fs (fun f => (TreeQ.ofF f : QStar)) :=
      omegaQuotientFracSum_eq_sumL fs

/-- The total conductance is normalized after every addition. -/
def omegaCanonicalWeightTotal (L : List (Frac × Frac)) : Frac :=
  RatNF.canonicalFracSum (mapL Prod.fst L)

theorem omegaCanonicalWeightTotal_value (L : List (Frac × Frac)) :
    (TreeQ.ofF (omegaCanonicalWeightTotal L) : QStar) =
      sumL L (fun p => (TreeQ.ofF p.1 : QStar)) := by
  unfold omegaCanonicalWeightTotal
  rw [omegaCanonicalFracSum_value]
  induction L with
  | nil => rfl
  | cons p rest ih =>
      change (TreeQ.ofF p.1 : QStar) +
        sumL (mapL Prod.fst rest) (fun f => (TreeQ.ofF f : QStar)) =
        TreeQ.ofF p.1 + sumL rest (fun q => (TreeQ.ofF q.1 : QStar))
      rw [ih]

/-- The first moment is normalized after each product AND each sum. -/
def omegaCanonicalWeightMoment (L : List (Frac × Frac)) : Frac :=
  RatNF.canonicalFracSum
    (mapL (fun p => RatNF.nf (Frac.mul p.1 p.2)) L)

theorem omegaCanonicalWeightMoment_value (L : List (Frac × Frac)) :
    (TreeQ.ofF (omegaCanonicalWeightMoment L) : QStar) =
      sumL L (fun p => (TreeQ.ofF p.1 : QStar) * (TreeQ.ofF p.2 : QStar)) := by
  unfold omegaCanonicalWeightMoment
  rw [omegaCanonicalFracSum_value]
  induction L with
  | nil => rfl
  | cons p rest ih =>
      change (TreeQ.ofF (RatNF.nf (Frac.mul p.1 p.2)) : QStar) +
        sumL (mapL (fun q => RatNF.nf (Frac.mul q.1 q.2)) rest)
          (fun f => (TreeQ.ofF f : QStar)) =
        TreeQ.ofF p.1 * TreeQ.ofF p.2 +
          sumL rest (fun q => (TreeQ.ofF q.1 : QStar) * (TreeQ.ofF q.2 : QStar))
      rw [TreeQ.ofF_sound (RatNF.nf_eqv _),
        ← TreeQ.mul_ofF p.1 p.2, ih]

/-- Completely fraction-based junction centre. Unlike G180's last-step
    variant, this computes the whole total and moment using normalized
    fractions, without first constructing an unnormalized QStar sum. -/
def omegaCanonicalWeightedCentre (L : List (Frac × Frac)) : Frac :=
  RatNF.nf (Frac.mul (Frac.inv (omegaCanonicalWeightTotal L))
    (omegaCanonicalWeightMoment L))

/-- Agreement with the previously formalized G55 weighted centre on the
    corresponding quotient-valued conductances and sources. -/
theorem omegaCanonicalWeightedCentre_value (L : List (Frac × Frac)) :
    (TreeQ.ofF (omegaCanonicalWeightedCentre L) : QStar) =
      omegaWeightedCenter L
        (fun p => (TreeQ.ofF p.1 : QStar))
        (fun p => (TreeQ.ofF p.2 : QStar)) := by
  unfold omegaCanonicalWeightedCentre omegaWeightedCenter
  calc
    (TreeQ.ofF (RatNF.nf (Frac.mul
      (Frac.inv (omegaCanonicalWeightTotal L))
      (omegaCanonicalWeightMoment L))) : QStar) =
        TreeQ.ofF (Frac.mul (Frac.inv (omegaCanonicalWeightTotal L))
          (omegaCanonicalWeightMoment L)) :=
      TreeQ.ofF_sound (RatNF.nf_eqv _)
    _ = TreeQ.invQ (TreeQ.ofF (omegaCanonicalWeightTotal L)) *
          (TreeQ.ofF (omegaCanonicalWeightMoment L) : QStar) := by
      rw [← TreeQ.mul_ofF, ← TreeQ.inv_ofF]
    _ = inv (omegaWeightedTotal L (fun p => (TreeQ.ofF p.1 : QStar))) *
          omegaWeightedMoment L
            (fun p => (TreeQ.ofF p.1 : QStar))
            (fun p => (TreeQ.ofF p.2 : QStar)) := by
      rw [omegaCanonicalWeightTotal_value, omegaCanonicalWeightMoment_value]
      rfl

/-- Every resulting junction centre is in fraction normal form. -/
theorem omegaCanonicalWeightedCentre_normal (L : List (Frac × Frac)) :
    RatNF.nf (omegaCanonicalWeightedCentre L) =
      omegaCanonicalWeightedCentre L := by
  unfold omegaCanonicalWeightedCentre
  exact RatNF.nf_idem (Frac.mul (Frac.inv (omegaCanonicalWeightTotal L))
    (omegaCanonicalWeightMoment L))

/-- A finite family of the *existing* three-component response profiles
    can be presented by fraction pairs without changing the response. -/
def omegaCanonicalPairs (L : List OmegaTheveninProfile) :
    List (Frac × Frac) :=
  mapL (fun P => (RatNF.canonQ P.conductance, RatNF.canonQ P.source)) L

private theorem omegaCanonicalPairs_total
    (L : List OmegaTheveninProfile) :
    omegaWeightedTotal (omegaCanonicalPairs L)
        (fun p => (TreeQ.ofF p.1 : QStar)) =
      omegaWeightedTotal L (fun P => P.conductance) := by
  unfold omegaWeightedTotal
  induction L with
  | nil => rfl
  | cons P rest ih =>
      change (TreeQ.ofF (RatNF.canonQ P.conductance) : QStar) +
        sumL (omegaCanonicalPairs rest) (fun p => (TreeQ.ofF p.1 : QStar)) =
        P.conductance + sumL rest (fun Q => Q.conductance)
      rw [RatNF.ofF_canonQ, ih]

private theorem omegaCanonicalPairs_moment
    (L : List OmegaTheveninProfile) :
    omegaWeightedMoment (omegaCanonicalPairs L)
        (fun p => (TreeQ.ofF p.1 : QStar))
        (fun p => (TreeQ.ofF p.2 : QStar)) =
      omegaWeightedMoment L (fun P => P.conductance) (fun P => P.source) := by
  unfold omegaWeightedMoment
  induction L with
  | nil => rfl
  | cons P rest ih =>
      change (TreeQ.ofF (RatNF.canonQ P.conductance) : QStar) *
        (TreeQ.ofF (RatNF.canonQ P.source) : QStar) +
          sumL (omegaCanonicalPairs rest)
            (fun p => (TreeQ.ofF p.1 : QStar) * TreeQ.ofF p.2) =
        P.conductance * P.source +
          sumL rest (fun Q => Q.conductance * Q.source)
      rw [RatNF.ofF_canonQ, RatNF.ofF_canonQ, ih]

/-- The fully normalized fraction fold represents the original G57
    Thévenin junction centre for every finite list of profiles. -/
def omegaParallelCentreCanonicalFold (L : List OmegaTheveninProfile) : Frac :=
  omegaCanonicalWeightedCentre (omegaCanonicalPairs L)

theorem omegaParallelCentreCanonicalFold_correct
    (L : List OmegaTheveninProfile) :
    (TreeQ.ofF (omegaParallelCentreCanonicalFold L) : QStar) =
      omegaParallelCentre L := by
  unfold omegaParallelCentreCanonicalFold omegaParallelCentre
  rw [omegaCanonicalWeightedCentre_value]
  unfold omegaWeightedCenter
  rw [omegaCanonicalPairs_total, omegaCanonicalPairs_moment]

end Rootless
end LocalStar
