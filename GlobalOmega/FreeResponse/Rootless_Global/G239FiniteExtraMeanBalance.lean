import Rootless_Global.G238FiniteToCofiniteTrace
import Rootless_Global.G79Cardinality

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The defining finite mean satisfies its count-weighted barycenter identity.
    This is derived from the NumberFoundation's `inv` and nonempty count. -/
theorem omegaFiniteMean_count_mul {α : Type}
    (cs : List α) (hcs : ∃ c, InL c cs) (a : α → QStar) :
    natCast (countL cs) * omegaFiniteMean cs a = sumL cs a := by
  have hn : (natCast (countL cs) : QStar) ≠ 𝟘 :=
    (ne_of_lt (omegaFiniteCountPositive cs hcs)).symm
  unfold omegaFiniteMean
  rw [← mul_assoc, LocalStar.mul_inv_self hn, one_mul]

/-- The center of a finite freely minimizing star containing `cs` plus
    finitely many children fixed at `m` is their exact weighted mean.
    Neither an infinite boundary nor a limiting modulus is assumed. -/
theorem omegaFiniteConstantExtras_weighted_mean {α : Type}
    (cs ds : List α) (hcs : ∃ c, InL c cs)
    (a : α → QStar) (m : QStar)
    (hm : ∀ d, InL d ds → a d = m) :
    omegaFiniteMean (appL cs ds) a =
      inv (natCast (countL cs) + natCast (countL ds)) *
        (natCast (countL cs) * omegaFiniteMean cs a +
         natCast (countL ds) * m) := by
  have hs : sumL ds a = natCast (countL ds) * m := by
    calc
      sumL ds a = sumL ds (fun _ => m) := by
        apply sumL_congr
        intro d hd
        exact hm d hd
      _ = natCast (countL ds) * m := omegaFiniteSumConstant ds m
  change inv (natCast (countL (appL cs ds))) * sumL (appL cs ds) a = _
  rw [omegaListCount_appL, TOField.natCast_add, sumL_appL, hs]
  have hcsScaled := omegaFiniteMean_count_mul cs hcs a
  rw [← hcsScaled]

/-- Counted Kirchhoff balance at the actual freely minimizing finite center.
    The extra children carry the missing countercurrent. -/
theorem omegaFiniteConstantExtras_weighted_balance {α : Type}
    (cs ds : List α) (hcs : ∃ c, InL c cs)
    (a : α → QStar) (m : QStar)
    (hm : ∀ d, InL d ds → a d = m) :
    natCast (countL cs) *
        (omegaFiniteMean (appL cs ds) a + -omegaFiniteMean cs a) +
      natCast (countL ds) *
        (omegaFiniteMean (appL cs ds) a + -m) = 𝟘 := by
  have hne : ∃ c, InL c (appL cs ds) := by
    obtain ⟨c, hc⟩ := hcs
    exact ⟨c, inL_appL_left ds hc⟩
  have hs : sumL ds a = natCast (countL ds) * m := by
    calc
      sumL ds a = sumL ds (fun _ => m) := by
        apply sumL_congr
        intro d hd
        exact hm d hd
      _ = natCast (countL ds) * m := omegaFiniteSumConstant ds m
  have hsum := omegaFiniteMean_count_mul (appL cs ds) hne a
  rw [omegaListCount_appL, TOField.natCast_add, sumL_appL,
      ← omegaFiniteMean_count_mul cs hcs a, hs] at hsum
  let k : QStar := natCast (countL cs)
  let n : QStar := natCast (countL ds)
  let z : QStar := omegaFiniteMean (appL cs ds) a
  let b : QStar := omegaFiniteMean cs a
  change k * (z + -b) + n * (z + -m) = 𝟘
  have hs' : (k + n) * z = k * b + n * m := hsum
  calc
    k * (z + -b) + n * (z + -m) =
        (k * z + -(k * b)) + (n * z + -(n * m)) := by
          rw [left_distrib, left_distrib, mul_neg, mul_neg]
    _ = (k * z + n * z) + -(k * b + n * m) :=
          LocalStar.sub_add_sub_comm (k * z) (k * b) (n * z) (n * m)
    _ = (k + n) * z + -(k * b + n * m) := by
          rw [right_distrib]
    _ = 𝟘 := by rw [hs', add_neg_cancel]

end Rootless
end LocalStar
