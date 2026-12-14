import Phase3_0202.FoilMultiChannelSpectrum

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open PolyId

def ffEWRecordRow (k : TreeN) (L : List (Child (r248Arity k)))
    (f : Child (r248Arity k) → QStar) (j : Child (r248Arity k)) : QStar :=
  sumL L (fun i => (ffGapAdjacent k*r249Amplitude k i j.idx)*f i)

def ffEWRecordResidual (k : TreeN) (L : List (Child (r248Arity k)))
    (f : Child (r248Arity k) → QStar) (j : Child (r248Arity k)) : QStar :=
  r249P k*(f j + -((r249P k*r249P k)*ffEWRecordRow k L f j))

theorem ff_ew_record_residual_sum (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → QStar)
    (j : Child (r248Arity k)) (hj : InL j L) :
    ffEWRecordResidual k L f j = sumL L f := by
  let p := r249P k
  let q := inv p
  let s := sumL L f
  have hp : p ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ k)
  have hc : p*((p*p)*((q*q)*q*(p*f j + -s))) = p*f j + -s := by
    calc
      _ = ((p*q)*((p*q)*(p*q)))*(p*f j + -s) := by
        let a := PE.var TreeN.zero
        let b := PE.var TreeN.one
        let c := PE.var (TreeN.succ TreeN.one)
        have h : polyCheck (a*((a*a)*((b*b)*b*c)))
            (((a*b)*((a*b)*(a*b)))*c) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [p,q,p*f j + -s]) h
      _ = _ := by rw [show p*q = 𝟙 from mul_inv_cancel' hp,one_mul,one_mul,one_mul]
  unfold ffEWRecordResidual ffEWRecordRow
  rw [ff_mc_sibling_compression_row k L hL j hj f]
  change p*(f j + -((p*p)*((q*q)*q*(p*f j + -s)))) = s
  rw [left_distrib,mul_neg,hc,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem ff_ew_record_residual_constant (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → QStar)
    (i j : Child (r248Arity k)) (hi : InL i L) (hj : InL j L) :
    ffEWRecordResidual k L f i = ffEWRecordResidual k L f j := by
  rw [ff_ew_record_residual_sum k L hL f i hi,ff_ew_record_residual_sum k L hL f j hj]

theorem ff_ew_record_residual_zero_sum (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → QStar)
    (j : Child (r248Arity k)) (hj : InL j L) (hs : sumL L f = 𝟘) :
    ffEWRecordResidual k L f j = 𝟘 := by
  rw [ff_ew_record_residual_sum k L hL f j hj,hs]

theorem ff_ew_record_residual_no_single_coordinate (k : TreeN)
    (L : List (Child (r248Arity k))) (hL : NodupL L)
    (f : Child (r248Arity k) → QStar)
    (i j : Child (r248Arity k)) (hi : InL i L) (hj : InL j L)
    (hne : ffEWRecordResidual k L f i ≠ 𝟘) :
    ffEWRecordResidual k L f j ≠ 𝟘 := by
  rw [← ff_ew_record_residual_constant k L hL f i j hi hj]
  exact hne

theorem ff_ew_no_equivariant_fixed_selector {α : Type}
    (swap : α → α) (select : α → Bool) (x : α)
    (hfix : swap x = x) (heq : ∀ y, select (swap y) = Bool.not (select y)) :
    False := by
  have h := heq x
  rw [hfix] at h
  cases hs : select x <;> rw [hs] at h <;> contradiction

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_record_residual_sum
#print axioms LocalStar.Rootless.ff_ew_record_residual_constant
#print axioms LocalStar.Rootless.ff_ew_record_residual_zero_sum
#print axioms LocalStar.Rootless.ff_ew_record_residual_no_single_coordinate
#print axioms LocalStar.Rootless.ff_ew_no_equivariant_fixed_selector
