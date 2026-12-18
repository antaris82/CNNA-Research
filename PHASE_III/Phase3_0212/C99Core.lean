import Phase3_0202.FoilMultiChannelSpectrum
-- CL-99 (claim c59a2cd65b5d440fb95c18953e456875): accepted candidate file candidates/CL-99/c59a2cd65b5d440fb95c18953e456875/C99Core.lean, body verbatim; integrated as native module Phase3_0212.C99Core.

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

def c99Count {ι : Type} (L : List ι) : QStar := natCast (Word.depth L)

def c99J {ι : Type} (L : List ι) (f : ι → QStar) : ι → QStar :=
    fun _ => sumL L f

theorem c99_sum_const {ι : Type} (L : List ι) (a : QStar) :
    sumL L (fun _ => a) = c99Count L * a := by
    induction L with
    | nil => exact (zero_mul _).symm
    | cons i L ih =>
        change a + sumL L (fun _ => a) = (𝟙 + c99Count L)*a
        rw [ih,right_distrib,one_mul]

theorem c99_residual_factors (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → QStar) :
    ∀ j, InL j L → ffEWRecordResidual k L f j = c99J L f j :=
    ff_ew_record_residual_sum k L hL f

theorem c99_J_square {ι : Type} (L : List ι) (f : ι → QStar) (j : ι) :
    c99J L (c99J L f) j = c99Count L * c99J L f j :=
    c99_sum_const L _

theorem c99_delta_sum {ι : Type} [DecidableEq ι] (L : List ι) (hL : NodupL L)
    (j : ι) (hj : InL j L) (a : QStar) :
    sumL L (fun i => pt j i * a) = a :=
    sumL_pt_mem hL hj _

theorem c99_residual_sum_kernel (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (j : Child (r248Arity k)) (hj : InL j L)
    (f : Child (r248Arity k) → QStar) :
    (∀ i, InL i L → ffEWRecordResidual k L f i = 𝟘) ↔ sumL L f = 𝟘 := by
    constructor
    · intro h
      rw [← ff_ew_record_residual_sum k L hL f j hj]
      exact h j hj
    · intro h i hi
      exact ff_ew_record_residual_zero_sum k L hL f i hi h

theorem c99_residual_delta (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (j : Child (r248Arity k)) (hj : InL j L)
    (a : QStar) (i : Child (r248Arity k)) (hi : InL i L) :
    ffEWRecordResidual k L (fun t => pt j t*a) i = a := by
    rw [ff_ew_record_residual_sum k L hL _ i hi,c99_delta_sum L hL j hj]

end LocalStar.Rootless
