import Phase3_0203.FoilSiblingChartEnergy
import Phase3_0200.FoilRegionalNative
-- CL-103 (claim f9f551556c074550971b4c2fa14e514d): accepted candidate file candidates/CL-103/f9f551556c074550971b4c2fa14e514d/C103Gram.lean, body verbatim; integrated as native module Phase3_0212.C103Gram.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open PolyId SComplex

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero

theorem c103_scale_inverse_square_poly (p q : QStar) :
    (p*p)*(q*q) = (p*q)*(p*q) := by
    let pp := PE.var TreeN.zero
    let pq := PE.var (TreeN.succ (TreeN.zero))
    have h : polyCheck ((pp*pp)*(pq*pq)) ((pp*pq)*(pp*pq)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [p,q]) h

theorem c103_scale_collective_poly (p q t : QStar) :
    (p*p)*(((q*q)*q)*t) = ((p*q)*(p*q))*(q*t) := by
    let pp := PE.var TreeN.zero
    let pq := PE.var (TreeN.succ (TreeN.zero))
    let pt := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    have h : polyCheck ((pp*pp)*(((pq*pq)*pq)*pt)) (((pp*pq)*(pp*pq))*(pq*pt)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [p,q,t]) h

theorem c103_actual_chart_zero_row (o : N) (k : TreeN)
    (L : List (Child (r248Arity k))) (hL : NodupL L)
    (f : Child (r248Arity k) → QStar) (j : Child (r248Arity k)) (hj : InL j L)
    (hz : ffMCSiblingChart o k L f = Z o) :
    r249P k*f j = sumL L f := by
    have h := ff_mc_sibling_chart_gram_read o k L hL f j hj
    rw [hz,omegaHaarCompletion_pair_zero_left] at h
    have he : ofQ (inv (r249M k)*(r249P k*f j+ -sumL L f)) = ofQ (𝟘 : QStar) := by
        rw [← h,ofQ_zero]
    have hh := congrArg (fun x : QStar => r249M k*x) (ofQ_injective he)
    rw [← mul_assoc,mul_inv_cancel' (TField.natCast_succ_ne_zero (K := QStar) k),one_mul,mul_zero] at hh
    apply add_right_cancel (c := -sumL L f)
    rw [hh,add_neg_cancel]

theorem c103_list_count_q {ι : Type} (L : List ι) :
    sumL L (fun _ => (𝟙 : QStar)) = natCast (K := QStar) (Word.depth L) := by
    induction L with
    | nil => rfl
    | cons i L ih =>
        change 𝟙 + sumL L (fun _ => 𝟙) = 𝟙 + natCast (K := QStar) (Word.depth L)
        rw [ih]

theorem c103_actual_chart_zero_coefficients (o : N) (k : TreeN)
    (L : List (Child (r248Arity k))) (hL : NodupL L)
    (f : Child (r248Arity k) → QStar)
    (hgap : r249P k + -natCast (K := QStar) (Word.depth L) ≠ 𝟘)
    (hz : ffMCSiblingChart o k L f = Z o) :
    ∀ j, InL j L → f j = 𝟘 := by
    let s := sumL L f
    let r : QStar := natCast (Word.depth L)
    have hrow (j : Child (r248Arity k)) (hj : InL j L) :
        r249P k*f j = s := c103_actual_chart_zero_row o k L hL f j hj hz
    have hs : r249P k*s = r*s := by
        calc
            _ = sumL L (fun i => r249P k*f i) := (sumL_mul_left L _ _).symm
            _ = sumL L (fun _ => s) := sumL_congr hrow
            _ = sumL L (fun _ => (𝟙 : QStar)*s) := by
                apply sumL_congr
                intro i _
                rw [one_mul]
            _ = _ := by rw [sumL_mul_right,c103_list_count_q]
    have hprod : (r249P k + -r)*s = 𝟘 := by
        rw [right_distrib,neg_mul,hs,add_neg_cancel]
    have hzero := congrArg (fun x : QStar => inv (r249P k + -r)*x) hprod
    rw [← mul_assoc,inv_mul_cancel' hgap,one_mul,mul_zero] at hzero
    intro j hj
    have hp : r249P k ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ k)
    have hh := congrArg (fun x : QStar => inv (r249P k)*x) (hrow j hj)
    rw [← mul_assoc,inv_mul_cancel' hp,one_mul,hzero,mul_zero] at hh
    exact hh

theorem c103_scaled_sibling_contrast (o : N) (k : TreeN)
    (L : List (Child (r248Arity k))) (hL : NodupL L)
    (f : Child (r248Arity k) → QStar) (hz : sumL L f = 𝟘) :
    S o (ofQ (r249P k*r249P k))
      (P o (r249Base o k) (ffMCSiblingSum o k L (ffMCSiblingChart o k L f))) =
      ffMCSiblingChart o k L f := by
    have hp : r249P k ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ k)
    rw [ff_mc_sibling_contrast_eigen o k L hL f hz,omegaHaarCompletion_scale_mul,
        ← ofQ_mul,c103_scale_inverse_square_poly,mul_inv_cancel' hp,one_mul,ofQ_one,
        omegaHaarCompletion_scale_one]

theorem c103_scaled_sibling_collective (o : N) (k : TreeN)
    (L : List (Child (r248Arity k))) (hL : NodupL L) :
    S o (ofQ (r249P k*r249P k))
      (P o (r249Base o k) (ffMCSiblingSum o k L (ffMCSiblingChart o k L (fun _ => 𝟙)))) =
      S o (ofQ (inv (r249P k)*(r249P k + -natCast (K := QStar) (Word.depth L))))
        (ffMCSiblingChart o k L (fun _ => 𝟙)) := by
    have hp : r249P k ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ k)
    rw [ff_mc_sibling_collective_eigen o k L hL,omegaHaarCompletion_scale_mul,
        ← ofQ_mul,c103_scale_collective_poly,mul_inv_cancel' hp,one_mul,one_mul]

theorem c103_r249_full_read_energy (o : N) (k : TreeN) (f : TreeN → QStar)
    (hf : FinSum.sumC (r248Arity k) (fun j => f j.idx) = 𝟘) :
    E o (r249Block o k [] f) =
      ofQ (𝟙 + -inv (r249P k)) *
        sumRL (Child.enum (r248Arity k))
          (fun j => B o (r249Block o k [] f) (r249Eval o k [] j) *
            B o (r249Block o k [] f) (r249Eval o k [] j)) := by
    have hr : sumRL (Child.enum (r248Arity k))
          (fun j => B o (r249Block o k [] f) (r249Eval o k [] j) *
            B o (r249Block o k [] f) (r249Eval o k [] j)) =
        ofQ (FinSum.sumC (r248Arity k) (fun j => f j.idx*f j.idx)) := by
        calc
            _ = sumRL (Child.enum (r248Arity k)) (fun j => ofQ (f j.idx*f j.idx)) := by
                apply sumRL_congr
                intro j _
                rw [r249_eval_pair o k [] j f hf,ofQ_mul]
            _ = _ := by rw [sumRL_ofQ,sumL_eq_sumList,← FinSum.sumC_eq_fold]
    rw [← omegaHaarCompletion_pair_self,r249_block_pair_same o k [] f f hf hf,hr,ofQ_mul]

theorem c103_sibling_chart_exterior_read (p : N) (k : TreeN)
    (L : List (Child (r248Arity k))) (f : Child (r248Arity k) → QStar)
    (j : Child (r248Arity k)) (hj : ∀ i, InL i L → i ≠ j) :
    B p (ffMCSiblingChart p k L f) (ffMCSibV p k j) =
      ofQ ((-inv (r249M k))*sumL L f) := by
  rw [omegaHaarCompletion_pair_comm p (ffMCSiblingChart p k L f)]
  unfold ffMCSiblingChart
  rw [p3b_finite_linear_sum_pair]
  calc
    _ = sumRL L (fun i => ofQ ((-inv (r249M k))*f i)) := by
      apply sumRL_congr
      intro i hi
      rw [omegaHaarCompletion_pair_comm p (ffMCSibV p k j) (ffMCSibV p k i)]
      change ofQ (f i)*B p (r249Block p k [] (r249Amplitude k i)) (r249Eval p k [] j) = _
      rw [r249_eval_pair p k [] j _ (r249_amp_balanced k i),
          r249_amp_other k i j (Ne.symm (hj i hi)),ofQ_mul,mul_comm (ofQ (f i))]
    _ = _ := by rw [sumRL_ofQ,sumL_mul_left]

theorem c103_omitted_scale (k : TreeN) :
    (r249P k*r249P k)*ffGapAdjacent k = r249M k*inv (r249P k) := by
  rw [ff_foil_adjacent_native_lambda]
  let p := r249P k
  let q := inv p
  let m := r249M k
  have hp : p ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ k)
  change (p*p)*((q*q)*(m*q)) = m*q
  calc
    _ = ((p*q)*(p*q))*(m*q) := by
      let a := PE.var TreeN.zero
      let b := PE.var TreeN.one
      let c := PE.var (TreeN.succ TreeN.one)
      have h : polyCheck ((a*a)*((b*b)*(c*b))) (((a*b)*(a*b))*(c*b)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [p,q,m]) h
    _ = _ := by rw [show p*q = 𝟙 from mul_inv_cancel' hp,one_mul,one_mul]

theorem c103_omitted_scaled_cut_on_sibling (p : N) (k : TreeN)
    (j i : Child (r248Arity k)) :
    S p (ofQ (r249P k*r249P k))
      (P p (r249Base p k) (P p (ffMCSibCut p k j) (ffMCSibV p k i))) =
      S p (ofQ ((r249M k*inv (r249P k))*r249Amplitude k i j.idx))
        (ffMCSibV p k j) := by
  rw [ff_mc_sibling_compressed,omegaHaarCompletion_scale_mul,← ofQ_mul,
      ← mul_assoc,c103_omitted_scale]

end LocalStar.Rootless
