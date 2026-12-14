import Phase3_0203.FoilSiblingChartEnergy
import Phase3_0200.FoilRegionalNative

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open SComplex PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize

def ffEWRemoveRead (k : TreeN) (j : Child (r248Arity k)) (A : TreeN → QStar) :
    TreeN → QStar :=
  fun i => A i + -(A j.idx*r249Amplitude k j i)

theorem ff_ew_remove_read_zero (k : TreeN) (j : Child (r248Arity k))
    (A : TreeN → QStar) : ffEWRemoveRead k j A j.idx = 𝟘 := by
  unfold ffEWRemoveRead
  rw [r249_amp_selected,mul_one,add_neg_cancel]

theorem ff_ew_remove_read_balanced (k : TreeN) (j : Child (r248Arity k))
    (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity k) (fun i => A i.idx) = 𝟘) :
    FinSum.sumC (r248Arity k) (fun i => ffEWRemoveRead k j A i.idx) = 𝟘 := by
  unfold ffEWRemoveRead
  rw [FinSum.sumC_add,FinSum.sumC_neg,FinSum.sumC_mul_left,hA,
      r249_amp_balanced,mul_zero,neg_zero,add_zero]

theorem ff_ew_remove_read_orthogonal (p : N) (k : TreeN)
    (j : Child (r248Arity k)) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity k) (fun i => A i.idx) = 𝟘) :
    B p (r249Block p k [] (ffEWRemoveRead k j A)) (ffMCSibV p k j) = 𝟘 := by
  rw [r249_eval_pair p k [] j _ (ff_ew_remove_read_balanced k j A hA),
      ff_ew_remove_read_zero,ofQ_zero]

theorem ff_ew_sibling_chart_exterior_read (p : N) (k : TreeN)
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

theorem ff_ew_omitted_scale (k : TreeN) :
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

theorem ff_ew_omitted_scaled_cut_on_sibling (p : N) (k : TreeN)
    (j i : Child (r248Arity k)) :
    S p (ofQ (r249P k*r249P k))
      (P p (r249Base p k) (P p (ffMCSibCut p k j) (ffMCSibV p k i))) =
      S p (ofQ ((r249M k*inv (r249P k))*r249Amplitude k i j.idx))
        (ffMCSibV p k j) := by
  rw [ff_mc_sibling_compressed,omegaHaarCompletion_scale_mul,← ofQ_mul,
      ← mul_assoc,ff_ew_omitted_scale]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_remove_read_zero
#print axioms LocalStar.Rootless.ff_ew_remove_read_balanced
#print axioms LocalStar.Rootless.ff_ew_remove_read_orthogonal
#print axioms LocalStar.Rootless.ff_ew_sibling_chart_exterior_read
#print axioms LocalStar.Rootless.ff_ew_omitted_scale
#print axioms LocalStar.Rootless.ff_ew_omitted_scaled_cut_on_sibling
