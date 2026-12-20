import ActualSuccessorSquareGlue
import Phase3_0001.FiniteObservation

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.FiniteSuccessorFloor
open SuccessorRationalReduction ActualSuccessorSquareGlue LocalStar.PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "s" => TreeN.succ
local notation "Cut" => OmegaHaarAnchorIndex
local notation "C" => r164EdgeCoord

inductive Fits (cuts : List Cut) : TreeN → List Cut → Prop where
  | nil (n) : Fits cuts n []
  | cons {n a w} : a ∈ cuts → Fits cuts n w → Fits cuts (s n) (a::w)

def words (cuts : List Cut) : TreeN → List (List Cut)
  | .zero => [[]]
  | .succ n => [] :: cuts.flatMap (fun a => (words cuts n).map (fun w => a::w))

theorem words_cover {cuts : List Cut} {n : TreeN} {w : List Cut} (h : Fits cuts n w) :
    w ∈ words cuts n := by
  induction h with
  | nil n =>
    cases n <;> exact List.Mem.head _
  | @cons n a w ha _ ih =>
    exact List.Mem.tail _ (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨w, ih, rfl⟩⟩)

theorem words_fit {cuts : List Cut} (n : TreeN) {w : List Cut} (h : w ∈ words cuts n) :
    Fits cuts n w := by
  induction n generalizing w with
  | nil =>
    have e : w = [] := List.mem_singleton.mp h
    exact e ▸ Fits.nil _
  | cons a n ih =>
    cases a
    change w ∈ [] :: cuts.flatMap (fun a => (words cuts n).map (fun w => a::w)) at h
    rcases List.mem_cons.mp h with e | e
    · exact e ▸ Fits.nil _
    · obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp e
      obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
      exact he ▸ Fits.cons ha (ih hv)


def residual (b : TreeN) (q : QStar) : QStar :=
  (q*q)*defect (s b) +
    -((ffExtraScale (s b) (s (s b))*ffExtraScale (s b) (s (s b)))*defect b)

theorem residual_nonzero (b : TreeN) (q : QStar) : residual b q ≠ 𝟘 := by
  intro h
  apply actual_mixed_square_impossible b q
  have e := congrArg (fun v => v +
    ((ffExtraScale (s b) (s (s b))*ffExtraScale (s b) (s (s b)))*defect b)) h
  unfold residual at e
  rwa [add_assoc, neg_add_cancel, add_zero, zero_add] at e

theorem residual_square_pos (b : TreeN) (q : QStar) :
    𝟘 < residual b q * residual b q := by
  let r := residual b q
  rcases TOField.lt_or_le r 𝟘 with hn | hp
  · have H : 𝟘 < -r := by
      have h := TOField.add_lt_add_right (-r) hn
      rwa [add_neg_cancel, zero_add] at h
    have hh := TOField.mul_pos H H
    rwa [neg_mul_neg] at hh
  · have h : 𝟘 < r := TOField.lt_of_le_of_ne hp (Ne.symm (residual_nonzero b q))
    exact TOField.mul_pos h h

theorem finite_certificate_floor (p : N) (b : TreeN) (c : Child (r248Arity b))
    (W : List (List Cut)) :
    ∃ delta : QStar, 𝟘 < delta ∧ ∀ w ∈ W, ∃ q : QStar,
      C p (p3psWord p w (rawDetail p b c)) (SuccessorSupport.selectedEdge p b c) = ofQ q ∧
      delta ≤ residual b q * residual b q := by
  induction W with
  | nil => exact ⟨𝟙, TOField.zero_lt_one, fun _ h => nomatch h⟩
  | cons w W ih =>
    obtain ⟨delta, hd, ht⟩ := ih
    obtain ⟨q, hq⟩ := ActualRegisterSeed.all_word_fresh_read_rational p b c w
    let x := residual b q * residual b q
    rcases TOField.lt_or_le x delta with ha | ha
    · refine ⟨x, residual_square_pos b q, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with e | h
      · exact e ▸ ⟨q, hq, TOField.le_refl x⟩
      · obtain ⟨r, hr, hb⟩ := ht v h
        exact ⟨r, hr, TOField.le_trans (TOField.le_of_lt ha) hb⟩
    · refine ⟨delta, hd, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with e | h
      · exact e ▸ ⟨q, hq, ha⟩
      · exact ht v h

theorem budget_certificate_floor (p : N) (b : TreeN) (c : Child (r248Arity b))
    (cuts : List Cut) (n : TreeN) :
    ∃ delta : QStar, 𝟘 < delta ∧ ∀ w, Fits cuts n w → ∃ q : QStar,
      C p (p3psWord p w (rawDetail p b c)) (SuccessorSupport.selectedEdge p b c) = ofQ q ∧
      delta ≤ residual b q * residual b q := by
  obtain ⟨d, hd, h⟩ := finite_certificate_floor p b c (words cuts n)
  exact ⟨d, hd, fun w hw => h w (words_cover hw)⟩

local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale

def start (p : N) (b : TreeN) (c : Child (r248Arity b)) : H p :=
  ffFoilAdjacentChart p b c 𝟘 𝟙

def target (p : N) (b : TreeN) (c : Child (r248Arity b)) : H p :=
  ffFoilAdjacentTransport p b (s b) c (SuccessorSupport.liftChild b c) (start p b c)

def weight (b : TreeN) : F := ofQ (defect b) * ofQ (defect (s b))

theorem residual_real (p : N) (b : TreeN) (c : Child (r248Arity b))
    (w : List Cut) (q : QStar)
    (hq : C p (p3psWord p w (rawDetail p b c)) (SuccessorSupport.selectedEdge p b c) = ofQ q) :
    let a := C p (p3psWord p w (start p b c)) (SuccessorSupport.selectedEdge p b c)
    let z := C p (target p b c) (SuccessorSupport.selectedEdge p b c)
    ofQ (residual b q) = weight b * (a*a + -(z*z)) := by
  intro a z
  let v := ffExtraScale (s b) (s (s b))
  have ha : a = ffFoilAdjacentNormalizer b * ofQ q := by
    change C p (p3psWord p w (ffFoilAdjacentChart p b c 𝟘 𝟙)) _ = _
    rw [detail_scale, word_scale]
    unfold r164EdgeCoord at hq ⊢
    rw [omegaHaarCompletion_pair_scale_left, hq]
  have hz : z = ffFoilAdjacentNormalizer (s b) * -(ofQ v) := by
    change C p (ffFoilAdjacentTransport p b (s b) c (SuccessorSupport.liftChild b c)
      (ffFoilAdjacentChart p b c 𝟘 𝟙)) _ = _
    rw [ff_foil_adjacent_transport_chart]
    exact SuccessorSupport.detail_read p (s b) (SuccessorSupport.liftChild b c)
  have assocScale (A X d e : F) :
      (d*e)*((A*X)*(A*X)) = ((A*A)*d)*((X*X)*e) := by
    let a := PE.var TreeN.zero
    let x := PE.var TreeN.one
    let d' := PE.var TreeN.two
    let e' := PE.var (s TreeN.two)
    have h : polyCheck ((d'*e')*((a*x)*(a*x))) (((a*a)*d')*((x*x)*e')) = true := by
      decide +kernel
    exact polyCheck_sound (lookup [A,X,d,e]) h
  unfold residual weight
  rw [ha,hz,ofQ_add,ofQ_neg,ofQ_mul,ofQ_mul,ofQ_mul,ofQ_mul, left_distrib, mul_neg,
    assocScale,normalizer_defect b c,one_mul,
    mul_comm (ofQ (defect b)) (ofQ (defect (s b))),assocScale,
    normalizer_defect (s b) (SuccessorSupport.liftChild b c),one_mul,neg_mul_neg]

theorem budget_energy_floor_weighted (p : N) (b : TreeN) (c : Child (r248Arity b))
    (cuts : List Cut) (n : TreeN) :
    ∃ delta : QStar, 𝟘 < delta ∧ ∀ w, Fits cuts n w →
      let x := p3psWord p w (start p b c)
      let y := target p b c
      let e := SuccessorSupport.selectedEdge p b c
      let k := weight b * (C p x e + C p y e)
      ofQ delta ≤ (k*k) * E p (D p x y) := by
  obtain ⟨delta, hd, hn⟩ := budget_certificate_floor p b c cuts n
  refine ⟨delta, hd, ?_⟩
  intro w hw x y e k
  obtain ⟨q, hq, hb⟩ := hn w hw
  have he : ofQ (residual b q) = k * (C p x e + -(C p y e)) := by
    have hu := residual_real p b c w q hq
    change ofQ (residual b q) = weight b * (C p x e*C p x e + -(C p y e*C p y e)) at hu
    rw [hu]
    let a := PE.var TreeN.zero
    let z := PE.var TreeN.one
    let h := PE.var TreeN.two
    have hc : polyCheck (h*(a*a + -(z*z))) ((h*(a+z))*(a+ -z)) = true := by
      decide +kernel
    exact polyCheck_sound (lookup [C p x e,C p y e,weight b]) hc
  have hC : C p (D p x y) e = C p x e + -(C p y e) :=
    omegaHaarCompletion_pair_difference_left p x y (r163EdgeUnit p e)
  have hE := p3_edge_coord_energy_le p (D p x y) e
  have h₀ := TreeR.ofQ_le_ofQ hb
  rw [ofQ_mul,he,← hC,mul_mul_mul_comm] at h₀
  exact TreeR.le_trans h₀ (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg k) hE)

private theorem word_energy (p : N) (w : List Cut) (v : H p) :
    E p (p3psWord p w v) = E p v := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    change E p (p3psWord p w (omegaHaarCompletion_reflection p a v)) = E p v
    rw [ih, omegaHaarCompletion_reflection_energy]

private theorem chart_unit (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    E p (start p b c) = 𝟙 := by
  unfold start
  rw [← omegaHaarCompletion_pair_self,ff_foil_adjacent_chart_pair,zero_mul,one_mul,zero_add]

private def two : F := 𝟙 + 𝟙

private theorem sum_square_bound (a z : F) (ha : a*a ≤ 𝟙) (hz : z*z ≤ 𝟙) :
    (a+z)*(a+z) ≤ two*two := by
  have capH := TreeR.add_le_add (TreeR.add_le_add ha ha) (TreeR.add_le_add hz hz)
  have he : (a+z)*(a+z) + (a+ -z)*(a+ -z) = (a*a+a*a)+(z*z+z*z) := by
    let x := PE.var TreeN.zero
    let y := PE.var TreeN.one
    have hc : polyCheck (((x+y)*(x+y)) + ((x+ -y)*(x+ -y))) ((x*x+x*x)+(y*y+y*y)) = true := by
      decide +kernel
    exact polyCheck_sound (lookup [a,z]) hc
  rw [← he] at capH
  have hu := TreeR.add_le_add_left ((a+z)*(a+z)) (omegaReal_square_nonneg (a+ -z))
  rw [add_zero] at hu
  have hh : two + two = two * two := by
    unfold two
    rw [left_distrib,mul_one]
  exact TreeR.le_trans hu (hh ▸ capH)

def energyFactor (b : TreeN) : F := (weight b * weight b) * (two*two)

theorem budget_energy_floor (p : N) (b : TreeN) (c : Child (r248Arity b))
    (cuts : List Cut) (n : TreeN) :
    ∃ delta : QStar, 𝟘 < delta ∧ ∀ w, Fits cuts n w →
      ofQ delta ≤ energyFactor b * E p (D p (p3psWord p w (start p b c)) (target p b c)) := by
  obtain ⟨delta, hd, h⟩ := budget_energy_floor_weighted p b c cuts n
  refine ⟨delta, hd, ?_⟩
  intro w hw
  let x := p3psWord p w (start p b c)
  let y := target p b c
  let e := SuccessorSupport.selectedEdge p b c
  let a := C p x e
  let z := C p y e
  have ex : E p x = 𝟙 := (word_energy p w _).trans (chart_unit p b c)
  have ey : E p y = 𝟙 := by
    unfold y target start
    rw [ff_foil_adjacent_transport_chart]
    exact chart_unit p (s b) (SuccessorSupport.liftChild b c)
  have ha : a*a ≤ 𝟙 := ex ▸ p3_edge_coord_energy_le p x e
  have hz : z*z ≤ 𝟙 := ey ▸ p3_edge_coord_energy_le p y e
  have hk := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (weight b))
    (sum_square_bound a z ha hz)
  rw [← mul_mul_mul_comm] at hk
  have hp := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p (D p x y)) hk
  have hb := h w hw
  change ofQ delta ≤ ((weight b*(a+z))*(weight b*(a+z))) * E p (D p x y) at hb
  change _ ≤ energyFactor b * E p (D p x y)
  rw [mul_comm (E p (D p x y)) ((weight b*(a+z))*(weight b*(a+z))),
      mul_comm (E p (D p x y)) ((weight b*weight b)*(two*two))] at hp
  exact TreeR.le_trans hb hp

end LocalStar.Rootless.FiniteSuccessorFloor
