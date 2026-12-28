import ChordRateMatching
import FiniteCountEmbedding
import Phase3_0008.LinearSeries

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.CountGeneratorBank
open ChordGenerator ChordGeneratorBank ChordGeneratorRate ChordRateMatching
open ParallelClockWord ParallelClockEnergy PolyId
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "X" => ffFoilAdjacentChart
local notation "a" => PE.var o
local notation "b" => PE.var (s o)
local notation "c" => PE.var (s (s o))
local notation "d" => PE.var (s (s (s o)))
local notation "twoF" => ((𝟙 : F)+𝟙)
local notation "P" => r249P

def countRate (n : Q) (j : TreeN) : F := ofQ (FiniteCountEmbedding.rescaledCount n j)
def countCap (n : Q) : F := rateCap n + ofQ (inv n)
def totalCap (n : Q) : F := twoF*(windowCap n + countCap n*countCap n)

theorem chosen_count_rate (ref k : TreeN) (rp : Child (r248Arity ref)) (kp : Child (r248Arity k))
    (n : Q) (j : TreeN) (hn : 𝟙 ≤ n) (hr : P ref = n*n)
    (hk : n*n*n ≤ P k*P k)
    (he₁ : (n*n)*inv (P k) ≤ FiniteCountEmbedding.rescaledCount n j)
    (he₂ : FiniteCountEmbedding.rescaledCount n j + -((n*n)*inv (P k)) ≤ inv n) :
    rate ref k + -countRate n j ≤ countCap n ∧ countRate n j + -rate ref k ≤ countCap n := by
  have h := growing_rate_bound ref k rp kp n hn hr hk
  have h₀ : ratio ref k ≤ countRate n j := by
    unfold ratio countRate c109T
    rw [hr]
    exact ofQ_le_ofQ he₁
  have h₁ : countRate n j + -ratio ref k ≤ ofQ (inv n) := by
    unfold ratio countRate c109T
    rw [hr,← ofQ_neg,← ofQ_add]
    exact ofQ_le_ofQ he₂
  have h₂ : (𝟘 : F) ≤ ofQ (inv n) := ofQ_le_ofQ
    (TOField.le_of_lt (TOField.inv_pos (TOField.lt_of_lt_of_le TOField.zero_lt_one hn)))
  have h₃ : ratio ref k + -countRate n j ≤ ofQ (inv n) := by
    have hh := TreeR.add_le_add_right (-countRate n j) h₀
    rw [add_neg_cancel] at hh
    exact TreeR.le_trans hh h₂
  have ha := TreeR.add_le_add h.1 h₃
  have hb := TreeR.add_le_add h.2 h₁
  have ea : rate ref k + -ratio ref k + (ratio ref k + -countRate n j) =
      rate ref k + -countRate n j :=
    polyCheck_sound (ρ := lookup [rate ref k,ratio ref k,countRate n j]) (show
      polyCheck ((a + -b)+(b + -c)) (a + -c) = true by decide +kernel)
  have eb : ratio ref k + -rate ref k + (countRate n j + -ratio ref k) =
      countRate n j + -rate ref k :=
    polyCheck_sound (ρ := lookup [rate ref k,ratio ref k,countRate n j]) (show
      polyCheck ((b + -a)+(c + -b)) (c + -a) = true by decide +kernel)
  rw [ea] at ha
  rw [eb] at hb
  exact ⟨ha,hb⟩

theorem actual_count_choice (ref : TreeN) (rp : Child (r248Arity ref)) (n : Q)
    (j : TreeN) (hn : 𝟙 < n) (hr : P ref = n*n)
    (hj : TreeN.PathLT o j)
    (hw : FiniteCountEmbedding.rescaledCount n j * FiniteCountEmbedding.rescaledCount n j ≤ n) :
    ∃ k : TreeN, r248Arity k = FiniteCountEmbedding.roundedArity (n*n)
      (FiniteCountEmbedding.rescaledCount n j) ∧ n*n*n ≤ P k*P k ∧
      ∀ _kp : Child (r248Arity k),
        rate ref k + -countRate n j ≤ countCap n ∧ countRate n j + -rate ref k ≤ countCap n := by
  obtain ⟨k,ha,hlo,hhi,hk⟩ := FiniteCountEmbedding.actual_rescaled_count_window n j hn hj hw
  change (n*n)*inv (P k) ≤ _ at hlo
  change _ + -((n*n)*inv (P k)) ≤ _ at hhi
  change n*n*n ≤ P k*P k at hk
  exact ⟨k,ha,hk,fun kp => chosen_count_rate ref k rp kp n j (TOField.le_of_lt hn) hr hk hlo hhi⟩

private theorem signed_square (x y k : F) (h₁ : x + -y ≤ k) (h₂ : y + -x ≤ k) :
    (x + -y)*(x + -y) ≤ k*k := by
  let v := x + -y
  have ha := c109_sub_nonneg_of_le h₁
  have hb := c109_sub_nonneg_of_le h₂
  have he : k + -(y + -x) = k+v :=
    polyCheck_sound (ρ := lookup [k,x,y]) (show polyCheck (a + -(c + -b)) (a+(b + -c)) = true by decide +kernel)
  rw [he] at hb
  have hh := c109_mul_nonneg ha hb
  have hf : (k + -v)*(k+v) = k*k + -(v*v) :=
    polyCheck_sound (ρ := lookup [k,v]) (show polyCheck ((a + -b)*(a+b)) (a*a + -(b*b)) = true by decide +kernel)
  change (𝟘 : F) ≤ (k + -v)*(k+v) at hh
  rw [hf] at hh
  exact c109_le_of_sub_nonneg hh

private theorem scaled_chain (p : N) (x y z : H p) (r : F) :
    S p r (D p x z) = A p (S p r (D p x y)) (S p r (D p y z)) := by
  apply omegaHaarCompletion_pair_ext p
  intro w
  simp only [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_right]
  exact polyCheck_sound (ρ := lookup [r,B p w x,B p w y,B p w z]) (show
    polyCheck (a*(b + -d)) (a*(b + -c)+a*(c + -d)) = true by decide +kernel)

private theorem scale_euler_gap (p : N) (ref k : TreeN) (c' : Child (r248Arity k))
    (rp : Child (r248Arity ref)) (x y e : F) :
    E p (S p (reciprocalTick ref) (D p (X p k c' (x+tick k*y) (y + -(tick k*x)))
      (X p k c' (x+(tick ref*e)*y) (y + -((tick ref*e)*x))))) =
      (rate ref k + -e)*(rate ref k + -e)*(x*x+y*y) := by
  rw [omegaHaarCompletion_energy_scale,chart_distance]
  let r := reciprocalTick ref
  let h := tick k
  let t := tick ref
  let z := PE.var (s (s (s (s o))))
  let w := PE.var (s (s (s (s (s o)))))
  have he : (r*r)*(((x+h*y) + -(x+(t*e)*y))*((x+h*y) + -(x+(t*e)*y))+
        ((y + -(h*x)) + -(y + -((t*e)*x)))*((y + -(h*x)) + -(y + -((t*e)*x)))) =
      ((r*h + -((r*t)*e))*(r*h + -((r*t)*e)))*(x*x+y*y) :=
    polyCheck_sound (ρ := lookup [r,h,t,e,x,y]) (show
      polyCheck ((a*a)*(((z+b*w) + -(z+(c*d)*w))*((z+b*w) + -(z+(c*d)*w))+
        ((w + -(b*z)) + -(w + -((c*d)*z)))*((w + -(b*z)) + -(w + -((c*d)*z)))))
        ((a*b + -((a*c)*d))*(a*b + -((a*c)*d))*(z*z+w*w)) = true by decide +kernel)
  rw [he,reciprocal_tick ref rp,one_mul]
  rfl

theorem local_count_generator (p : N) (ref k : TreeN) (rp : Child (r248Arity ref))
    (kp : Child (r248Arity k)) (x y : F) (n : Q) (j : TreeN)
    (hn : 𝟘 < n) (hr : P ref = n*n) (hk : n*n*n ≤ P k*P k)
    (h₁ : rate ref k + -countRate n j ≤ countCap n)
    (h₂ : countRate n j + -rate ref k ≤ countCap n) :
    E p (S p (reciprocalTick ref) (D p (doubleResponse p k kp (X p k kp x y))
      (X p k kp (x+(tick ref*countRate n j)*y) (y + -((tick ref*countRate n j)*x))))) ≤
      totalCap n * (x*x+y*y) := by
  let z := X p k kp (x+tick k*y) (y + -(tick k*x))
  let w := X p k kp (x+(tick ref*countRate n j)*y) (y + -((tick ref*countRate n j)*x))
  let v := doubleResponse p k kp (X p k kp x y)
  let r := reciprocalTick ref
  have hchain := scaled_chain p v z w r
  change E p (S p r (D p v w)) ≤ _
  rw [hchain]
  apply TreeR.le_trans (p3h_energy_add_bound p _ _)
  have hf : E p (S p r (D p v z)) = coefficient r k*(x*x+y*y) := by
    unfold v z doubleResponse
    rw [omegaHaarCompletion_energy_scale,actual_tangent_defect]
    unfold coefficient
    exact polyCheck_sound (ρ := lookup [r,tick k,twoF*twoF*ofQ (ffGapAdjacent k),x*x+y*y]) (show
      polyCheck ((a*a)*((b*b)*c*d)) ((a*b)*(a*b)*c*d) = true by decide +kernel)
  rw [hf]
  have hu : (𝟘 : F) ≤ x*x+y*y := by
    rw [← ff_foil_adjacent_chart_pair p k kp x y x y,omegaHaarCompletion_pair_self]
    exact omegaHaarCompletion_energy_nonneg p _
  have h₃ := growing_coefficient ref k rp kp n hn hr hk
  have h₄ := signed_square _ _ _ h₁ h₂
  have h₅ : E p (S p r (D p z w)) =
    (rate ref k + -countRate n j)*(rate ref k + -countRate n j)*(x*x+y*y) :=
      scale_euler_gap p ref k kp rp x y _
  rw [h₅]
  have hleft := TreeR.mul_le_mul_of_nonneg_left hu h₃
  rw [mul_comm (x*x+y*y),mul_comm (x*x+y*y)] at hleft
  have hright := TreeR.mul_le_mul_of_nonneg_left hu h₄
  rw [mul_comm (x*x+y*y),mul_comm (x*x+y*y)] at hright
  have hsum := TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hleft)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hright)
  unfold totalCap
  change twoF*(coefficient r k*(x*x+y*y)) + twoF*((rate ref k + -countRate n j)*(rate ref k + -countRate n j)*(x*x+y*y)) ≤ _
  have he : twoF*(windowCap n*(x*x+y*y))+twoF*((countCap n*countCap n)*(x*x+y*y)) =
      (twoF*(windowCap n+countCap n*countCap n))*(x*x+y*y) :=
      polyCheck_sound (ρ := lookup [windowCap n,countCap n,x*x+y*y]) (show
        polyCheck ((PE.one+PE.one)*(a*c)+(PE.one+PE.one)*((b*b)*c))
          (((PE.one+PE.one)*(a+b*b))*c) = true by decide +kernel)
  rw [← he]
  exact hsum

theorem common_count_generator (p u : N) (bs : List Block) (hs : separated bs)
    (f g : Block → H p) (ref : TreeN) (rp : Child (r248Arity ref)) (n : Q)
    (hn : 𝟘 < n) (hr : P ref = n*n)
    (h : ∀ b' ∈ bs, ∃ (i k j : TreeN) (kp : Child (r248Arity k)) (x y : F),
      b' = actualBlock u i k kp ∧
      f b' = chartAt p u i k kp x y ∧
      g b' = chartAt p u i k kp (x+(tick ref*countRate n j)*y)
        (y + -((tick ref*countRate n j)*x)) ∧
      n*n*n ≤ P k*P k ∧
      rate ref k + -countRate n j ≤ countCap n ∧ countRate n j + -rate ref k ≤ countCap n) :
    E p (S p (reciprocalTick ref) (D p (run p bs (bank p f bs)) (bank p g bs))) ≤
      totalCap n * E p (bank p f bs) := by
  apply common_scaled_bank p bs hs f g
  · intro b' hb
    obtain ⟨i,k,j,kp,x,y,he,hf,hg,hk,h₁,h₂⟩ := h b' hb
    rw [hf,he]
    exact chart_enclosed p u i k kp x y
  · intro b' hb
    obtain ⟨i,k,j,kp,x,y,he,hf,hg,hk,h₁,h₂⟩ := h b' hb
    rw [hg,he]
    exact chart_enclosed p u i k kp _ _
  · intro b' hb
    obtain ⟨i,k,j,kp,x,y,he,hf,hg,hk,h₁,h₂⟩ := h b' hb
    rw [hf,hg,he,chartAt_energy]
    let v := siblingRoot u i
    let z := X v k kp x y
    let w := X v k kp (x+(tick ref*countRate n j)*y) (y + -((tick ref*countRate n j)*x))
    change E p (S p (reciprocalTick ref) (D p
      (omegaHaarCompletion_responseIterate p (r249Base v k) (r249Deep v k (s k) [kp])
        (s TreeN.one) (omegaHaarCompletion_rebase v p z)) (omegaHaarCompletion_rebase v p w))) ≤ _
    rw [← omegaHaarCompletion_responseIterate_rebase,← omegaHaarCompletion_rebase_difference,
      ← omegaHaarCompletion_rebase_scale,omegaHaarCompletion_energy_rebase]
    exact local_count_generator v ref k rp kp x y n j hn hr hk h₁ h₂

theorem chartAt_euler (p u : N) (i k : TreeN) (kp : Child (r248Arity k)) (x y h e : F) :
    chartAt p u i k kp (x+(h*e)*y) (y + -((h*e)*x)) =
      A p (chartAt p u i k kp x y) (S p h (chartAt p u i k kp (e*y) (-(e*x)))) := by
  unfold chartAt
  rw [← omegaHaarCompletion_rebase_scale,← omegaHaarCompletion_rebase_add]
  congr 1
  apply omegaHaarCompletion_pair_ext
  intro z
  let v := siblingRoot u i
  let w := r249Eta v k [kp]
  let j := ffFoilAdjacentJ v k kp w
  change B v z (A v (S v (x+(h*e)*y) w) (S v (y + -((h*e)*x)) j)) =
    B v z (A v (A v (S v x w) (S v y j)) (S v h (A v (S v (e*y) w) (S v (-(e*x)) j))))
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  let r := PE.var (s (s (s (s o))))
  let t := PE.var (s (s (s (s (s o)))))
  exact polyCheck_sound (ρ := lookup [x,y,h,e,B v z w,B v z j]) (show
    polyCheck ((a+(c*d)*b)*r+(b + -((c*d)*a))*t)
      ((a*r+b*t)+c*((d*b)*r+(-(d*a))*t)) = true by decide +kernel)

private theorem bank_euler (p : N) (f v g : Block → H p) (bs : List Block) (h : F)
    (he : ∀ b' ∈ bs, g b' = A p (f b') (S p h (v b'))) :
    bank p g bs = A p (bank p f bs) (S p h (bank p v bs)) := by
  induction bs with
  | nil =>
    rw [bank,bank,bank]
    apply omegaHaarCompletion_pair_ext p
    intro t
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_zero_right,mul_zero,add_zero]
  | cons b' bs ih =>
    rw [bank,bank,bank,he b' (List.mem_cons_self ..),ih (fun c' hc => he c' (List.mem_cons_of_mem _ hc))]
    apply omegaHaarCompletion_pair_ext p
    intro t
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
    exact polyCheck_sound (ρ := lookup [B p t (f b'),h,B p t (v b'),B p t (bank p f bs),B p t (bank p v bs)]) (show
      polyCheck ((a+b*c)+(d+b*PE.var (s (s (s (s o))))))
        ((a+d)+b*(c+PE.var (s (s (s (s o)))))) = true by decide +kernel)

theorem bank_difference_quotient (p : N) (bs : List Block) (f v g : Block → H p)
    (r h : F) (hr : r*h = 𝟙)
    (he : ∀ b' ∈ bs, g b' = A p (f b') (S p h (v b'))) :
    D p (S p r (D p (run p bs (bank p f bs)) (bank p f bs))) (bank p v bs) =
      S p r (D p (run p bs (bank p f bs)) (bank p g bs)) := by
  rw [bank_euler p f v g bs h he]
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right]
  let u := B p z (run p bs (bank p f bs))
  let w := B p z (bank p f bs)
  let t := B p z (bank p v bs)
  have h' : r*(u + -(w+h*t)) = r*(u + -w) + -((r*h)*t) :=
    polyCheck_sound (ρ := lookup [r,u,w,h,t]) (show
      polyCheck (a*(b + -(c+d*PE.var (s (s (s (s o)))))))
        (a*(b + -c) + -((a*d)*PE.var (s (s (s (s o)))))) = true by decide +kernel)
  change r*(u + -w) + -t = _
  rw [h',hr,one_mul]

theorem common_count_difference_quotient (p u : N) (bs : List Block) (hs : separated bs)
    (f v g : Block → H p) (ref : TreeN) (rp : Child (r248Arity ref)) (n : Q)
    (hn : 𝟘 < n) (hr : P ref = n*n)
    (h : ∀ b' ∈ bs, ∃ (i k j : TreeN) (kp : Child (r248Arity k)) (x y : F),
      b' = actualBlock u i k kp ∧
      f b' = chartAt p u i k kp x y ∧
      v b' = chartAt p u i k kp (countRate n j*y) (-(countRate n j*x)) ∧
      g b' = chartAt p u i k kp (x+(tick ref*countRate n j)*y)
        (y + -((tick ref*countRate n j)*x)) ∧
      n*n*n ≤ P k*P k ∧
      rate ref k + -countRate n j ≤ countCap n ∧ countRate n j + -rate ref k ≤ countCap n) :
    E p (D p (S p (reciprocalTick ref) (D p (run p bs (bank p f bs)) (bank p f bs)))
      (bank p v bs)) ≤ totalCap n * E p (bank p f bs) := by
  have he : ∀ b' ∈ bs, g b' = A p (f b') (S p (tick ref) (v b')) := by
    intro b' hb
    obtain ⟨i,k,j,kp,x,y,he,hf,hv,hg,hk,h₁,h₂⟩ := h b' hb
    rw [hf,hv,hg,chartAt_euler]
  rw [bank_difference_quotient p bs f v g _ _ (reciprocal_tick ref rp) he]
  apply common_count_generator p u bs hs f g ref rp n hn hr
  intro b' hb
  obtain ⟨i,k,j,kp,x,y,he,hf,hv,hg,hk,h₁,h₂⟩ := h b' hb
  exact ⟨i,k,j,kp,x,y,he,hf,hg,hk,h₁,h₂⟩

end LocalStar.Rootless.CountGeneratorBank
