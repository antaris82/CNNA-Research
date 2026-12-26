import Phase3_0263.NativePhaseCompare
import TreeAnalysis.CompletenessScope

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.NativePhaseMetric CNNA.NativePhaseLinear CNNA.NativePhaseCayley CNNA.NativePhaseCompare
namespace CNNA.NativePhaseLimit

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "P" => r240Powers
local notation "t" => omegaRealTwo
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "E" => (fun j => ofQ (eps (K := QStar) j))
local notation "S" => CSeq QStar
local notation "Z" => S × S

def referenceReal (x : F) (j : TreeN) : F := (reference x j).1
def PhaseLimit (x l : F) : Prop := ConvergesTo (referenceReal x) l

theorem eps_limit : ConvergesTo E 𝟘 := by
  intro j
  refine ⟨j,fun n hn => ?_⟩
  rw [zero_add]
  exact ⟨ofQ_le_ofQ (eps_le_eps hn),c109_add_nonneg (eps_nonnegR n) (eps_nonnegR j)⟩

theorem scaled_eps_limit (x : F) : ConvergesTo (fun j => x*E j) 𝟘 := by
  have hh := TreeR.converges_mul (omegaRealConverges_constant x) eps_limit
  rw [mul_zero] at hh
  exact hh

theorem dyadic_mod (x : F) (hx : 𝟘 ≤ x) : ∃ j, ∀ k i, TreeN.PathLE (j+k) i → x*E i ≤ E k := by
  obtain ⟨j,hj⟩ := scaled_eps_limit x o
  have hh := (hj j (TreeN.le_refl _)).1
  rw [zero_add,eps_zero,ofQ_one] at hh
  refine ⟨j,fun k i hi => ?_⟩
  have he := TreeR.mul_le_mul_of_nonneg_left hx (ofQ_le_ofQ (eps_le_eps hi))
  rw [eps_add,ofQ_mul,← mul_assoc] at he
  have hf := TreeR.mul_le_mul_of_nonneg_left (eps_nonnegR k) hh
  rw [mul_comm (E k) (x*E j),mul_one] at hf
  exact TreeR.le_trans he hf

theorem eps_half (k : TreeN) : E (s k)+E (s k) = E k := by rw [← ofQ_add,eps_succ_add]

theorem ref_dist (x : F) (hx : 𝟘 ≤ x) (i j : TreeN) :
    dist (reference x i) (reference x j) ≤ ((𝟙+t)*(x*x))*E i+((𝟙+t)*(x*x))*E j := by
  have ha := c109_mul_nonneg hx (eps_nonnegR i)
  have he := compare_reference (phase (x*E i)) (phase_unit _) (twoPow i) (x*E i) x ha hx j
  change dist (reference x i) (reference x j) ≤ _ at he
  rw [count_scaled,add_neg_cancel,absR_zero,add_zero,count_square_scaled] at he
  have h1 := TreeR.mul_le_mul_of_nonneg_left (count_nonneg (twoPow i)) (phase_defect (x*E i) ha)
  rw [count_square_scaled] at h1
  apply TreeR.le_trans he
  have hh := TreeR.add_le_add_right ((x*x+t*(x*x))*E j) (TreeR.add_le_add_right (t*(x*x*E i)) h1)
  apply TreeR.le_trans hh
  have heq : x*x*E i+t*(x*x*E i)+(x*x+t*(x*x))*E j = ((𝟙+t)*(x*x))*E i+((𝟙+t)*(x*x))*E j := by
    let a := PE.var o
    let b := PE.var (s o)
    let c := PE.var (s (s o))
    let d := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [x*x,E i,E j,t]) (show polyCheck (a*b+d*(a*b)+(a+d*a)*c) ((PE.one+d)*a*b+(PE.one+d)*a*c) = true from by decide +kernel)
  rw [heq]
  exact TreeR.le_refl _

theorem reference_cauchy (x : F) (hx : 𝟘 ≤ x) : ∃ μ, RCauchyMod (referenceReal x) μ := by
  obtain ⟨j,hj⟩ := dyadic_mod ((𝟙+t)*(x*x)) (c109_mul_nonneg (c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) omegaRealTwo_nonneg) (c109_mul_self_nonneg x))
  refine ⟨fun k => j+s k,?_⟩
  intro k i m hi hm
  have hh := re_le (reference x i) (reference x m)
  have hd := TreeR.le_trans (ref_dist x hx i m) (TreeR.add_le_add (hj (s k) i hi) (hj (s k) m hm))
  rw [eps_half] at hd
  exact TreeR.le_trans hh (TreeR.add_le_add_left _ hd)

def denName (a : S) : S := addSeq (constSeq 𝟙) (mulSeq a a)
def denPositive (a : S) : PosWit (denName a).seq :=
  ⟨o,o,fun n _ => by
    rw [eps_zero]
    change (𝟙 : QStar) ≤ 𝟙+a.seq n*a.seq n
    have hh := TOField.add_le_add_left (𝟙 : QStar) (LocalStar.mul_self_nonneg (a.seq n))
    rw [add_zero] at hh
    exact hh⟩
def invName (a : S) : S := invSeq (denName a) (denPositive a)

theorem inv_name (a : S) : mkR (invName a) = p3abCircleInv (mkR a) := by
  apply TreeR.inv_unique _ (p3ab_circle_inv_law (mkR a))
  exact mkR_sound (mul_invSeq_equiv (denName a) (denPositive a))

def chartName (a : S) : Z := (mulSeq (addSeq (constSeq 𝟙) (negSeq (mulSeq a a))) (invName a),mulSeq (addSeq a a) (invName a))
def phaseName (a : S) : Z := chartName (mulSeq a (constSeq (eps TreeN.one)))
def eval (z : Z) : C := (mkR z.1,mkR z.2)
def mulName (z w : Z) : Z := (addSeq (mulSeq z.1 w.1) (negSeq (mulSeq z.2 w.2)),addSeq (mulSeq z.2 w.1) (mulSeq z.1 w.2))
def powerName (z : Z) : TreeN → Z
  | [] => (constSeq 𝟙,constSeq 𝟘)
  | _::n => mulName z (powerName z n)

theorem chart_name (a : S) : eval (chartName a) = chart (mkR a) := by
  apply Prod.ext
  · change (ofQ 𝟙 + -(mkR a*mkR a))*mkR (invName a) = p3abCircleD (mkR a)
    rw [ofQ_one,inv_name]
    rfl
  · change (mkR a+mkR a)*mkR (invName a) = -p3abCircleA (mkR a)
    rw [inv_name]
    unfold p3abCircleA
    rw [neg_mul,neg_neg]

theorem phase_name (a : S) : eval (phaseName a) = phase (mkR a) := by
  unfold phaseName
  rw [chart_name]
  rfl

theorem mul_name (z w : Z) : eval (mulName z w) = M (eval z) (eval w) := rfl

theorem power_name (z : Z) (n : TreeN) : eval (powerName z n) = P (eval z) n := by
  induction n with
  | nil =>
    apply Prod.ext
    · exact ofQ_one
    · exact ofQ_zero
  | cons j n ih =>
    cases j
    change eval (mulName z (powerName z n)) = M (eval z) (P (eval z) n)
    rw [mul_name,ih]

def referenceName (a : S) (j : TreeN) : S := (powerName (phaseName (mulSeq a (constSeq (eps j)))) (twoPow j)).1

theorem reference_name (a : S) (j : TreeN) : mkR (referenceName a j) = referenceReal (mkR a) j := by
  change (eval (powerName (phaseName (mulSeq a (constSeq (eps j)))) (twoPow j))).1 = _
  rw [power_name,phase_name]
  rfl

theorem phase_exists (x : F) (hx : 𝟘 ≤ x) : ∃ l, PhaseLimit x l := by
  obtain ⟨μ,hμ⟩ := reference_cauchy x hx
  obtain ⟨a,ha⟩ := TreeR.exists_rep x
  have he : (fun j => mkR (referenceName a j)) = referenceReal x := funext (fun j => by rw [reference_name,ha])
  rw [← he] at hμ
  obtain ⟨l,hl⟩ := tower_limit ⟨referenceName a,μ,hμ⟩
  refine ⟨l,?_⟩
  unfold PhaseLimit
  rw [← he]
  exact hl

theorem phase_unique {x l m : F} (hl : PhaseLimit x l) (hm : PhaseLimit x m) : l = m := TreeR.limit_unique hl hm

theorem phase_square_le {x l : F} (hl : PhaseLimit x l) : l*l ≤ 𝟙 := by
  have hh := TreeR.converges_mul hl hl
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨j,hj⟩ := hh k
  have hg := (unit_coord_bounds (reference x j) (reference_unit x j))
  have hb := r67C_sq_le_of_abs_le (referenceReal x j) 𝟙 hg.1 hg.2.1
  rw [mul_one] at hb
  exact TreeR.le_trans (hj j (TreeN.le_refl _)).2 (TreeR.add_le_add_right _ hb)

end CNNA.NativePhaseLimit
