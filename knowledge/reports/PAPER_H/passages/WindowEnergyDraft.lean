import EdgeReturnDraft
import OrderBlindDraft
import FiniteEscapeDraft

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.WindowEnergy
open SComplex PolyId

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "t" => omegaRealTwo

def sq (a : F) := a * a

variable (L : List TreeN) (w : TreeN → F)

def avg (x : TreeN → F) := sumRL L (fun i => w i * x i)

def energy (x : TreeN → F) := avg L w (fun i => sq (x i))

def errorAt (x : TreeN → F) (z : F) := energy L w (fun i => x i + -z)

def residual (x : TreeN → F) := errorAt L w x (avg L w x)

local notation "M" => avg L w
local notation "V" => residual L w
local notation "P" => energy L w

theorem distribute (x y : TreeN → F) : M (fun i => x i + y i) = M x + M y := by
  unfold avg
  simp only [left_distrib,sumRL_add]

theorem scale (c : F) (x : TreeN → F) : M (fun i => c * x i) = c * M x := by
  unfold avg
  rw [← sumRL_mul_left]
  apply sumRL_congr
  intro i _
  exact mul_left_comm _ _ _

theorem constant (hn : sumRL L w = 𝟙) (c : F) : M (fun _ => c) = c := by
  unfold avg
  have he : sumRL L (fun i => w i * c) = sumRL L (fun i => c * w i) :=
    sumRL_congr L (fun i _ => mul_comm (w i) c)
  rw [he,sumRL_mul_left,hn,mul_one]

theorem offset (a c : F) : sq (a + -c) + (t*c)*a = sq a + sq c := by
  let x := PE.var o
  let y := PE.var TreeN.one
  have h : polyCheck ((x + -y)*(x + -y) + ((PE.one + PE.one)*y)*x) (x*x+y*y) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [a,c]) h

theorem shift (hn : sumRL L w = 𝟙) (x : TreeN → F) (c : F) :
    errorAt L w x c + (t*c)*M x = P x + sq c := by
  unfold errorAt energy
  rw [← scale L w,← distribute L w,← constant L w hn (sq c),← distribute L w]
  apply sumRL_congr
  intro i _
  exact congrArg (fun z : F => w i * z) (offset (x i) c)

theorem split (hn : sumRL L w = 𝟙) (x : TreeN → F) : P x = V x + sq (M x) := by
  have he := shift L w hn x (M x)
  rw [mul_assoc,omegaRealTwo_mul_eq_add,← add_assoc] at he
  exact CRing.add_right_cancel he.symm

theorem least_squares (hn : sumRL L w = 𝟙) (x : TreeN → F) (c : F) :
    errorAt L w x c = V x + sq (M x + -c) := by
  have h := shift L w hn x c
  rw [split L w hn,add_assoc,← offset,← add_assoc] at h
  exact CRing.add_right_cancel h

theorem unique_fit (hn : sumRL L w = 𝟙) (x : TreeN → F) (c : F) :
    errorAt L w x c ≤ V x ↔ c = M x := by
  rw [least_squares L w hn]
  constructor
  · intro h
    have hg := TreeR.add_le_add_left (V x) (omegaReal_square_nonneg (M x + -c))
    rw [add_zero] at hg
    have he : sq (M x + -c) = 𝟘 :=
      CRing.add_left_cancel ((TreeR.le_antisymm h hg).trans (add_zero _).symm)
    exact ((LocalStar.sub_eq_zero_iff _ _).mp ((omegaReal_square_eq_zero_iff _).mp he)).symm
  · intro he
    rw [he,add_neg_cancel,sq,zero_mul,add_zero]
    exact TreeR.le_refl _

theorem nested (hn : sumRL L w = 𝟙) (J : TreeN → List TreeN) (u x : TreeN → TreeN → F)
    (hj : ∀ i, InL i L → sumRL (J i) (u i) = 𝟙) :
    M (fun i => energy (J i) (u i) (x i)) =
      M (fun i => residual (J i) (u i) (x i)) +
      (V (fun i => avg (J i) (u i) (x i)) + sq (M (fun i => avg (J i) (u i) (x i)))) := by
  rw [← split L w hn]
  unfold energy
  rw [← distribute]
  apply sumRL_congr
  intro i hi
  exact congrArg (fun z : F => w i * z) (split _ _ (hj i hi) (x i))

theorem nonnegative (hw : ∀ i, InL i L → 𝟘 ≤ w i) (x : TreeN → F) : 𝟘 ≤ P x := by
  apply sumRL_nonneg
  intro i hi
  have he := TreeR.mul_le_mul_of_nonneg_left (hw i hi) (omegaReal_square_nonneg (x i))
  rw [mul_zero] at he
  exact he

theorem lower (hw : ∀ i, InL i L → 𝟘 ≤ w i) (hn : sumRL L w = 𝟙)
    (x : TreeN → F) : sq (M x) ≤ P x := by
  have h := TreeR.add_le_add_right (sq (M x))
    (nonnegative L w hw (fun i => x i + -(M x)))
  rw [zero_add] at h
  rw [split L w hn]
  exact h

theorem dominates (x : TreeN → F) (hw : ∀ i, InL i L → 𝟘 ≤ w i) (j : TreeN) (hj : InL j L) :
    w j * sq (x j) ≤ P x := by
  induction L with
  | nil => exact False.elim hj
  | cons i l ih =>
    have ht (a : TreeN) (ha : InL a l) := hw a (Or.inr ha)
    change w j * sq (x j) ≤ w i * sq (x i) + energy l w x
    rcases hj with rfl | hj
    · have he := TreeR.add_le_add_left (w j * sq (x j)) (nonnegative l w ht x)
      rw [add_zero] at he
      exact he
    · have hp := TreeR.mul_le_mul_of_nonneg_left (hw i (Or.inl rfl)) (omegaReal_square_nonneg (x i))
      rw [mul_zero] at hp
      have he := TreeR.add_le_add hp (ih ht hj)
      rw [zero_add] at he
      exact he

theorem flat_iff (hw : ∀ i, InL i L → 𝟘 < w i) (x : TreeN → F) :
    V x = 𝟘 ↔ ∀ i, InL i L → x i = M x := by
  constructor
  · intro h i hi
    have hh := dominates L w (fun j => x j + -M x)
      (fun j hj => TreeR.le_of_lt (hw j hj)) i hi
    change w i * sq (x i + -M x) ≤ V x at hh
    rw [h] at hh
    have hp := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (hw i hi))
      (omegaReal_square_nonneg (x i + -M x))
    rw [mul_zero] at hp
    apply (LocalStar.sub_eq_zero_iff _ _).mp
    apply (omegaReal_square_eq_zero_iff _).mp
    apply TreeR.mul_left_cancel_of_ne (r171Positive_ne_zero _ (hw i hi))
    rw [mul_zero]
    exact TreeR.le_antisymm hh hp
  · intro h
    apply sumRL_eq_zero
    intro i hi
    change w i * sq (x i + -M x) = 𝟘
    rw [h i hi,add_neg_cancel,sq,zero_mul,mul_zero]

theorem unequal (hw : ∀ i, InL i L → 𝟘 < w i) (x : TreeN → F)
    {i j : TreeN} (hi : InL i L) (hj : InL j L) (h : x i ≠ x j) :
    V x ≠ 𝟘 := by
  intro he
  have ha := (flat_iff L w hw x).mp he
  exact h ((ha i hi).trans (ha j hj).symm)

theorem translate (hn : sumRL L w = 𝟙) (x : TreeN → F) (z : F) :
    V (fun i => x i + z) = V x := by
  unfold residual
  rw [distribute,constant L w hn]
  unfold errorAt
  simp only [neg_add,add_add_add_comm (x _) z,add_neg_cancel,add_zero]

theorem square_sum (x y : TreeN → F) :
    P (fun i => x i + y i) = P x + P y + (M (fun i => x i * y i) + M (fun i => x i * y i)) := by
  unfold energy
  rw [← distribute,← distribute,← distribute]
  apply sumRL_congr
  intro i _
  apply congrArg (fun z : F => w i * z)
  let a := PE.var o
  let b := PE.var TreeN.one
  have h : polyCheck ((a+b)*(a+b)) ((a*a+b*b)+(a*b+a*b)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [x i,y i]) h

theorem energy_scale (x : TreeN → F) (c : F) :
    P (fun i => c * x i) = sq c * P x := by
  unfold energy
  rw [← scale L w]
  apply sumRL_congr
  intro i _
  apply congrArg (fun z : F => w i * z)
  change c * x i * (c * x i) = c*c * (x i*x i)
  rw [mul_assoc c (x i),mul_left_comm (x i),← mul_assoc]

section Physical

open OrderBlind EdgeReturn OtherRoot

variable (p : N) (k m l : TreeN) (i : Child (r248Arity k))

local notation "G" => twice p (omegaStep o p i.idx) m l
local notation "T" => block p k m
local notation "X" => root p k i

def forward (n : TreeN) :=
  signal p k i (UnaryPath.iterate (fun z => G (T z)) n X)

def backward (n : TreeN) :=
  signal p k i (UnaryPath.iterate (fun z => T (G z)) n X)

local notation "a" => forward p k m l i
local notation "b" => backward p k m l i

theorem same_trace : a = b := by
  funext n
  unfold forward backward signal
  rw [omegaHaarCompletion_pair_comm p X,omegaHaarCompletion_pair_comm p X]
  exact (OrderBlind.same p T G X (lower_fixes p p i.idx m l)
    (fun y z => by unfold twice; rw [move_pair,move_pair]) n).symm

theorem changed (hk : TreeN.PathLT k m) : a TreeN.one ≠ a o := by
  rw [same_trace]
  change signal p k i (T (G X)) ≠ signal p k i X
  rw [show G X = X from lower_fixes p p i.idx m l]
  intro he
  exact changes p k m i hk ((LocalStar.sub_eq_zero_iff _ _).mpr he)

theorem paired_residual (hk : TreeN.PathLT k m) (hw : ∀ j, InL j L → 𝟘 < w j)
    (h₀ : InL o L) (h₁ : InL TreeN.one L) : V a = V b ∧ V a ≠ 𝟘 :=
  ⟨congrArg (residual L w) (same_trace p k m l i),
    unequal L w hw _ h₁ h₀ (changed p k m l i hk)⟩

end Physical

theorem uniform_cross (c : F) (x y : TreeN → F) :
    sq (avg L (fun _ => c) (fun i => x i * y i)) ≤
      energy L (fun _ => c) x * energy L (fun _ => c) y := by
  unfold energy avg sq
  rw [sumRL_mul_left,sumRL_mul_left,sumRL_mul_left]
  have h := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg c)
    (r61C_sumRL_cauchySchwarz x y L)
  have hs (a b : F) : c*a*(c*b) = c*c*(a*b) := by
    rw [mul_assoc c a,mul_left_comm a,← mul_assoc]
  rw [hs,hs]
  exact h

theorem squeeze (x b : TreeN → F) (h : ∀ n, sq (x n) ≤ b n)
    (hz : TreeR.ConvergesTo b 𝟘) : TreeR.ConvergesTo x 𝟘 := by
  intro k
  obtain ⟨j,hj⟩ := hz (k+k)
  refine ⟨j,fun n hn => ?_⟩
  have he := TreeR.le_trans (h n) (hj n hn).1
  rw [zero_add,eps_add,ofQ_mul] at he
  have hp := TreeR.zero_lt_ofQ_eps (K := QStar) k
  constructor
  · rw [zero_add]
    exact FiniteEscape.scalar _ _ hp he
  · have hh := FiniteEscape.scalar (-(x n)) _ hp (by rw [neg_mul,mul_neg,neg_neg]; exact he)
    have ht := TreeR.add_le_add_left (x n) hh
    rw [add_neg_cancel] at ht
    exact ht

section Limits

variable (windows : TreeN → List TreeN) (c : TreeN → F)
local notation "A" n => avg (windows n) (fun _ => c n)
local notation "E" n => energy (windows n) (fun _ => c n)
local notation "R" n => residual (windows n) (fun _ => c n)
local notation "C" => TreeR.ConvergesTo
local notation "hQ" => ofQ omegaHalfQ

theorem uniform_limit
    (hn : ∀ n, sumRL (windows n) (fun _ => c n) = 𝟙)
    (hw : ∀ n, 𝟘 ≤ c n)
    (x d : TreeN → TreeN → F) (z : TreeN → F) (v : F)
    (hm : C (fun n => (A n) (x n)) 𝟘)
    (hp : C (fun n => (E n) (x n)) v)
    (hd : C (fun n => (E n) (d n)) 𝟘) :
    C (fun n => (R n) (fun i => (x n i + d n i) + z n)) v := by
  have ha := squeeze (fun n => (A n) (d n)) _ (fun n =>
    lower (windows n) _ (fun _ _ => hw n) (hn n) (d n)) hd
  have hb := TreeR.converges_mul hp hd
  rw [mul_zero] at hb
  have hg := squeeze _ _ (fun n => uniform_cross (windows n) (c n) (x n) (d n)) hb
  have hk := TreeR.converges_add hm ha
  have he := TreeR.converges_add (TreeR.converges_add hp hd) (TreeR.converges_add hg hg)
  have ht := TreeR.converges_add he (TreeR.converges_neg (TreeR.converges_mul hk hk))
  simp only [zero_mul,neg_zero,add_zero] at ht
  have hh (n : TreeN) :
      (R n) (fun i => (x n i + d n i) + z n) =
        ((E n) (x n) + (E n) (d n) +
          ((A n) (fun i => x n i * d n i) + (A n) (fun i => x n i * d n i))) +
        -(((A n) (x n) + (A n) (d n)) * ((A n) (x n) + (A n) (d n))) := by
    rw [translate _ _ (hn n),← square_sum,← distribute,split _ _ (hn n),sq,add_assoc,
      add_neg_cancel,add_zero]
  simp only [hh]
  exact ht

theorem scaled_limit
    (hn : ∀ n, sumRL (windows n) (fun _ => c n) = 𝟙)
    (hw : ∀ n, 𝟘 ≤ c n)
    (x d : TreeN → TreeN → F) (z f : TreeN → F) (a b : F)
    (hf : C f a)
    (hm : C (fun n => (A n) (x n)) 𝟘)
    (hp : C (fun n => (E n) (x n)) b)
    (hd : C (fun n => (E n) (d n)) 𝟘) :
    C (fun n => (R n) (fun i => (f n * x n i + d n i) + z n)) (a*a*b) := by
  apply uniform_limit windows c hn hw (fun n i => f n * x n i) d z _ _ _ hd
  · have hh := TreeR.converges_mul hf hm
    rw [mul_zero] at hh
    simp only [scale]
    exact hh
  · simp only [energy_scale,sq]
    exact TreeR.converges_mul (TreeR.converges_mul hf hf) hp

theorem eighth
    (hn : ∀ n, sumRL (windows n) (fun _ => c n) = 𝟙)
    (hw : ∀ n, 𝟘 ≤ c n)
    (x d : TreeN → TreeN → F) (z f : TreeN → F)
    (hf : C f hQ)
    (hm : C (fun n => (A n) (x n)) 𝟘)
    (hp : C (fun n => (E n) (x n)) hQ)
    (hd : C (fun n => (E n) (d n)) 𝟘) :
    C (fun n => (R n) (fun i => (f n * x n i + d n i) + z n)) (hQ*hQ*hQ) :=
  scaled_limit windows c hn hw x d z f hQ hQ hf hm hp hd

end Limits

end LocalStar.Rootless.WindowEnergy
