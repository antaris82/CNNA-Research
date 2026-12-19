import Phase3_0007.SquareSeries
import Rootless_Global.G591HaarFiniteGradientRealization
import ConsolidatedR73.HilbertBridges
-- CL-216 (claim 08b021c63d564728a3514d72c9fe085c): accepted candidate file candidates/CL-216/08b021c63d564728a3514d72c9fe085c/CompletionDynamicsDraft.lean, body verbatim; integrated as native module Phase3_0218.CL216CompletionDynamics.

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless.CompletionDynamics

open Energy Ground FTree

local notation "Node" => OmegaNode TreeN.zero
local notation "Edge" => OmegaOrientedEdge TreeN.zero

structure Packet where
  cut : List Edge
  nodup : NodupL cut
  potential : Node → QStar
  support : ∀ e, ¬ InL e cut → omegaEdgeDrop TreeN.zero potential e = 𝟘

variable (p : Node)

local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "C" => OmegaHaarNamedEnergyCauchy p
local notation "cls" => omegaHaarNamedEnergy_class p
local notation "D" => r73HaarSqDist p
local notation "E" => omegaHaarCompletion_energy p
local notation "pin" => omegaHaarNamedEnergyCompletion_pinned p
local notation "conv" => OmegaHaarCompletionConverges p
local notation "diff" => omegaHaarCompletion_difference p

def name (x : Packet) : C :=
  omegaHaarTruncationNamedSequence p
    (r163FiniteRationalCarrier p x.cut x.potential x.support)
    (r163FiniteRationalTruncation p x.cut x.nodup x.potential x.support)

def realize (x : Packet) : H := cls (name p x)

section
variable (A : OmegaHaarNamedEnergyCauchy p)
local notation "U" => OmegaPinnedRealEnergyCarrier.potential (omegaHaarNamedEnergyLimit p A)
local notation "dataA" => omegaHaarNamedEnergyLimit_truncation p A

def sample (j : TreeN) : Packet where
  cut := OmegaPrimitiveTruncationData.cuts dataA j
  nodup := OmegaPrimitiveTruncationData.nodup dataA j
  potential := omegaPrimitiveTruncationStage p U dataA j
  support := fun e he => omegaRationalPrimitiveTruncation_outside p _ _ _ e he

theorem sample_error (j : TreeN) :
    D (realize p (sample p A j)) (cls A) ≤ TreeR.ofQ (eps (K := QStar) j) := by
  unfold r73HaarSqDist
  apply (omegaHaarCompletion_energy_exact p _).2
  intro a ha
  obtain ⟨F,hF,rfl⟩ := ha
  rw [omegaHaarCompletion_difference_pinned]
  let x := sample p A j
  have he : omegaRealEnergyOn (fun v => (pin (realize p x)).potential v +
      -(pin (cls A)).potential v) F =
      omegaRealEnergyOn (fun v => TreeR.ofQ (x.potential v) + -U v) F := by
    apply omegaRealEnergyOn_eq_of_drops
    intro e
    have hd : omegaRealEdgeDrop (pin (realize p x)).potential e =
        TreeR.ofQ (omegaEdgeDrop TreeN.zero x.potential e) :=
      r163FiniteRationalCompletion_drop p x.cut x.nodup x.potential x.support e
    rw [omegaRealEdgeDrop_sub,omegaRealEdgeDrop_sub,omegaRealEdgeDrop_ofQ,hd]
    rfl
  rw [he]
  exact TreeR.le_trans ((omegaPrimitiveTruncationStage_error p U dataA j).2 F hF)
    (TreeR.ofQ_le_ofQ (Energy.epsq_le_eps j))

theorem sample_converges : conv (fun n => realize p (sample p A n)) (cls A) := by
  apply (r73_haarConverges_iff_sqDist p _ _).mpr
  intro k
  refine ⟨k,fun n hn => ?_⟩
  rw [p3g_sqdist_symm]
  exact TreeR.le_trans (sample_error p A n) (TreeR.ofQ_le_ofQ (eps_le_eps hn))

end

private theorem triangle (X Y W : H) : D X Y ≤ omegaRealTwo * D X W + omegaRealTwo * D Y W := by
  unfold r73HaarSqDist
  apply (omegaHaarCompletion_energy_exact p (diff X Y)).2
  intro a ha
  obtain ⟨F,hF,rfl⟩ := ha
  rw [omegaHaarCompletion_difference_pinned]
  have ht := omegaRealEnergyOn_difference_triangle (pin X).potential
    (pin Y).potential (pin W).potential F
  rw [← omegaHaarCompletion_difference_pinned p X W,← omegaHaarCompletion_difference_pinned p Y W] at ht
  exact TreeR.le_trans ht (TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
      ((omegaHaarCompletion_energy_exact p (diff X W)).1 _ ⟨F,hF,rfl⟩))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
      ((omegaHaarCompletion_energy_exact p (diff Y W)).1 _ ⟨F,hF,rfl⟩)))

private theorem energy_limit (V : TreeN → H) (L : H) (h : conv V L) :
    TreeR.ConvergesTo (fun n => E (V n)) (E L) := by
  induction L using Quotient.ind with
  | _ A =>
    exact omegaPinnedRealStrong_supData_energy_converges
      (fun n => pin (V n)) (omegaHaarNamedEnergyLimit p A) h
      (fun n => E (V n)) (fun n => omegaHaarCompletion_energy_exact p (V n))
      (omegaPrimitiveTruncation_supData p _ (omegaHaarNamedEnergyLimit_truncation p A))

theorem distance_limit (V W : TreeN → H) (L M : H) (h : conv V L) (g : conv W M) :
    TreeR.ConvergesTo (fun n => D (V n) (W n)) (D L M) := by
  apply energy_limit p (fun n => diff (V n) (W n)) (diff L M)
  unfold OmegaHaarCompletionConverges omegaHaarCompletion_difference
  simp only [omegaHaarCompletion_add_pinned,omegaHaarCompletion_neg_pinned]
  exact omegaPinnedRealStrongConverges_sub (fun n => pin (V n)) (fun n => pin (W n)) (pin L) (pin M) h g

private theorem eq_of_bound (X Y Z : H) (h : D X Y ≤ D Z Z) : X = Y := by
  unfold r73HaarSqDist at h
  rw [(omegaHaarCompletion_difference_zero_iff p Z Z).mpr rfl,
    (omegaHaarCompletion_energy_zero_iff p _).mpr (omegaHaarCompletion_zero_pinned p)] at h
  apply (omegaHaarCompletion_difference_zero_iff p X Y).mp
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_zero_pinned]
  exact (omegaHaarCompletion_energy_zero_iff p _).mp
    (TreeR.le_antisymm h (omegaHaarCompletion_energy_nonneg p _))

def Stable (T : H → H) : Prop := ∀ X Y, D (T X) (T Y) ≤ D X Y

def Compatible (f : Packet → C) : Prop :=
  ∀ x y, D (cls (f x)) (cls (f y)) ≤ D (realize p x) (realize p y)

def modulus (k : TreeN) := TreeN.succ (TreeN.succ k)

variable (f : Packet → OmegaHaarNamedEnergyCauchy p) (hf : Compatible p f)
include hf

theorem image_cauchy (A : C) :
    OmegaPinnedRealEnergyCauchy
      (fun n => omegaHaarNamedEnergyLimit p (f (sample p A n))) modulus := by
  apply (r73_haarCauchy_iff_sqDist p (fun n => cls (f (sample p A n))) modulus).mpr
  intro k n m hn hm
  have hb (j : TreeN) (hj : TreeN.PathLE (modulus k) j) :=
    TreeR.le_trans (sample_error p A j) (TreeR.ofQ_le_ofQ (eps_le_eps hj))
  apply TreeR.le_trans (hf _ _)
  apply TreeR.le_trans (triangle p _ _ (cls A))
  rw [← omegaRealFourEps_shift k]
  exact TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hb n hn))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hb m hm))

def liftName (hf : Compatible p f) (A : C) : C :=
  omegaHaarNamedDiagonal p (fun n => f (sample p A n)) modulus (image_cauchy p f hf A)

theorem lift_limit (A : C) :
    conv (fun n => cls (f (sample p A n))) (cls (liftName p f hf A)) :=
  omegaHaarNamedDiagonal_strong p _ modulus (image_cauchy p f hf A)

theorem lift_stable (A B : C) :
    D (cls (liftName p f hf A)) (cls (liftName p f hf B)) ≤ D (cls A) (cls B) :=
  omegaConverges_le_of_pointwise _ _ _ _
    (distance_limit p _ _ _ _ (lift_limit p f hf A) (lift_limit p f hf B))
    (distance_limit p _ _ _ _ (sample_converges p A) (sample_converges p B))
    (fun _ => hf _ _)

theorem lift_respects (A B : C) (h : cls A = cls B) :
    cls (liftName p f hf A) = cls (liftName p f hf B) := by
  have hd := lift_stable p f hf A B
  rw [h] at hd
  exact eq_of_bound p _ _ _ hd

def extend (hf : Compatible p f) : H → H :=
  Quotient.lift (fun A => cls (liftName p f hf A))
    (fun A B h => lift_respects p f hf A B (Quotient.sound h))

theorem extend_stable : Stable p (extend p f hf) := by
  intro X Y
  induction X using Quotient.ind with
  | _ A =>
    induction Y using Quotient.ind with
    | _ B => exact lift_stable p f hf A B

theorem extend_exact (x : Packet) : extend p f hf (realize p x) = cls (f x) := by
  apply omegaHaarCompletion_limit_unique p _ _ _ (lift_limit p f hf (name p x))
  apply (r73_haarConverges_iff_sqDist p _ _).mpr
  intro k
  refine ⟨k,fun n hn => ?_⟩
  rw [p3g_sqdist_symm]
  exact TreeR.le_trans (hf _ _) (TreeR.le_trans (sample_error p (name p x) n)
    (TreeR.ofQ_le_ofQ (eps_le_eps hn)))

omit hf in
theorem stable_converges (T : H → H) (hT : Stable p T) (X : TreeN → H) (L : H)
    (hX : conv X L) : conv (fun n => T (X n)) (T L) := by
  apply (r73_haarConverges_iff_sqDist p _ _).mpr
  intro k
  obtain ⟨N,hN⟩ := (r73_haarConverges_iff_sqDist p X L).mp hX k
  exact ⟨N,fun n hn => TreeR.le_trans (hT _ _) (hN n hn)⟩

theorem extend_unique (T : H → H)
    (hc : ∀ X L, conv X L → conv (fun n => T (X n)) (T L))
    (he : ∀ x, T (realize p x) = cls (f x)) : T = extend p f hf := by
  funext X
  induction X using Quotient.ind with
  | _ A =>
    have h := hc _ _ (sample_converges p A)
    have hseq : (fun n => T (realize p (sample p A n))) = (fun n => cls (f (sample p A n))) :=
      funext (fun n => he (sample p A n))
    rw [hseq] at h
    exact omegaHaarCompletion_limit_unique p _ _ _ h (lift_limit p f hf A)

omit hf in
theorem compatible_iff_extension :
    Compatible p f ↔ ∃ T : H → H, Stable p T ∧ (∀ x, T (realize p x) = cls (f x)) ∧
      ∀ V : H → H, (∀ X L, conv X L → conv (fun n => V (X n)) (V L)) →
        (∀ x, V (realize p x) = cls (f x)) → V = T := by
  constructor
  · intro h
    exact ⟨extend p f h,extend_stable p f h,extend_exact p f h,extend_unique p f h⟩
  · intro h x y
    obtain ⟨T,hT,he,_⟩ := h
    rw [← he x,← he y]
    exact hT _ _

theorem extend_isometry
    (he : ∀ x y, D (realize p x) (realize p y) ≤ D (cls (f x)) (cls (f y))) (X Y : H) :
    D (extend p f hf X) (extend p f hf Y) = D X Y := by
  apply TreeR.le_antisymm (extend_stable p f hf X Y)
  induction X using Quotient.ind with
  | _ A =>
    induction Y using Quotient.ind with
    | _ B =>
      exact omegaConverges_le_of_pointwise _ _ _ _
        (distance_limit p _ _ _ _ (sample_converges p A) (sample_converges p B))
        (distance_limit p _ _ _ _ (lift_limit p f hf A) (lift_limit p f hf B))
        (fun _ => he _ _)

omit hf

def run {α : Type} (T : α → α) (x : α) : TreeN → α
  | [] => x
  | _ :: n => T (run T x n)

theorem run_stable (T : H → H) (hT : Stable p T) (n : TreeN) :
    Stable p (fun X => run T X n) := by
  intro X Y
  induction n with
  | nil => exact TreeR.le_refl _
  | cons _ n ih => exact TreeR.le_trans (hT _ _) ih

section
variable (s : Packet → Packet)
local notation "out" => (fun x => name p (s x))
variable (hs : Compatible p (fun x => name p (s x)))

include hs

theorem run_exact (x : Packet) (n : TreeN) :
    run (extend p out hs) (realize p x) n = realize p (run s x n) := by
  induction n with
  | nil => rfl
  | cons _ n ih =>
    rw [run,ih,run]
    exact extend_exact p out hs _

theorem run_uniform_error (A : C) (j n : TreeN) :
    D (realize p (run s (sample p A j) n)) (run (extend p out hs) (cls A) n) ≤
      TreeR.ofQ (eps (K := QStar) j) := by
  rw [← run_exact p s hs]
  exact TreeR.le_trans (run_stable p _ (extend_stable p out hs) n _ _) (sample_error p A j)

end

section
variable {I : Type} (src : I → OmegaHaarNamedEnergyCompletion p)
  (dst : I → OmegaHaarNamedEnergyCauchy p)

def CrossBound : Prop := ∀ i j, D (cls (dst i)) (cls (dst j)) ≤ D (src i) (src j)

theorem cross_same_input (h : CrossBound p src dst) (i j : I) (e : src i = src j) :
    cls (dst i) = cls (dst j) := by
  have hb := h i j
  rw [e] at hb
  exact eq_of_bound p _ _ _ hb

theorem regional_extension_iff (cover : Packet → I) (hc : ∀ x, src (cover x) = realize p x) :
    CrossBound p src dst ↔ ∃ T : H → H, Stable p T ∧ (∀ i, T (src i) = cls (dst i)) ∧
      ∀ V : H → H, (∀ X L, conv X L → conv (fun n => V (X n)) (V L)) →
        (∀ i, V (src i) = cls (dst i)) → V = T := by
  constructor
  · intro h
    let g := fun x => dst (cover x)
    have hg : Compatible p g := by
      intro x y
      rw [← hc x,← hc y]
      exact h _ _
    refine ⟨extend p g hg,extend_stable p g hg,?_,?_⟩
    · intro i
      have agree (A : C) (hA : cls A = src i) : extend p g hg (cls A) = cls (dst i) := by
        apply omegaHaarCompletion_limit_unique p _ _ _ (lift_limit p g hg A)
        apply (r73_haarConverges_iff_sqDist p _ _).mpr
        intro k
        refine ⟨k,fun n hn => ?_⟩
        rw [p3g_sqdist_symm]
        apply TreeR.le_trans (h (cover (sample p A n)) i)
        rw [hc,← hA]
        exact TreeR.le_trans (sample_error p A n) (TreeR.ofQ_le_ofQ (eps_le_eps hn))
      have all (X : H) (hX : X = src i) : extend p g hg X = cls (dst i) := by
        induction X using Quotient.ind with
        | _ A => exact agree A hX
      exact all _ rfl
    · intro V hV hv
      apply extend_unique p g hg V hV
      intro x
      rw [← hc x]
      exact hv _
  · intro h i j
    obtain ⟨T,hT,he,_⟩ := h
    rw [← he i,← he j]
    exact hT _ _

end

theorem response_isometry (a b : OmegaHaarAnchorIndex) (X Y : H) :
    D (omegaHaarCompletion_responseStep p a b X) (omegaHaarCompletion_responseStep p a b Y) =
      D X Y := by
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_responseStep_pair]

theorem response_uniform_error (a b : OmegaHaarAnchorIndex) (A : C) (j n : TreeN) :
    D (run (omegaHaarCompletion_responseStep p a b) (realize p (sample p A j)) n)
      (run (omegaHaarCompletion_responseStep p a b) (cls A) n) ≤
      TreeR.ofQ (eps (K := QStar) j) := by
  have h : Stable p (omegaHaarCompletion_responseStep p a b) := by
    intro X Y
    rw [response_isometry]
    exact TreeR.le_refl _
  exact TreeR.le_trans (run_stable p _ h n _ _) (sample_error p A j)

end LocalStar.Rootless.CompletionDynamics
