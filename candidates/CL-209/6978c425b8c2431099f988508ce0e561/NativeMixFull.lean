import NativeMixAmbientError

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeMixFull
open ConjugateCompiler NativeMixOrbit NativeMixScaledOrbit NativeMixOriented NativeMixTurn NativeMixNormal NativeMixAmbient NativeMixAmbientError NativeMixFixedBasis NativeMixGivens NativeMixBinding NativeMixEntry NativeMixChord
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "Q" => r73HaarSqDist
local notation "d" => r86C_haarDist
local notation "E" => omegaHaarCompletion_energy
local notation "U" => r163EdgeUnit
local notation "cap" => MarkerModulus.precision
local notation "run" => PrimitiveConjugateMark.run
local notation "C" => r173RotationCoord
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero

def fullWidth (i j k : TreeN) : TreeN :=
    TreeN.maxN (TreeN.maxN i j)
      (TreeN.maxN (MarkerModulus.threshold (inc12 k))
        (NativeMixModulus.threshold (NativeMixAngleBudget.precision (inc8 k))))

theorem width_left (i j k : TreeN) : TreeN.PathLE i (fullWidth i j k) :=
    TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_left _ _)
theorem width_right (i j k : TreeN) : TreeN.PathLE j (fullWidth i j k) :=
    TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_left _ _)
theorem width_marker (i j k : TreeN) : TreeN.PathLE (MarkerModulus.threshold (inc12 k)) (fullWidth i j k) :=
    TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_right _ _)
theorem width_angle (i j k : TreeN) :
    TreeN.PathLE (NativeMixModulus.threshold (NativeMixAngleBudget.precision (inc8 k))) (fullWidth i j k) :=
    TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_right _ _)

theorem mass_ne (beta : QStar) (k : TreeN) (hbeta : ofQ beta*ofQ beta ≤ cap (inc12 k)) :
    massQ beta ≠ 𝟘 := by
    intro hz
    have hh := congrArg TreeR.ofQ hz
    rw [mass_lift,ofQ_zero] at hh
    unfold mass at hh
    have h := congrArg (fun a : F => a + ofQ beta*ofQ beta) hh
    rw [add_assoc,neg_add_cancel,add_zero,zero_add] at h
    have hp : cap (inc12 k) < (𝟙 : F) := by
      change ofQ (eps (K := QStar) (s (s (inc10 k)))) < 𝟙
      rw [← ofQ_one]
      exact ofQ_lt_ofQ (TOField.lt_of_lt_of_le (NativeMixModulus.eps_strict (s (inc10 k))) (eps_le_one _))
    rw [← h] at hbeta
    exact TreeR.not_lt_of_le hbeta hp

theorem unit_close (p : N) (e b f : H p) (beta : QStar) (r : F) (k : TreeN)
    (hb : B p b b = 𝟙) (hf : B p f f = 𝟙) (he : B p b f = ofQ beta)
    (hr : r*r = mass (ofQ beta)) (hr0 : 𝟘 ≤ r) (hm : massQ beta ≠ 𝟘)
    (hbeta : ofQ beta*ofQ beta ≤ cap ((inc12 k)+(inc12 k)))
    (hbeta' : ofQ beta*ofQ beta ≤ cap (inc12 k))
    (hclose : d p b e ≤ cap (inc12 k)) :
    Q p (unitCol p b f beta r) e ≤ cap (inc10 k) := by
    let m := inc12 k
    have h1 := normalized_close p b f beta r m hb hf he hr hr0 hm hbeta'
    have h2 : d p (z p b f (ofQ beta)) b ≤ cap m := by
      apply StrongMarker.norm_of_sq
      rw [z_sqdist p b f (ofQ beta) hf]
      exact hbeta
    have h3 := TreeR.le_trans (r87C_haarDist_triangle p (z p b f (ofQ beta)) b e) (TreeR.add_le_add h2 hclose)
    have h4 := TreeR.le_trans (r87C_haarDist_triangle p (unitCol p b f beta r) (z p b f (ofQ beta)) e)
      (TreeR.add_le_add h1 h3)
    have hp : (𝟘 : F) ≤ cap m := ofQ_le_ofQ (eps_nonneg m)
    have h5 := TreeR.add_le_add_left (cap m) hp
    rw [add_zero] at h5
    have h6 := TreeR.add_le_add h5 (TreeR.le_refl (cap m+cap m))
    have h7 := TreeR.le_trans h4 h6
    change d p (unitCol p b f beta r) e ≤ cap (s (s (inc10 k)))+cap (s (s (inc10 k)))+
      (cap (s (s (inc10 k)))+cap (s (s (inc10 k)))) at h7
    rw [FiniteMarker.cap_double,FiniteMarker.cap_double] at h7
    exact StrongMarker.sq_bound p _ _ _ _ (TreeN.le_refl _) h7

theorem ideal_full (p : N) (g h : Mark) (e : H p) (beta : QStar) (q : QStar) (v : F) (k : TreeN)
    (he : B p e e = 𝟙) (hbf : B p (normal p g) (normal p h) = ofQ beta)
    (ha : 𝟘 ≤ cosine beta) (ha1 : cosine beta < 𝟙)
    (hq : 𝟘 ≤ q) (hq1 : q ≤ 𝟙) (hv : 𝟘 ≤ v) (hu : ofQ q*ofQ q+v*v = 𝟙)
    (hgap : RationalQuarterCrossing.gap (cosine beta) ≤ eps (K := QStar) (NativeMixAngleBudget.precision (inc8 k)))
    (hbeta : ofQ beta*ofQ beta ≤ cap ((inc12 k)+(inc12 k)))
    (hclose : d p (normal p g) e ≤ cap (inc12 k)) :
    ∃ G : List Mark, ∀ x : H p,
      Q p (program p G x) (r174AmbientRotation p e (normal p h) (ofQ q,v) x) ≤ cap k*E p x := by
    let n := RationalTargetCrossing.index (cosine beta) q
    let b := normal p g
    let f := normal p h
    have hbeta' := shrink _ _ hbeta
    have hmass := mass_ne beta k hbeta'
    have hm : ofQ beta*ofQ beta ≤ 𝟙 := TreeR.le_trans hbeta' (ofQ_le_ofQ (eps_le_one _))
    let r := r84C_sqrtR (mass (ofQ beta))
    have hr := r84C_sqrtR_square _ (mass_nonneg _ hm)
    have hr0 := r84C_sqrtR_nonneg (mass (ofQ beta))
    let u := unitCol p b f beta r
    have hframe := unit_col_orth p b f beta r (normal_unit p g) (normal_unit p h) hbf hr hmass
    have hunit := unit_close p e b f beta r k (normal_unit p g) (normal_unit p h) hbf hr hr0 hmass hbeta hbeta' hclose
    have hc := NativeMixAngleBudget.target_accuracy (cosine beta) q (sine beta r) v (inc8 k)
      ha ha1 hq hq1 (sine_nonneg beta r hr0) (sine_sq beta r hr) hv hu hgap
    change chord (RationalQuarterLift.lift (sine beta r)
      (RationalQuarterCrossing.orbit (cosine beta) n (𝟙,𝟘))) (ofQ q,v) ≤ cap (inc8 k) at hc
    have hl := RationalQuarterLift.lift_orbit _ _ (sine_sq beta r hr) n
    change RationalQuarterLift.lift (sine beta r) (RationalQuarterCrossing.orbit (cosine beta) n (𝟙,𝟘)) =
      r240Powers (ofQ (cosine beta),sine beta r) n at hl
    rw [hl] at hc
    refine ⟨oriented g h beta n,fun x => ?_⟩
    rw [ambient_exact p g h beta r hbf hr hmass n x]
    exact ambient_error p u e f x (r240Powers (ofQ (cosine beta),sine beta r) n) (ofQ q,v) hu hframe.1 he (normal_unit p h) k hunit hc

theorem sibling_ideal (p v : N) (i j k : TreeN) (hne : i ≠ j) (q : QStar) (y : F)
    (hq : 𝟘 ≤ q) (hq1 : q ≤ 𝟙) (hy : 𝟘 ≤ y) (hu : ofQ q*ofQ q+y*y = 𝟙) :
    ∃ G : List Mark, ∀ x : H p, Q p (program p G x)
      (r174AmbientRotation p (U p (v,j)) (U p (v,i)) (ofQ q,y) x) ≤ cap k*E p x := by
    let b := fullWidth i j k
    let c : Child (r248Arity b) := ⟨i,TreeN.lt_succ_of_le (TreeN.le_trans (width_left i j k) (TreeN.le_succ b))⟩
    let e : Child (r248Arity b) := ⟨j,TreeN.lt_succ_of_le (TreeN.le_trans (width_right i j k) (TreeN.le_succ b))⟩
    have hbeta := (beta_square_width b _ (width_marker i j k)).1
    have hangle := (NativeMixModulus.native_bounds b _ (width_angle i j k)).1
    exact ideal_full p (sourceMark v b e) (targetMark (v,i)) (U p (v,j)) (siblingBeta b) q y k
      (r163EdgeUnit_pair_self p _) (sibling_pair p v b c e (fun h => hne (congrArg Child.idx h)))
      hangle.1 hangle.2.1 hq hq1 hy hu hangle.2.2 hbeta (root_width_distance p v b e _ (width_marker i j k))

theorem child_ideal (p v : N) (j i k : TreeN) (q : QStar) (y : F)
    (hq : 𝟘 ≤ q) (hq1 : q ≤ 𝟙) (hy : 𝟘 ≤ y) (hu : ofQ q*ofQ q+y*y = 𝟙) :
    ∃ G : List Mark, ∀ x : H p, Q p (program p G x)
      (r174AmbientRotation p (U p (v,j)) (U p (omegaStep o v j,i)) (ofQ q,y) x) ≤ cap k*E p x := by
    let b := fullWidth i j k
    let c : Child (r248Arity b) := ⟨i,TreeN.lt_succ_of_le (TreeN.le_trans (width_left i j k) (TreeN.le_succ b))⟩
    let e : Child (r248Arity b) := ⟨j,TreeN.lt_succ_of_le (TreeN.le_trans (width_right i j k) (TreeN.le_succ b))⟩
    have hbeta := (beta_square_width b _ (width_marker i j k)).2
    have hangle := (NativeMixModulus.native_bounds b _ (width_angle i j k)).2
    exact ideal_full p (sourceMark v b e) (targetMark (omegaStep o v j,i)) (U p (v,j)) (childBeta b) q y k
      (r163EdgeUnit_pair_self p _) (child_pair p v b e c)
      hangle.1 hangle.2.1 hq hq1 hy hu hangle.2.2 hbeta (root_width_distance p v b e _ (width_marker i j k))

theorem finite_budget (p : N) (L : List (H p)) (k : TreeN) :
    ∃ n, ∀ x, InL x L → cap n*E p x ≤ cap k := by
    induction L with
    | nil => exact ⟨o,fun _ h => h.elim⟩
    | cons x L ih =>
      obtain ⟨n,hn⟩ := CNNA.MarkCoupling.shrink (E p x) k
      obtain ⟨m,hm⟩ := ih
      refine ⟨TreeN.maxN n m,fun y hy => ?_⟩
      rcases hy with he | he
      · subst y
        exact TreeR.le_trans (CNNA.MarkCoupling.right_le (omegaHaarCompletion_energy_nonneg p x)
          (ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_left _ _)))) hn
      · exact TreeR.le_trans (CNNA.MarkCoupling.right_le (omegaHaarCompletion_energy_nonneg p y)
          (ofQ_le_ofQ (eps_le_eps (TreeN.le_maxN_right _ _)))) (hm y he)

theorem compile_relative (p : N) (T : H p → H p)
    (h : ∀ k, ∃ G : List Mark, ∀ x, Q p (program p G x) (T x) ≤ cap k*E p x)
    (L : List (H p)) (k : TreeN) :
    ∃ w : List OmegaHaarAnchorIndex, ∀ x, InL x L → d p (run p w x) (T x) ≤ cap k := by
    obtain ⟨n,hn⟩ := finite_budget p L ((s k)+(s k))
    obtain ⟨G,hG⟩ := h n
    obtain ⟨w,hw⟩ := compile_program p G L (s k)
    refine ⟨w,fun x hx => ?_⟩
    have he := StrongMarker.norm_of_sq p _ _ (s k) (TreeR.le_trans (hG x) (hn x hx))
    apply TreeR.le_trans (r87C_haarDist_triangle p _ (program p G x) _)
    rw [← FiniteMarker.cap_double k]
    exact TreeR.add_le_add (hw x hx) he

theorem sibling_full (p v : N) (i j k : TreeN) (hne : i ≠ j) (q : QStar) (y : F)
    (hq : 𝟘 ≤ q) (hq1 : q ≤ 𝟙) (hy : 𝟘 ≤ y) (hu : ofQ q*ofQ q+y*y = 𝟙)
    (L : List (H p)) :
    ∃ w : List OmegaHaarAnchorIndex, ∀ x, InL x L →
      d p (run p w x) (r174AmbientRotation p (U p (v,j)) (U p (v,i)) (ofQ q,y) x) ≤ cap k :=
    compile_relative p _ (fun n => sibling_ideal p v i j n hne q y hq hq1 hy hu) L k

theorem child_full (p v : N) (j i k : TreeN) (q : QStar) (y : F)
    (hq : 𝟘 ≤ q) (hq1 : q ≤ 𝟙) (hy : 𝟘 ≤ y) (hu : ofQ q*ofQ q+y*y = 𝟙)
    (L : List (H p)) :
    ∃ w : List OmegaHaarAnchorIndex, ∀ x, InL x L →
      d p (run p w x) (r174AmbientRotation p (U p (v,j)) (U p (omegaStep o v j,i)) (ofQ q,y) x) ≤ cap k :=
    compile_relative p _ (fun n => child_ideal p v j i n q y hq hq1 hy hu) L k

end LocalStar.Rootless.NativeMixFull
