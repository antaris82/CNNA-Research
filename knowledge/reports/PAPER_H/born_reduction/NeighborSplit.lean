import BornCriterion

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
open CNNA.BornLimit CNNA.BornEffect CNNA.EarlyInlet CNNA.BornReadout
namespace CNNA.NeighborSplit

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => omegaHaarCompletion_energy
local notation "Δ" => omegaHaarCompletion_difference
local notation "D" => r173RotationNorm
local notation "R" => nativeOutletSurvival
local notation "I" => r173RotationOne
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem prepared_total (b : TreeN) (u : C) (hu : r173RotationUnit u) (n : TreeN) (v : C) :
        book plus b u (prepare v) n + book minus b u (prepare v) n = gain b n * D v := by
    have h := prefix_balance b u hu (prepare v) n
    have h0 := TruncatedScores.front_zero (prepare v).inlet n (fun j _ => quiet_prepare v j)
    change D (coast b u v n) + _ = D v + _ at h
    rw [coast_energy b u hu,h0,add_zero] at h
    apply CRing.add_left_cancel (a := cl104Pow (R b) n * D v)
    rw [h,gain,right_distrib,one_mul,neg_mul,add_left_comm,add_neg_cancel,add_zero]

theorem prepared_bound (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (d : Bool) (n : TreeN) (v : C) :
        SixArm.score p c b u (weight d) (SixArm.prepare p c v) n ≤ gain b n * D v := by
    rw [SixArm.score_eq p c b u hu,SixArm.read_prepare,← prepared_total b u hu]
    cases d
    · have h := TreeR.add_le_add_left (book plus b u (prepare v) n)
          (book_nonneg minus minus_nonneg b u (prepare v) n)
      rw [add_zero] at h
      exact h
    · have h := TreeR.add_le_add_right (book minus b u (prepare v) n)
          (book_nonneg plus plus_nonneg b u (prepare v) n)
      rw [zero_add] at h
      exact h

theorem early_bank (p : N) (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ i, r173RotationUnit (u i)) (d : Bool) (v : C) :
        ConvergesTo (fun i => SixArm.score p (c i) i (u i) (weight d)
            (SixArm.prepare p (c i) v) i) 𝟘 := by
    have h := TreeR.converges_mul diagonal_gain (omegaRealConverges_constant (D v))
    rw [zero_mul] at h
    apply squeeze _ (fun i => prepared_bound p (c i) i _ (hu i) d i v) h
    intro i
    rw [← energy p (c i) i _ (hu i)]
    exact omegaHaarCompletion_energy_nonneg _ _

theorem quiet_path (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (v : C) (n : TreeN) :
        let y := SixArm.path p c b u (SixArm.prepare p c v) n
        SixArm.bank p c y = coast b u v n ∧ ∀ j, SixArm.inlet p c y j = czero := by
    intro y
    have h : SixArm.read p c y = run b u (prepare v) n := by
        unfold y
        rw [SixArm.read_path p c b u hu,SixArm.read_prepare]
    refine ⟨congrArg State.x h,?_⟩
    intro j
    change (SixArm.read p c y).inlet j = _
    rw [h]
    exact quiet_run b u (prepare v) (quiet_prepare v) n j

theorem error_bound (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (d : Bool) (n : TreeN) (x y : V p) (h : ∀ j, SixArm.inlet p c y j = czero) :
        W p (Δ p (effect p c b u d n x) (effect p c b u d n y)) ≤
        D (c106Diff (SixArm.bank p c x) (SixArm.bank p c y)) +
            inputPrefix (SixArm.inlet p c x) n := by
    have hi : SixArm.inlet p c (Δ p x y) = SixArm.inlet p c x := by
        funext j
        rw [TruncatedScores.inlet_difference,h]
        unfold c106Diff czero
        simp only [neg_zero,add_zero]
    rw [← diff p c b u hu,energy p c b u hu,SixArm.score_eq p c b u hu,
        ← TruncatedScores.bank_difference,← hi]
    cases d
    · exact prefix_plus_bound b u hu (SixArm.read p c (Δ p x y)) n
    · exact prefix_minus_bound b u hu (SixArm.read p c (Δ p x y)) n

theorem late_error_family (p : N) (x : V p) (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ i, r173RotationUnit (u i)) (d : Bool) (n : TreeN → TreeN) (v : TreeN → C)
        (hb : ∀ i, SixArm.bank p (c i) x = v i) :
        let f := fun i z => effect p (c i) i (u i) d (n i) (SixArm.path p (c i) i (u i) z i)
        ConvergesTo (fun i => W p (Δ p (f i x) (f i (SixArm.prepare p (c i) (v i))))) 𝟘 := by
    intro f
    let y := fun i => SixArm.path p (c i) i (u i) (SixArm.prepare p (c i) (v i)) i
    let z := fun i => SixArm.path p (c i) i (u i) x i
    have h := fun i => quiet_path p (c i) i _ (hu i) (v i) i
    have ha : ConvergesTo (fun i => D (c106Diff (SixArm.bank p (c i) (z i))
            (SixArm.bank p (c i) (y i)))) 𝟘 := by
        apply small (fun _ => norm_nonneg _)
        intro k
        obtain ⟨j,hj⟩ := FixedOmega.all_times p x k
        refine ⟨j,?_⟩
        intro i hi
        have hg := hj i hi (c i) (u i) (hu i) o i
        rw [TreeN.zero_add] at hg
        have hc : SixArm.bank p (c i) (y i) = coast i (u i) (v i) i := (h i).1
        rw [hc,← hb i]
        exact hg
    have hlim := TreeR.converges_add ha (shifted p x c (fun i => i) n u hu diagonal_deep)
    rw [zero_add] at hlim
    exact squeeze (fun _ => omegaHaarCompletion_energy_nonneg _ _)
        (fun i => error_bound p (c i) i _ (hu i) d (n i) (z i) (y i) (h i).2) hlim


theorem late_error (p : N) (x : V p) (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ i, r173RotationUnit (u i)) (d : Bool) (n : TreeN → TreeN) (v : C)
        (hb : ∀ i, SixArm.bank p (c i) x = v) :
        let f := fun i z => effect p (c i) i (u i) d (n i) (SixArm.path p (c i) i (u i) z i)
        ConvergesTo (fun i => W p (Δ p (f i x) (f i (SixArm.prepare p (c i) v)))) 𝟘 :=
    late_error_family p x c u hu d n (fun _ => v) hb

theorem late_bank (p : N) (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ i, r173RotationUnit (u i)) (d : Bool) (n : TreeN → TreeN)
        (v : C) (a : F) (ha : ConvergesTo (fun i => SixArm.score p (c i) i (u i)
            (weight d) (SixArm.prepare p (c i) v) (i+n i)) a) :
        ConvergesTo (fun i => W p (effect p (c i) i (u i) d (n i)
            (SixArm.path p (c i) i (u i) (SixArm.prepare p (c i) v) i))) a := by
    have h := TreeR.converges_add ha (TreeR.converges_neg (early_bank p c u hu d v))
    rw [neg_zero,add_zero] at h
    apply change_limit h
    intro i
    rw [energy p (c i) i _ (hu i),concat p (c i) _ i _ (hu i),add_assoc,add_neg_cancel,add_zero]

theorem split_at (p : N) (x : V p) (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ i, r173RotationUnit (u i)) (d : Bool) (n : TreeN → TreeN)
        (v : C) (w a : F) (hb : ∀ i, SixArm.bank p (c i) x = v)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w)
        (ha : ConvergesTo (fun i => SixArm.score p (c i) i (u i) (weight d)
            (SixArm.prepare p (c i) v) (i+n i)) a) :
        ConvergesTo (fun i => SixArm.score p (c i) i (u i) (weight d) x (i+n i)) (w+a) := by
    have h := (atom_iff p x (fun i => i) diagonal_deep diagonal_gain c u hu d w).mp hw
    have h' := energy_move p _ _ (late_bank p c u hu d n v a ha)
        (late_error p x c u hu d n v hb)
    apply change_limit (TreeR.converges_add h h')
    intro i
    dsimp only
    rw [concat p (c i) x i _ (hu i),energy p (c i) i _ (hu i),add_comm]

theorem split (p : N) (x : V p) (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ i, r173RotationUnit (u i)) (d : Bool) (n : TreeN → TreeN)
        (w a : F) (hb : ∀ i, SixArm.bank p (c i) x = I)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w)
        (ha : ConvergesTo (fun i => SixArm.score p (c i) i (u i) (weight d)
            (SixArm.prepare p (c i) I) (i+n i)) a) :
        ConvergesTo (fun i => SixArm.score p (c i) i (u i) (weight d) x (i+n i)) (w+a) :=
    split_at p x c u hu d n I w a hb hw ha


theorem late_bound (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (d : Bool) (n : TreeN) (x : V p) :
        W p (effect p c b u d n (SixArm.path p c b u x b)) ≤ W p x := by
    rw [energy p c b u hu]
    apply TreeR.le_trans (score_bound p c b u hu _ n d)
    rw [← omegaHaarCompletion_pair_self,path_pair p c b u hu,omegaHaarCompletion_pair_self]
    exact TreeR.le_refl _

theorem small_pair (p : N) (x y : TreeN → V p) (e : F)
        (hx : ConvergesTo (fun i => W p (x i)) 𝟘) (hy : ∀ i, W p (y i) ≤ e) :
        ConvergesTo (fun i => B p (x i) (y i)) 𝟘 := by
    have h := TreeR.converges_mul hx (omegaRealConverges_constant e)
    rw [zero_mul] at h
    apply sq_small _ h
    intro i
    have hc := r61C_haarPair_cauchySchwarz p (x i) (y i)
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at hc
    exact TreeR.le_trans hc (TreeR.mul_le_mul_of_nonneg_left
        (omegaHaarCompletion_energy_nonneg p _) (hy i))

theorem late_delta (p : N) (x : V p) (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ i, r173RotationUnit (u i)) (d : Bool) (n : TreeN → TreeN) :
        let v := fun i => SixArm.prepare p (c i) (SixArm.bank p (c i) x)
        let g := fun i z => SixArm.score p (c i) i (u i) (weight d)
            (SixArm.path p (c i) i (u i) z i) (n i)
        ConvergesTo (fun i => g i x + -g i (v i)) 𝟘 := by
    intro v g
    let f := fun i z => effect p (c i) i (u i) d (n i) (SixArm.path p (c i) i (u i) z i)
    have h := late_error_family p x c u hu d n (fun i => SixArm.bank p (c i) x) (fun _ => rfl)
    have h1 := small_pair p _ (fun i => f i x) (W p x) h
        (fun i => late_bound p (c i) i _ (hu i) d (n i) x)
    have h2 := small_pair p _ (fun i => f i (v i)) (W p x) h (fun i => by
        apply TreeR.le_trans (late_bound p (c i) i _ (hu i) d (n i) (v i))
        unfold v
        rw [← omegaHaarCompletion_pair_self,prepare_energy]
        exact bank_le p (c i) x)
    have hh := TreeR.converges_add h1 h2
    rw [zero_add] at hh
    apply change_limit hh
    intro i
    change g i x + -g i (v i) = B p (Δ p (f i x) (f i (v i))) (f i x) +
        B p (Δ p (f i x) (f i (v i))) (f i (v i))
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_comm p (f i (v i)) (f i x),omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_self,add_assoc,← add_assoc (-_),neg_add_cancel,zero_add]
    unfold g f
    rw [energy p (c i) i _ (hu i),energy p (c i) i _ (hu i)]

end CNNA.NeighborSplit
