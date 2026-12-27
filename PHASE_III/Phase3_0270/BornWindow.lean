import Phase3_0270.BornApprox

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornWindow

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => omegaHaarCompletion_energy
local notation "Δ" => omegaHaarCompletion_difference
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "R" => nativeOutletSurvival
local notation "H" => c109Half
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
open CNNA.BornLimit CNNA.BornAction CNNA.BornEffect CNNA.JointReduction
open CNNA.BornEscape CNNA.EarlyInlet CNNA.ReducedDecision
open CNNA.BornReadout CNNA.BornTerminal
local notation "Q" => r73HaarSqDist
open CNNA.BornApprox
local notation "J" => restrictInput

theorem part_close (p : N) (c : TreeN → SixArm.Site) (x y : TreeN → V p)
        (m n : TreeN → TreeN) {a : F}
        (ha : ConvergesTo (fun i => part p (c i) (x i) (m i) (n i)) a)
        (hd : ConvergesTo (fun i => Q p (y i) (x i)) 𝟘) :
        ConvergesTo (fun i => part p (c i) (y i) (m i) (n i)) a := by
    let t := fun i z => embed p (c i) z (m i) (n i)
    have h1 : ConvergesTo (fun i => W p (t i (x i))) a :=
        change_limit ha (fun _ => norm_embed _ _ _ _ _)
    have h2 : ConvergesTo (fun i => W p (Δ p (t i (y i)) (t i (x i)))) 𝟘 := by
        apply squeeze (fun i => omegaHaarCompletion_energy_nonneg _ _) _ hd
        intro i
        unfold t
        rw [← diff_embed,norm_embed,r73HaarSqDist,← omegaHaarCompletion_pair_self]
        exact shifted_budget _ _ _ _ _
    exact change_limit (energy_move p _ _ h1 h2) (fun _ => (norm_embed _ _ _ _ _).symm)

theorem covered (p : N) (c : SixArm.Site) (l : TreeN) (y : V p) (e : OmegaHaarAnchorIndex)
        (he : OmegaHaarAnchorLE (EnclosingCut.home c) e) :
        cut p c y e l = J p c l y := by
    have h := EnclosingCut.complete_read p c e he y
    have hb := congrArg State.x h
    have hw := congrArg State.inlet h
    change SixArm.bank p c _ = SixArm.bank p c y at hb
    change SixArm.inlet p c _ = SixArm.inlet p c y at hw
    rw [cut,hb,hw]
    rfl

theorem sub (p : N) (c : SixArm.Site) (l : TreeN) (x y : V p) :
        J p c l (Δ p x y) = Δ p (J p c l x) (J p c l y) := by
    unfold restrictInput
    induction l with
    | nil =>
        change SixArm.prepare p c (SixArm.bank p c (Δ p x y)) =
            Δ p (SixArm.prepare p c (SixArm.bank p c x)) (SixArm.prepare p c (SixArm.bank p c y))
        rw [prepare_delta,TruncatedScores.bank_difference]
    | cons h n ih =>
        cases h
        apply omegaHaarCompletion_pair_ext p
        intro z
        change B p z (preparePrefix p c _ _ (s n)) =
            B p z (Δ p (preparePrefix p c _ _ (s n)) (preparePrefix p c _ _ (s n)))
        rw [StreamSynthesis.add_one,StreamSynthesis.add_one,StreamSynthesis.add_one,ih,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_difference_right,r169Frame_pair_right,r169Frame_pair_right,
            r169Frame_pair_right,TruncatedScores.inlet_difference]
        simp only [c106Diff,right_distrib,neg_mul,neg_add]
        rw [add_add_add_comm _ (-_) _ (-_),add_add_add_comm]

theorem balance (p : N) (c : SixArm.Site) (l : TreeN) (y : V p) :
        Q p y (J p c l y) + W p (J p c l y) = W p y := by
    rw [← omegaHaarCompletion_pair_self,restrictInput,prefix_prepare_energy,← omegaHaarCompletion_pair_self]
    exact StreamSynthesis.projection_balance _ _ _ _ y rfl rfl l

theorem delta (p : N) (x y z w : V p) :
        Δ p (Δ p x y) (Δ p z w) = Δ p (Δ p x z) (Δ p y w) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
    rw [add_add_add_comm]

theorem residual_contract (p : N) (c : SixArm.Site) (l : TreeN) (x y : V p) :
        Q p (Δ p x (J p c l x)) (Δ p y (J p c l y)) ≤ Q p x y := by
    have h := balance p c l (Δ p x y)
    rw [sub] at h
    unfold r73HaarSqDist at h ⊢
    rw [delta,← h]
    have hn := TreeR.add_le_add_left (W p (Δ p (Δ p x y) (Δ p (J p c l x) (J p c l y))))
        (omegaHaarCompletion_energy_nonneg p (Δ p (J p c l x) (J p c l y)))
    rw [add_zero] at hn
    exact hn

theorem outside (p : N) (x : V p) (c : TreeN → SixArm.Site) (m n : TreeN → TreeN)
        (d : Bool) (i : TreeN) :
        let v := vector p x c m n d i
        Q p v (J p (c i) (m i) v) = part p (c i) v (m i) (n i) := by
    intro v
    have h := balance p (c i) (m i) v
    have hv : W p v = D (SixArm.bank p (c i) v) +
            inputPrefix (SixArm.inlet p (c i) v) (m i+n i) :=
        support _ _ _ _ (rotor_unit i) d _ x
    rw [← omegaHaarCompletion_pair_self,restrictInput,prefix_prepare_energy,hv,
        prefix_concat,add_left_comm (D _)] at h
    exact CRing.add_right_cancel h

theorem residual_limit (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (z y : TreeN → V p) (hz : Fits p x c d z)
        (hy : ∀ i, Graph p (c i) i (rotor i) d (z i) (y i))
        (l : TreeN → TreeN) (hl : Deep l) (t r : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hr : ConvergesTo (fun i => cl104Pow (R i) (l i)) r) :
        ConvergesTo (fun i => Q p (y i) (J p (c i) (l i) (y i))) ((r*t)*(H*H)) := by
    obtain ⟨n,hn,hd⟩ := bridge p x c d z y hz hy l
    let v := vector p x c l n d
    have h : ConvergesTo (fun i => Q p (v i) (J p (c i) (l i) (v i))) ((r*t)*(H*H)) :=
        change_limit (quarter p x c l n d t r hl ht hr hn) (outside p x c l n d)
    exact energy_move p _ _ h (squeeze (fun i => r73_sqDist_nonneg p _ _)
        (fun i => residual_contract p (c i) (l i) (y i) (v i)) hd)


theorem finish (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (z y : TreeN → V p) (hz : Fits p x c d z)
        (hy : ∀ i, Graph p (c i) i (rotor i) d (z i) (y i)) (t w : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w) :
        ConvergesTo (fun i => W p (y i)) (w+t*H) ∧
        ∃ n : TreeN → TreeN, LongWindow n ∧
            ConvergesTo (fun i => part p (c i) (y i) i (n i)) (t*(H*H)) := by
    obtain ⟨n,hn,hd⟩ := bridge p x c d z y hz hy (fun i => i)
    have h := scalar_limit p x c (fun i => i+n i) d t 𝟙 w (later _ n diagonal_deep) ht
        (long_gain _ (enlarge (fun i => i) n hn)) hw
    have hh := quarter p x c (fun i => i) n d t 𝟙 diagonal_deep ht (short_survival _ diagonal_gain) hn
    rw [one_mul] at h hh
    refine ⟨energy_move p _ _ ?_ hd,n,hn,part_close p c _ _ _ _ hh hd⟩
    exact change_limit h (fun i => BornEffect.energy _ _ _ _ (rotor_unit i) d _ x)

theorem interval_eq (p : N) (c : SixArm.Site) (y : V p) (m k : TreeN) :
        part p c (J p c (m+k) y) m k =
        Q p y (J p c m y) + -Q p y (J p c (m+k) y) := by
    have eq : part p c (J p c (m+k) y) m k = part p c y m k := by
        have h := (omega_prefix_realization p c (SixArm.bank p c y) (SixArm.inlet p c y) (m+k)).2.2.1
        unfold part
        induction k with
        | nil => rfl
        | cons d k ih =>
            cases d
            have heq : ∀ j, TreeN.PathLT j (s k) →
                    SixArm.inlet p c (J p c (m+s k) y) (m+j) = SixArm.inlet p c y (m+j) :=
                fun j hj => h _ (TreeN.add_lt_add_left m hj)
            exact (prefix_agree o r173RotationOne
                ⟨czero,fun j => SixArm.inlet p c (J p c (m+s k) y) (m+j),fun _ => czero⟩
                ⟨czero,fun j => SixArm.inlet p c y (m+j),fun _ => czero⟩
                rfl (s k) heq).2
    have h1 := (balance p c m y).trans (balance p c (m+k) y).symm
    have h2 : W p (J p c (m+k) y) = part p c y m k + W p (J p c m y) := by
        rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,restrictInput,
            restrictInput,prefix_prepare_energy,prefix_prepare_energy,prefix_concat,add_left_comm (D _)]
        rfl
    rw [h2,← add_assoc] at h1
    rw [eq,CRing.add_right_cancel h1,add_comm (Q _ _ (J p c (m+k) y)),add_assoc,add_neg_cancel,add_zero]

theorem survival (l : TreeN → TreeN) (g : F) (hg : ConvergesTo (fun i => gain i (l i)) g) :
        ConvergesTo (fun i => cl104Pow (R i) (l i)) (𝟙 + -g) := by
    apply change_limit (TreeR.converges_add (omegaRealConverges_constant 𝟙) (TreeR.converges_neg hg))
    intro i
    dsimp only [gain]
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem remove (t g : F) : t*(H*H)+-(((𝟙 + -g)*t)*(H*H)) = (g*t)*(H*H) := by
    rw [right_distrib,one_mul,neg_mul,right_distrib,neg_mul,neg_add,neg_neg,
        ← add_assoc,add_neg_cancel,zero_add]

theorem interval (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (z y : TreeN → V p) (hz : Fits p x c d z)
        (hy : ∀ i, Graph p (c i) i (rotor i) d (z i) (y i))
        (l : TreeN → TreeN) (hl : Deep l) (t g : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hg : ConvergesTo (fun i => gain i (l i)) g) :
        ConvergesTo (fun i => part p (c i) (J p (c i) (l i) (y i)) (early l i)
            (TreeN.diff (early l i) (l i))) ((g*t)*(H*H)) := by
    obtain ⟨hm,hml,hg'⟩ := BornReadout.split l hl
    have h1 := residual_limit p x c d z y hz hy _ hm t 𝟙 ht (short_survival _ hg')
    have h2 := residual_limit p x c d z y hz hy l hl t _ ht (survival l g hg)
    have h := TreeR.converges_add h1 (TreeR.converges_neg h2)
    rw [one_mul,remove] at h
    apply change_limit h
    intro i
    have he := interval_eq p (c i) (y i) (early l i) (TreeN.diff (early l i) (l i))
    rw [TreeN.add_diff (hml i)] at he
    exact he

theorem excluded (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (z y : TreeN → V p) (hz : Fits p x c d z)
        (hy : ∀ i, Graph p (c i) i (rotor i) d (z i) (y i))
        (l : TreeN → TreeN) (hl : Deep l) (t g : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hg : ConvergesTo (fun i => gain i (l i)) g) (htp : 𝟘 < t) (hgp : 𝟘 < g)
        (j : TreeN → TreeN) (hj : Deep j) (v : V p) :
        ¬ OmegaHaarCompletionConverges p (fun i => J p (c (j i)) (l (j i)) (y (j i))) v :=
    no_subsequence p c _ _ _ (BornReadout.split l hl).1
        (TreeR.mul_pos (TreeR.mul_pos hgp htp) (TreeR.mul_pos c109_half_pos c109_half_pos))
        (interval p x c d z y hz hy l hl t g ht hg) j hj v

end CNNA.BornWindow
