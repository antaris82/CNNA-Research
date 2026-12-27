import Phase3_0270.BornCompression

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornLimit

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

theorem eps_nn (k : TreeN) : 𝟘 ≤ E k := by
    have h := ofQ_le_ofQ (eps_nonneg (K:=QStar) k)
    rw [ofQ_zero] at h
    exact h

theorem small {f : TreeN → F} (h : ∀ i, 𝟘 ≤ f i)
        (hs : ∀ k, ∃ j, ∀ i, j ≤ₚ i → f i ≤ E k) : ConvergesTo f 𝟘 := by
    intro k
    obtain ⟨j,hj⟩ := hs k
    refine ⟨j,fun i hi => ⟨?_,c109_add_nonneg (h i) (eps_nn k)⟩⟩
    rw [zero_add]
    exact hj i hi

theorem squeeze {f g : TreeN → F} (h : ∀ i, 𝟘 ≤ f i)
        (hs : ∀ i, f i ≤ g i) (hg : ConvergesTo g 𝟘) : ConvergesTo f 𝟘 := by
    apply small h
    intro k
    obtain ⟨j,hj⟩ := hg k
    refine ⟨j,fun i hi => ?_⟩
    have hm := (hj i hi).1
    rw [zero_add] at hm
    exact TreeR.le_trans (hs i) hm

theorem sq_small {f g : TreeN → F}
        (hs : ∀ i, f i*f i ≤ g i) (hg : ConvergesTo g 𝟘) : ConvergesTo f 𝟘 := by
    intro k
    obtain ⟨j,hj⟩ := hg (k+k)
    refine ⟨j,fun i hi => ?_⟩
    have hm := (hj i hi).1
    rw [zero_add,eps_add,ofQ_mul] at hm
    obtain ⟨hl,hr⟩ := r67C_abs_le_of_sq_le (f i) (E k) (eps_nn k) (TreeR.le_trans (hs i) hm)
    have h := TreeR.add_le_add_left (f i) hr
    rw [add_neg_cancel] at h
    rw [zero_add]
    exact ⟨hl,h⟩

theorem change_limit {f g : TreeN → F} {a : F} (hf : ConvergesTo f a)
        (h : ∀ i, g i = f i) : ConvergesTo g a := by
    rw [funext h]
    exact hf

theorem energy_move (p : N) (x y : TreeN → V p) {a : F}
        (hy : ConvergesTo (fun i => W p (y i)) a)
        (hd : ConvergesTo (fun i => W p (Δ p (x i) (y i))) 𝟘) :
        ConvergesTo (fun i => W p (x i)) a := by
    let r := fun i => Δ p (x i) (y i)
    have hz := TreeR.converges_mul hd hy
    rw [zero_mul] at hz
    have hp : ConvergesTo (fun i => B p (r i) (y i)) 𝟘 := by
        apply sq_small _ hz
        intro i
        have h := r61C_haarPair_cauchySchwarz p (r i) (y i)
        rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at h
        exact h
    have hh := TreeR.converges_add hd (TreeR.converges_add hp (TreeR.converges_add hp hy))
    rw [zero_add,zero_add,zero_add] at hh
    apply change_limit hh
    intro i
    change W p (x i) = W p (r i)+(B p (r i) (y i)+(B p (r i) (y i)+W p (y i)))
    unfold r
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_comm p (y i) (x i)]
    let t := PE.var o
    let u := PE.var (s o)
    let v := PE.var (s (s o))
    exact polyCheck_sound (lookup [B p (x i) (x i),B p (x i) (y i),B p (y i) (y i)])
        (show polyCheck t ((t+ -u+ -(u+ -v))+((u+ -v)+((u+ -v)+v))) = true from by decide +kernel)

theorem bank_le (p : N) (c : SixArm.Site) (x : V p) :
        D (SixArm.bank p c x) ≤ W p x := by
    have h := ReadBudget.joint_budget p c x o
    change D (SixArm.bank p c x) + 𝟘 ≤ _ at h
    rw [add_zero,omegaHaarCompletion_pair_self] at h
    exact h

theorem prepare_delta (p : N) (c : SixArm.Site) (x y : C) :
        Δ p (SixArm.prepare p c x) (SixArm.prepare p c y) = SixArm.prepare p c (c106Diff x y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold SixArm.prepare
    rw [omegaHaarCompletion_pair_difference_right,r169Frame_pair_right,r169Frame_pair_right,
        r169Frame_pair_right]
    unfold c106Diff
    dsimp only
    rw [right_distrib,right_distrib,neg_mul,neg_mul,neg_add,add_add_add_comm]

theorem norm_move (p : N) (c : SixArm.Site) (x y : TreeN → C) {a : F}
        (hy : ConvergesTo (fun i => D (y i)) a)
        (hd : ConvergesTo (fun i => D (c106Diff (x i) (y i))) 𝟘) :
        ConvergesTo (fun i => D (x i)) a := by
    have en (z : C) : W p (SixArm.prepare p c z) = D z := by
        rw [← omegaHaarCompletion_pair_self,prepare_energy]
    have h1 := energy_move p (fun i => SixArm.prepare p c (x i)) (fun i => SixArm.prepare p c (y i))
        (change_limit hy (fun i => en (y i)))
        (change_limit hd (fun i => by rw [prepare_delta,en]))
    exact change_limit h1 (fun i => (en _).symm)


theorem signed_small (n : TreeN → TreeN) (d : Bool) :
        ConvergesTo (fun i => D (BornCompression.sign d (FixedLimit.fixed i (n i)))) 𝟘 := by
    have h := FixedLimit.fixed_moment_zero n
    have hh := TreeR.converges_add (TreeR.converges_mul h.1 h.1) (TreeR.converges_mul h.2 h.2)
    change ConvergesTo _ ((𝟘 : F)*𝟘+𝟘*𝟘) at hh
    rw [zero_mul,zero_add] at hh
    apply change_limit hh
    intro i
    exact BornCompression.signed_norm _ _

theorem form_limit (a : TreeN → F) (z v : TreeN → C) (A T : F)
        (ha : ConvergesTo a A) (hz : ConvergesTo (fun i => D (z i)) 𝟘)
        (hv : ConvergesTo (fun i => D (v i)) T) :
        ConvergesTo (fun i => BornCompression.form (a i) (z i) (v i)) (A*T*H) := by
    have hb := TreeR.converges_mul (TreeR.converges_mul hv hv) hz
    rw [mul_zero] at hb
    have hq : ConvergesTo (fun i => (M (csq (v i)) (z i)).2) 𝟘 := by
        apply sq_small _ hb
        intro i
        let r := M (csq (v i)) (z i)
        have h := TreeR.add_le_add_right (r.2*r.2) (omegaReal_square_nonneg r.1)
        rw [zero_add] at h
        change r.2*r.2 ≤ D r at h
        unfold r csq at h
        rw [r173Rotation_norm_mul,r173Rotation_norm_mul] at h
        exact h
    have hh := TreeR.converges_mul (TreeR.converges_add (TreeR.converges_mul ha hv) hq)
        (omegaRealConverges_constant H)
    rw [add_zero] at hh
    exact hh

theorem matrix_limit (a : TreeN → F) (z v : TreeN → C) (A T : F)
        (ha : ConvergesTo a A) (hz : ConvergesTo (fun i => D (z i)) 𝟘)
        (hv : ConvergesTo (fun i => D (v i)) T) :
        ConvergesTo (fun i => D (BornCompression.matrix (a i) (z i) (v i))) ((A*H)*(A*H)*T) := by
    have hq := form_limit a z v A T ha hz hv
    have ht := TreeR.converges_add (TreeR.converges_mul ha hq)
        (TreeR.converges_mul (TreeR.converges_mul (TreeR.converges_add hz
            (TreeR.converges_neg (TreeR.converges_mul ha ha))) (omegaRealConverges_constant (H*H))) hv)
    have he : A*(A*T*H)+(𝟘+ -(A*A))*(H*H)*T = (A*H)*(A*H)*T := by
        rw [zero_add,neg_mul,neg_mul,mul_mul_mul_comm A H A H,
            ← show (𝟙 : F)*(A*(A*T*H))=A*(A*T*H) from one_mul _,
            ← c109_half_double]
        let i := PE.var o
        let j := PE.var (s o)
        let k := PE.var (s (s o))
        exact polyCheck_sound (lookup [A,T,H]) (show polyCheck
            ((k+k)*(i*(i*j*k))+ -(i*i*(k*k)*j)) (i*i*(k*k)*j) = true from by decide +kernel)
    rw [he] at ht
    apply change_limit ht
    exact fun i => BornCompression.matrix_energy _ _ _

theorem missing_tail (p : N) (x : V p) (c : TreeN → SixArm.Site) (m n : TreeN → TreeN)
        (hm : JointReduction.Deep m) :
        ConvergesTo (fun i => inputPrefix (fun k => SixArm.inlet p (c i) x (m i+k)) (n i)) 𝟘 := by
    apply small (fun i => input_nonneg _ _)
    intro k
    obtain ⟨l,hl⟩ := FixedOmega.single_source p x k
    obtain ⟨j,hj⟩ := hm l
    refine ⟨j,?_⟩
    intro i hi
    obtain ⟨r,hr⟩ := TreeN.exists_of_le (hj i hi)
    have h := (hl (c i)).1 r (n i)
    have h2 : (fun k => SixArm.inlet p (c i) x (m i+k)) =
            (fun k => SixArm.inlet p (c i) x (r+(l+k))) := by
        funext k
        rw [hr,TreeN.add_comm l r,TreeN.add_assoc]
    rw [h2]
    exact h


theorem shifted (p : N) (x : V p) (c : TreeN → SixArm.Site) (m n : TreeN → TreeN)
        (u : TreeN → C) (hu : ∀ i, r173RotationUnit (u i)) (hm : JointReduction.Deep m) :
        ConvergesTo (fun i => inputPrefix
            (SixArm.inlet p (c i) (SixArm.path p (c i) i (u i) x (m i))) (n i)) 𝟘 := by
    apply change_limit (missing_tail p x c m n hm)
    intro i
    apply congrArg (fun z => inputPrefix z (n i))
    funext j
    change (SixArm.read p (c i) (SixArm.path p (c i) i (u i) x (m i))).inlet j = _
    rw [SixArm.read_path p (c i) i (u i) (hu i),inlet_clock]
    rfl

theorem coast_energy (b : TreeN) (u : C) (hu : r173RotationUnit u) (v : C) (n : TreeN) :
        D (coast b u v n) = cl104Pow (R b) n * D v := by
    have he : cl104Pow (cl104A b) n*cl104Pow (cl104A b) n = cl104Pow (R b) n := by
        induction n with
        | nil => exact mul_one (𝟙 : F)
        | cons d n ih =>
            cases d
            change cl104Pow _ (s n) * cl104Pow _ (s n) = cl104Pow _ (s n)
            rw [cl104_pow_succ,cl104_pow_succ,mul_mul_mul_comm,ih]
            rfl
    have hp : D (r240Powers u n) = 𝟙 := power_unit _ hu _
    rw [coast,orbit _ _ _ (quiet_prepare v),creal_scale]
    change D (scale _ _) = _
    rw [scale_norm,he,outletPhase,r173Rotation_norm_mul,hp,mul_one]
    rfl

theorem moving_bank (p : N) (x : V p) (c : TreeN → SixArm.Site) (m : TreeN → TreeN)
        (u : TreeN → C) (hu : ∀ i, r173RotationUnit (u i)) (a t : F)
        (ha : ConvergesTo (fun i => cl104Pow (R i) (m i)) a)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t) :
        ConvergesTo (fun i => D (SixArm.bank p (c i) (SixArm.path p (c i) i (u i) x (m i)))) (a*t) := by
    let y := fun i => coast i (u i) (SixArm.bank p (c i) x) (m i)
    apply norm_move p (c o) _ y
    · exact change_limit (TreeR.converges_mul ha ht) (fun i => coast_energy i (u i) (hu i) _ _)
    apply small (fun i => norm_nonneg _)
    intro k
    obtain ⟨j,hj⟩ := FixedOmega.all_times p x k
    refine ⟨j,fun i hi => ?_⟩
    have h := hj i hi (c i) (u i) (hu i) o (m i)
    rw [TreeN.zero_add] at h
    exact h

end CNNA.BornLimit
