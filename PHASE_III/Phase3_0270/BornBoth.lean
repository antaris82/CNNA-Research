import Phase3_0270.BornReadout
import Phase3_0270.BornNest
import Phase3_0270.BornWindow
import Phase3_0270.NativeEuler
import Phase3_0270.BornFamily

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
open CNNA.BornCompression CNNA.BornLimit CNNA.BornEffect CNNA.JointReduction
namespace CNNA.BornBoth

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => omegaHaarCompletion_energy
local notation "Δ" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => r173RotationNorm
local notation "R" => nativeOutletSurvival
local notation "H" => c109Half
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

section Word
variable (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
local notation "P" => effect p c b u
local notation "T" => SixArm.path p c b u

def both (n : TreeN) (x : V p) : V p := A p (P false n x) (P true n x)
local notation "G" => both p c b u

theorem symmetric (hu : r173RotationUnit u) (n : TreeN) (x y : V p) :
        B p (G n x) y = B p x (G n y) := by
    rw [both,both,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        self p c b u hu,self p c b u hu]

theorem fixed (hu : r173RotationUnit u) (n : TreeN) (x : V p) :
        G n (G n x) = G n x := by
    have hl : P false n (P true n x) = Z p := cross p c b u hu false n x
    have hr : P true n (P false n x) = Z p := cross p c b u hu true n x
    unfold both
    rw [additive p c b u hu,additive p c b u hu,hl,hr,omegaHaarCompletion_add_zero,
        omegaHaarCompletion_zero_add,idem p c b u hu,idem p c b u hu]

theorem diag (hu : r173RotationUnit u) (n : TreeN) (x : V p) :
        W p (G n x) = B p (G n x) x := by
    rw [← omegaHaarCompletion_pair_self,← symmetric p c b u hu,fixed p c b u hu]

theorem two_scores (hu : r173RotationUnit u) (n : TreeN) (x : V p) :
        W p (G n x) = SixArm.score p c b u plus x n + SixArm.score p c b u minus x n := by
    rw [diag p c b u hu,both,omegaHaarCompletion_pair_add_left,diagonal p c b u hu,
        diagonal p c b u hu]
    rfl

theorem budget (hu : r173RotationUnit u) (n : TreeN) (x : V p) :
        W p (G n x) ≤ D (SixArm.bank p c x) + inputPrefix (SixArm.inlet p c x) n := by
    rw [← omega_prefix_balance p c b u hu x n,← two_scores p c b u hu]
    have h := TreeR.add_le_add_right (W p (G n x)) (norm_nonneg (SixArm.bank p c (T x n)))
    rw [zero_add] at h
    exact h

theorem supported (hu : r173RotationUnit u) (n : TreeN) (x : V p) :
        W p (G n x) =
        D (SixArm.bank p c (G n x)) + inputPrefix (SixArm.inlet p c (G n x)) n := by
    apply TreeR.le_antisymm
    · have h := budget p c b u hu n (G n x)
      rw [fixed p c b u hu] at h
      exact h
    rw [← omegaHaarCompletion_pair_self]
    exact ReadBudget.joint_budget p c (G n x) n

theorem bank_add (x y : V p) :
        SixArm.bank p c (A p x y) = c106Add (SixArm.bank p c x) (SixArm.bank p c y) := by
    unfold SixArm.bank c106Add
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]

theorem combine (a : F) (z v : C) :
        c106Add (matrix a (sign false z) v) (matrix a (sign true z) v) = scale a v := by
    have h (x y : F) : (x+y)*H + (x+ -y)*H = x := by
        rw [← right_distrib,add_add_add_comm,add_neg_cancel,add_zero,right_distrib,
            ← left_distrib,c109_half_double,mul_one]
    apply Prod.ext
    · change ((a+z.2)*v.1+z.1*v.2)*H + ((a+ -z.2)*v.1+(-z.1)*v.2)*H = a*v.1
      rw [right_distrib a,right_distrib a,neg_mul,neg_mul,add_assoc,add_assoc,← neg_add,h]
    · change (z.1*v.1+(a+ -z.2)*v.2)*H + ((-z.1)*v.1+(a+ -(-z.2))*v.2)*H = a*v.2
      rw [neg_neg,right_distrib a,right_distrib a,neg_mul,neg_mul,
          add_left_comm (z.1*v.1),add_left_comm (-(z.1*v.1))]
      have hh := h (a*v.2) (z.1*v.1 + -(z.2*v.2))
      rw [neg_add,neg_neg] at hh
      exact hh

theorem compressed (hu : r173RotationUnit u) (n : TreeN) (v : C) :
        SixArm.bank p c (G n (SixArm.prepare p c v)) = scale (gain b n) v := by
    rw [both,bank_add,BornAction.compressed p c b u hu,BornAction.compressed p c b u hu,combine]

theorem pure (hu : r173RotationUnit u) (n : TreeN) (v : C) :
        W p (G n (SixArm.prepare p c v)) = gain b n * D v := by
    rw [diag p c b u hu,BornAction.probe,compressed p c b u hu]
    change v.1*(gain b n*v.1)+v.2*(gain b n*v.2) = gain b n*(v.1*v.1+v.2*v.2)
    rw [mul_left_comm v.1,mul_left_comm v.2,left_distrib]


theorem scale_diff (a t : F) : a*t + -(a*a*t) = t*a*(𝟙 + -a) := by
    rw [left_distrib,mul_one,mul_neg,mul_comm t a,mul_right_comm]

theorem pure_defect (hu : r173RotationUnit u) (n : TreeN) (v : C) :
        inputPrefix (SixArm.inlet p c (G n (SixArm.prepare p c v))) n =
        D v * gain b n * (𝟙 + -gain b n) := by
    have h := supported p c b u hu n (SixArm.prepare p c v)
    rw [pure p c b u hu,compressed p c b u hu,scale_norm] at h
    rw [← scale_diff,h,add_comm (gain b n * gain b n * D v),add_assoc,add_neg_cancel,add_zero]

theorem difference_bound (hu : r173RotationUnit u) (n : TreeN) (x : V p) :
        W p (Δ p (G n x) (G n (SixArm.prepare p c (SixArm.bank p c x)))) ≤
            inputPrefix (SixArm.inlet p c x) n := by
    let y := SixArm.prepare p c (SixArm.bank p c x)
    let z := Δ p x y
    have hz : D (SixArm.bank p c z) = 𝟘 := by
        unfold z y
        rw [TruncatedScores.bank_difference,SixArm.prepared]
        unfold c106Diff r173RotationNorm
        simp only [add_neg_cancel,mul_zero,add_zero]
    have hi : SixArm.inlet p c z = SixArm.inlet p c x := by
        have h0 := congrArg State.inlet (SixArm.read_prepare p c (SixArm.bank p c x))
        change SixArm.inlet p c y = (fun _ => czero) at h0
        funext j
        unfold z
        rw [TruncatedScores.inlet_difference,h0]
        unfold c106Diff czero
        simp only [neg_zero,add_zero]
    rw [← r165SelfAdjoint_difference p (G n) (symmetric p c b u hu n)]
    have h := budget p c b u hu n z
    rw [hz,hi,zero_add] at h
    exact h

theorem inlet_add (x y : V p) (j : TreeN) :
        SixArm.inlet p c (A p x y) j =
            c106Add (SixArm.inlet p c x j) (SixArm.inlet p c y j) := by
    rw [SixArm.incoming_coords,SixArm.incoming_coords,SixArm.incoming_coords,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
    rfl

theorem shift (hu : r173RotationUnit u) (m n : TreeN) (x : V p) (j : TreeN) :
        SixArm.inlet p c (G (m+n) x) (m+j) = SixArm.inlet p c (G n (T x m)) j := by
    rw [both,both,inlet_add,inlet_add,BornTail.shift p c b u hu,BornTail.shift p c b u hu]

theorem ledger (hu : r173RotationUnit u) (m n : TreeN) (x : V p) :
        let y := G n (T x m)
        BornEscape.part p c (G (m+n) x) m n = W p y + -D (SixArm.bank p c y) := by
    intro y
    have e : (fun j => SixArm.inlet p c (G (m+n) x) (m+j)) = SixArm.inlet p c y :=
        funext (shift p c b u hu m n x)
    unfold y
    rw [BornEscape.part,e,supported p c b u hu,add_comm (D _),add_assoc,add_neg_cancel,add_zero]

end Word

theorem general_limit (p : N) (c : TreeN → SixArm.Site) (n : TreeN → TreeN) (x : TreeN → V p)
        (u : TreeN → C) (hu : ∀ i, r173RotationUnit (u i))
        (a t : F) (ha : ConvergesTo (fun i => gain i (n i)) a)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) (x i))) t)
        (hi : ConvergesTo (fun i => inputPrefix (SixArm.inlet p (c i) (x i)) (n i)) 𝟘) :
        let y := fun i => both p (c i) i (u i) (n i) (x i)
        ConvergesTo (fun i => W p (y i)) (a*t) ∧
        ConvergesTo (fun i => D (SixArm.bank p (c i) (y i))) (a*a*t) := by
    intro y
    let v := fun i => SixArm.bank p (c i) (x i)
    let z := fun i => both p (c i) i (u i) (n i) (SixArm.prepare p (c i) (v i))
    have hz : ConvergesTo (fun i => W p (z i)) (a*t) :=
        change_limit (TreeR.converges_mul ha ht) (fun i => pure p (c i) i (u i) (hu i) _ _)
    have hb : ConvergesTo (fun i => D (SixArm.bank p (c i) (z i))) (a*a*t) := by
        apply change_limit (TreeR.converges_mul (TreeR.converges_mul ha ha) ht)
        intro i
        unfold z
        rw [compressed p (c i) i (u i) (hu i),scale_norm]
    have hr : ConvergesTo (fun i => W p (Δ p (y i) (z i))) 𝟘 :=
        squeeze (fun _ => omegaHaarCompletion_energy_nonneg _ _)
            (fun i => difference_bound p (c i) i _ (hu i) (n i) (x i)) hi
    refine ⟨energy_move p y z hz hr,?_⟩
    apply norm_move p (c o) _ (fun i => SixArm.bank p (c i) (z i)) hb
    apply squeeze (fun i => norm_nonneg _) _ hr
    intro i
    change D (c106Diff _ _) ≤ W p (Δ p (y i) (z i))
    rw [← TruncatedScores.bank_difference]
    exact bank_le p (c i) _

def vector (p : N) (x : V p) (c : TreeN → SixArm.Site) (m n : TreeN → TreeN)
        (u : TreeN → C) (i : TreeN) : V p := both p (c i) i (u i) (m i + n i) x

theorem deep_limit (p : N) (x : V p) (c : TreeN → SixArm.Site) (m n : TreeN → TreeN)
        (u : TreeN → C) (hu : ∀ i, r173RotationUnit (u i))
        (t r a : F) (hm : Deep m)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hr : ConvergesTo (fun i => cl104Pow (R i) (m i)) r)
        (ha : ConvergesTo (fun i => gain i (n i)) a) :
        ConvergesTo (fun i => BornEscape.part p (c i) (vector p x c m n u i) (m i) (n i))
            ((r*t)*a*(𝟙 + -a)) := by
    let z := fun i => SixArm.path p (c i) i (u i) x (m i)
    obtain ⟨h,h'⟩ := general_limit p c n z u hu a (r*t) ha (moving_bank p x c m u hu r t hr ht)
        (shifted p x c m n u hu hm)
    rw [← scale_diff]
    apply change_limit (TreeR.converges_add h (TreeR.converges_neg h'))
    intro i
    exact ledger p (c i) i _ (hu i) (m i) (n i) x


open CNNA.BornReadout

theorem finite_tail (p : N) (x : V p) (c : TreeN → SixArm.Site)
        (u : TreeN → C) (hu : ∀ i, r173RotationUnit (u i))
        (n : TreeN → TreeN) (hn : Deep n) (t a : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (ha : ConvergesTo (fun i => gain i (n i)) a) :
        let v := fun i => both p (c i) i (u i) (n i) x
        ConvergesTo (fun i => BornEscape.part p (c i) (v i) (early n i) (TreeN.diff (early n i) (n i)))
            (t*a*(𝟙 + -a)) := by
    intro v
    obtain ⟨hm,hml,hg⟩ := BornReadout.split n hn
    let m := early n
    let k := fun i => TreeN.diff (m i) (n i)
    have hmn : ∀ i, m i+k i=n i := fun i => TreeN.add_diff (hml i)
    have h1 := split_gain m k a hg (change_limit ha (fun i => by rw [hmn]))
    have h2 := deep_limit p x c m k u hu t 𝟙 a hm ht (BornEscape.short_survival m hg) h1
    rw [one_mul] at h2
    apply change_limit h2
    intro i
    dsimp only [vector,v]
    rw [hmn]

theorem no_subsequence (p : N) (x : V p) (c : TreeN → SixArm.Site)
        (u : TreeN → C) (hu : ∀ i, r173RotationUnit (u i))
        (n : TreeN → TreeN) (hn : Deep n) (t a : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (ha : ConvergesTo (fun i => gain i (n i)) a) (hp : 𝟘 < t) (hl : 𝟘 < a) (hr : a < 𝟙)
        (j : TreeN → TreeN) (hj : Deep j) (y : V p) :
        ¬ OmegaHaarCompletionConverges p
            (fun i => both p (c (j i)) (j i) (u (j i)) (n (j i)) x) y := by
    have hh := finite_tail p x c u hu n hn t a ht ha
    have hpos : 𝟘 < t*a*(𝟙 + -a) := TreeR.mul_pos (TreeR.mul_pos hp hl) ((TreeR.pos_iff _).2 hr)
    exact BornEscape.no_subsequence p c (fun i => both p (c i) i (u i) (n i) x)
        (early n) (fun i => TreeN.diff (early n i) (n i)) (BornReadout.split n hn).1 hpos hh j hj y

theorem sum_zero_long (p : N) (x : V p) (c : TreeN → SixArm.Site) (m n : TreeN → TreeN)
        (u : TreeN → C) (hu : ∀ i, r173RotationUnit (u i))
        (t r : F) (hm : Deep m)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hr : ConvergesTo (fun i => cl104Pow (R i) (m i)) r) (hn : LongWindow n) :
        ConvergesTo (fun i => BornEscape.part p (c i) (vector p x c m n u i) (m i) (n i)) 𝟘 := by
    have h := deep_limit p x c m n u hu t r 𝟙 hm ht hr (BornEscape.long_gain n hn)
    rw [add_neg_cancel,mul_zero] at h
    exact h

open CNNA.BornEscape (embed part norm_embed)

theorem embed_add (p : N) (c : SixArm.Site) (x y : V p) (m n : TreeN) :
        embed p c (A p x y) m n = A p (embed p c x m n) (embed p c y m n) := by
    have h : Δ p (A p x y) y = x := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            add_assoc,add_neg_cancel,add_zero]
    have he := BornEscape.diff_embed p c (A p x y) y m n
    rw [h] at he
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_add_right,he,omegaHaarCompletion_pair_difference_right,
        add_assoc,neg_add_cancel,add_zero]

theorem pair_formula (p : N) (c : SixArm.Site) (x y : V p) (m n : TreeN) :
        B p (embed p c x m n) (embed p c y m n) =
            (part p c (A p x y) m n + -(part p c x m n + part p c y m n))*H := by
    let v := embed p c x m n
    let w := embed p c y m n
    have h : W p (A p v w) = (B p v w+B p v w)+(W p v+W p w) := by
        rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_comm p w v,omegaHaarCompletion_pair_self,
            omegaHaarCompletion_pair_self,add_comm (W p v),add_add_add_comm]
    rw [← norm_embed,← norm_embed,← norm_embed,embed_add,h,add_assoc,add_neg_cancel,add_zero,
        right_distrib,← left_distrib,c109_half_double,mul_one]

theorem interference (a t : F) :
        let z := (a*H)*(a*H)*t
        let w := a*t*H + -z
        (t*a*(𝟙 + -a) + -(w+w))*H = -z := by
    intro z w
    have half (x : F) : x*H + x*H = x := by rw [← left_distrib,c109_half_double,mul_one]
    have hz : z+z = a*a*t*H := by
        unfold z
        rw [mul_mul_mul_comm a H a H,mul_right_comm (a*a) (H*H) t,
            ← left_distrib,← left_distrib H,c109_half_double,mul_one]
    have hw : w+w = a*t + -(z+z) := by
        unfold w
        rw [add_add_add_comm,half,neg_add]
    have h2 : t*a*(𝟙 + -a) = (w+w) + -(z+z) := by
        rw [← scale_diff,hw,add_assoc,← neg_add,hz,half]
    rw [h2,add_comm (w+w),add_assoc,add_neg_cancel,add_zero,neg_mul,right_distrib,
        ← left_distrib,c109_half_double,mul_one]

theorem cross_limit (p : N) (x : V p) (c : TreeN → SixArm.Site) (m n : TreeN → TreeN)
        (t r a : F) (hm : Deep m)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hr : ConvergesTo (fun i => cl104Pow (R i) (m i)) r)
        (ha : ConvergesTo (fun i => gain i (n i)) a) :
        let v := fun d i => embed p (c i) (BornEscape.vector p x c m n d i) (m i) (n i)
        ConvergesTo (fun i => B p (v false i) (v true i)) (-((a*H)*(a*H)*(r*t))) := by
    intro v
    have hp := BornEscape.deep_limit p x c m n false t r a hm ht hr ha
    have hq := BornEscape.deep_limit p x c m n true t r a hm ht hr ha
    have hg := deep_limit p x c m n rotor rotor_unit t r a hm ht hr ha
    have hh := TreeR.converges_mul
        (TreeR.converges_add hg (TreeR.converges_neg (TreeR.converges_add hp hq)))
        (omegaRealConverges_constant H)
    rw [interference] at hh
    apply change_limit hh
    intro i
    exact pair_formula p (c i) _ _ _ _


open CNNA.BornApprox (restrictInput fixed_fits)
open CNNA.BornTerminal (Graph)

def residual (p : N) (c : SixArm.Site) (m : TreeN) (y : V p) : V p :=
    Δ p y (restrictInput p c m y)

theorem residual_add (p : N) (c : SixArm.Site) (m : TreeN) (y z : V p) :
        residual p c m (A p y z) = A p (residual p c m y) (residual p c m z) := by
    have h : Δ p (A p y z) z = y := by
        apply omegaHaarCompletion_pair_ext p
        intro w
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            add_assoc,add_neg_cancel,add_zero]
    have he := BornWindow.sub p c m (A p y z) z
    rw [h] at he
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold residual
    rw [he]
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        neg_add,neg_neg]
    rw [add_add_add_comm (B p w y) (_+_),add_assoc (-_),add_neg_cancel,add_zero]

theorem uniform_tail (p : N) (x : V p) (k : TreeN) :
        ∃ j, ∀ (m : TreeN), j ≤ₚ m → ∀ (c : SixArm.Site) (b : TreeN) (u : C),
        r173RotationUnit u → ∀ y z : V p, Graph p c b u false x y → Graph p c b u true x z →
        W p (A p (residual p c m y) (residual p c m z)) ≤ ofQ (eps k) := by
    obtain ⟨j,hj⟩ := TruncatedScores.input_uniform p x k
    refine ⟨j,?_⟩
    intro m hm c b u hu y z hy hz
    have h := BornTerminal.complete p c b u hu x y z hy hz
    obtain ⟨hb,hi,_⟩ := StreamSynthesis.limit_read p c _ _ _ h
    rw [← residual_add,residual,restrictInput,hb,hi]
    apply p3c_limit_sqdist_bound p _ _ h m m
    intro n hn
    rw [StreamSynthesis.prefix_dist _ _ _ _ m n hn]
    obtain ⟨l,rfl⟩ := TreeN.exists_of_le hn
    rw [prefix_concat,add_assoc,add_neg_cancel,add_zero]
    exact hj m hm c l

theorem terminal_joint (p : N) (x : V p) (c : TreeN → SixArm.Site) (m : TreeN → TreeN)
        (u : TreeN → C) (hu : ∀ i, r173RotationUnit (u i)) (hm : Deep m)
        (y z : TreeN → V p)
        (hy : ∀ i, Graph p (c i) i (u i) false x (y i))
        (hz : ∀ i, Graph p (c i) i (u i) true x (z i)) :
        ConvergesTo (fun i => W p (A p (residual p (c i) (m i) (y i))
            (residual p (c i) (m i) (z i)))) 𝟘 := by
    apply small (fun i => omegaHaarCompletion_energy_nonneg _ _)
    intro k
    obtain ⟨j,hj⟩ := uniform_tail p x k
    obtain ⟨l,hl⟩ := hm j
    exact ⟨l,fun i hi => hj (m i) (hl i hi) (c i) i (u i) (hu i) _ _ (hy i) (hz i)⟩

theorem polar (p : N) (v w : V p) :
        B p v w = (W p (A p v w) + -(W p v + W p w))*H := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_comm p w v,omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_self,add_comm (W p v),add_add_add_comm,add_assoc,
        add_neg_cancel,add_zero,right_distrib,← left_distrib,c109_half_double,mul_one]

theorem terminal_cross (p : N) (x : V p) (c : TreeN → SixArm.Site) (m : TreeN → TreeN)
        (hm : Deep m) (t r : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hr : ConvergesTo (fun i => cl104Pow (R i) (m i)) r)
        (y z : TreeN → V p)
        (hy : ∀ i, Graph p (c i) i (rotor i) false x (y i))
        (hz : ∀ i, Graph p (c i) i (rotor i) true x (z i)) :
        ConvergesTo (fun i => B p (residual p (c i) (m i) (y i))
            (residual p (c i) (m i) (z i))) (-((r*t)*(H*H))) := by
    have h := terminal_joint p x c m rotor rotor_unit hm y z hy hz
    have h1 := BornWindow.residual_limit p x c false _ y (fixed_fits p x c false) hy m hm t r ht hr
    have h2 := BornWindow.residual_limit p x c true _ z (fixed_fits p x c true) hz m hm t r ht hr
    have hh := TreeR.converges_mul
        (TreeR.converges_add h (TreeR.converges_neg (TreeR.converges_add h1 h2)))
        (omegaRealConverges_constant H)
    rw [zero_add,neg_mul,right_distrib,← left_distrib,c109_half_double,mul_one] at hh
    exact change_limit hh (fun i => polar p _ _)


open CNNA.NativeEuler

theorem scaled (p : N) (x : V p) (c : TreeN → SixArm.Site)
        (u : TreeN → C) (hu : ∀ i, r173RotationUnit (u i))
        (n : TreeN → TreeN) (hn : Deep n) (t τ : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hτ : ConvergesTo (fun i => EarlyInlet.scaledTime i (n i)) τ) :
        ∃ y, ExpNeg (ofQ sixteenQ * τ) y ∧
        let v := fun i => both p (c i) i (u i) (n i) x
        ConvergesTo (fun i => part p (c i) (v i) (early n i) (TreeN.diff (early n i) (n i)))
            (t*(𝟙 + -y)*y) ∧
        (𝟘 < t → 𝟘 < τ → ∀ j, Deep j → ∀ z, ¬ OmegaHaarCompletionConverges p
            (fun i => v (j i)) z) := by
    obtain ⟨y,hy,ha⟩ := scaled_exists n τ hτ
    have hh : 𝟙 + -(𝟙 + -y) = y := by rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    refine ⟨y,hy,?_,?_⟩
    · have h := finite_tail p x c u hu n hn t _ ht ha
      rw [hh] at h
      exact h
    intro hp hτ' j hj z
    obtain ⟨h0,h1⟩ := scaled_positive τ y hτ' hy
    have h2 : (𝟙 + -y) < 𝟙 := (TreeR.pos_iff _).1 (hh.symm ▸ h0)
    exact no_subsequence p x c u hu n hn t _ ht ha hp h1 h2 j hj z

theorem terminal (p : N) (x : V p) (c : TreeN → SixArm.Site) (m : TreeN → TreeN)
        (hm : Deep m) (t r : F)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hr : ConvergesTo (fun i => cl104Pow (R i) (m i)) r) :
        ∃ y z : TreeN → V p, (∀ i, Graph p (c i) i (rotor i) false x (y i)) ∧
        (∀ i, Graph p (c i) i (rotor i) true x (z i)) ∧
        (∀ i, B p (y i) (z i) = 𝟘) ∧
        let v := fun i => residual p (c i) (m i) (y i)
        let w := fun i => residual p (c i) (m i) (z i)
        let q := r*t*(H*H)
        ConvergesTo (fun i => W p (v i)) q ∧
        ConvergesTo (fun i => W p (w i)) q ∧
        ConvergesTo (fun i => B p (v i) (w i)) (-q) ∧
        ConvergesTo (fun i => W p (A p (v i) (w i))) 𝟘 := by
    obtain ⟨y,hy⟩ := BornFamily.simultaneous p c false x
    obtain ⟨z,hz⟩ := BornFamily.simultaneous p c true x
    exact ⟨y,z,hy,hz,
        fun i => BornTerminal.opposite p (c i) i _ (rotor_unit i) false x (y i) x (z i) (hy i) (hz i),
        BornWindow.residual_limit p x c false _ y (fixed_fits p x c false) hy m hm t r ht hr,
        BornWindow.residual_limit p x c true _ z (fixed_fits p x c true) hz m hm t r ht hr,
        terminal_cross p x c m hm t r ht hr y z hy hz,
        terminal_joint p x c m rotor rotor_unit hm y z hy hz⟩

end CNNA.BornBoth
