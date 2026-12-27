import Phase3_0270.BornLimit
import Phase3_0270.BornEffect

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornAction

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

open CNNA.BornCompression CNNA.BornLimit CNNA.BornEffect

theorem probe (p : N) (c : SixArm.Site) (x : V p) (v : C) :
        B p x (SixArm.prepare p c v) = dot v (SixArm.bank p c x) := by
    rw [omegaHaarCompletion_pair_comm,SixArm.prepare,r169Frame_pair_left]
    rfl

theorem prepared_score (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (d : Bool) (n : TreeN) (v : C) :
        SixArm.score p c b u (weight d) (SixArm.prepare p c v) n =
            form (gain b n) (sign d (outletFiniteMoment (R b) u n)) v := by
    rw [SixArm.score_eq p c b u hu,SixArm.read_prepare]
    exact quiet_form b u hu (prepare v) (quiet_prepare v) d n

theorem compressed (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (d : Bool) (n : TreeN) (v : C) :
        SixArm.bank p c (effect p c b u d n (SixArm.prepare p c v)) =
            matrix (gain b n) (sign d (outletFiniteMoment (R b) u n)) v := by
    apply identify (fun x => SixArm.bank p c (effect p c b u d n (SixArm.prepare p c x)))
    · intro x y
      rw [← probe,← probe,BornEffect.self p c b u hu,omegaHaarCompletion_pair_comm]
    intro x
    rw [← probe,BornEffect.diagonal p c b u hu,prepared_score p c b u hu]

theorem finite_defect (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (d : Bool) (n : TreeN) (v : C) :
        let a := gain b n
        let z := outletFiniteMoment (R b) u n
        inputPrefix (SixArm.inlet p c (effect p c b u d n (SixArm.prepare p c v))) n =
        (𝟙+ -a)*form a (sign d z) v + (a*a+ -D z)*(H*H)*D v := by
    intro a z
    have h := BornEffect.support p c b u hu d n (SixArm.prepare p c v)
    rw [BornEffect.energy p c b u hu,prepared_score p c b u hu,compressed p c b u hu,
        matrix_energy,signed_norm] at h
    apply CRing.add_left_cancel (a := a*form a (sign d z) v+(D z+ -(a*a))*(H*H)*D v)
    rw [← h]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    let m := PE.var (s (s (s (s o))))
    exact polyCheck_sound (lookup [a,form a (sign d z) v,D z,H*H,D v]) (show polyCheck j
        ((i*j+(k+ -(i*i))*l*m)+((PE.one+ -i)*j+(i*i+ -k)*l*m)) = true from by decide +kernel)

theorem pure_limit (p : N) (c : TreeN → SixArm.Site) (n : TreeN → TreeN) (v : TreeN → C)
        (d : Bool) (a t : F) (ha : ConvergesTo (fun i => gain i (n i)) a)
        (ht : ConvergesTo (fun i => D (v i)) t) :
        let y := fun i => effect p (c i) i (rotor i) d (n i) (SixArm.prepare p (c i) (v i))
        ConvergesTo (fun i => W p (y i)) (a*t*H) ∧
        ConvergesTo (fun i => D (SixArm.bank p (c i) (y i))) ((a*H)*(a*H)*t) := by
    intro y
    have h := signed_small n d
    constructor
    · apply change_limit (form_limit _ _ _ a t ha h ht)
      intro i
      unfold y
      rw [BornEffect.energy p (c i) i _ (rotor_unit i),prepared_score p (c i) i _ (rotor_unit i)]
      rfl
    apply change_limit (matrix_limit _ _ _ a t ha h ht)
    intro i
    unfold y
    rw [compressed p (c i) i _ (rotor_unit i)]
    rfl


theorem difference_bound (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (d : Bool) (n : TreeN) (x : V p) :
        W p (Δ p (effect p c b u d n x) (effect p c b u d n (SixArm.prepare p c (SixArm.bank p c x)))) ≤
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
    rw [← BornEffect.diff p c b u hu,BornEffect.energy p c b u hu,SixArm.score_eq p c b u hu]
    have h : D (SixArm.read p c z).x + inputPrefix (SixArm.read p c z).inlet n =
            inputPrefix (SixArm.inlet p c x) n := by
        change D (SixArm.bank p c z) + inputPrefix (SixArm.inlet p c z) n = _
        rw [hz,hi,zero_add]
    rw [← h]
    cases d
    · exact prefix_plus_bound b u hu (SixArm.read p c z) n
    · exact prefix_minus_bound b u hu (SixArm.read p c z) n

theorem general_limit (p : N) (c : TreeN → SixArm.Site) (n : TreeN → TreeN) (x : TreeN → V p)
        (d : Bool) (a t : F) (ha : ConvergesTo (fun i => gain i (n i)) a)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) (x i))) t)
        (hi : ConvergesTo (fun i => inputPrefix (SixArm.inlet p (c i) (x i)) (n i)) 𝟘) :
        let y := fun i => effect p (c i) i (rotor i) d (n i) (x i)
        ConvergesTo (fun i => W p (y i)) (a*t*H) ∧
        ConvergesTo (fun i => D (SixArm.bank p (c i) (y i))) ((a*H)*(a*H)*t) := by
    intro y
    let v := fun i => SixArm.bank p (c i) (x i)
    let z := fun i => effect p (c i) i (rotor i) d (n i) (SixArm.prepare p (c i) (v i))
    have hh := pure_limit p c n v d a t ha ht
    have hr : ConvergesTo (fun i => W p (Δ p (y i) (z i))) 𝟘 :=
        squeeze (fun _ => omegaHaarCompletion_energy_nonneg _ _)
            (fun i => difference_bound p (c i) i _ (rotor_unit i) d (n i) (x i)) hi
    refine ⟨energy_move p y z hh.1 hr,?_⟩
    apply norm_move p (c o) _ (fun i => SixArm.bank p (c i) (z i)) hh.2
    apply squeeze (fun i => norm_nonneg _) _ hr
    intro i
    change D (c106Diff _ _) ≤ W p (Δ p (y i) (z i))
    rw [← TruncatedScores.bank_difference]
    exact bank_le p (c i) _

theorem shifted_limit (p : N) (x : V p) (c : TreeN → SixArm.Site) (m n : TreeN → TreeN)
        (d : Bool) (t r a : F) (hm : JointReduction.Deep m)
        (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hr : ConvergesTo (fun i => cl104Pow (R i) (m i)) r)
        (ha : ConvergesTo (fun i => gain i (n i)) a) :
        let z := fun i => SixArm.path p (c i) i (rotor i) x (m i)
        let y := fun i => effect p (c i) i (rotor i) d (n i) (z i)
        ConvergesTo (fun i => SixArm.score p (c i) i (rotor i) (weight d) (z i) (n i)) (a*(r*t)*H) ∧
        ConvergesTo (fun i => D (SixArm.bank p (c i) (y i))) ((a*H)*(a*H)*(r*t)) := by
    intro z y
    have h := general_limit p c n z d a (r*t) ha (moving_bank p x c m rotor rotor_unit r t hr ht)
        (shifted p x c m n rotor rotor_unit hm)
    exact ⟨change_limit h.1 (fun i => (BornEffect.energy p (c i) i _ (rotor_unit i) d (n i) (z i)).symm),h.2⟩

end CNNA.BornAction
