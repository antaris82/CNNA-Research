import ReadRigidity
import JointReduction

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.FiniteGain CNNA.EnclosingCut
open CNNA.ReadRigidity CNNA.JointReduction
namespace CNNA.OneHistory

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex
local notation "R" => nativeOutletSurvival
local infix:50 " ≤ₚ " => TreeN.PathLE

def amount (p : N) (c : SixArm.Site) (v : C) (a : A) (L b : TreeN) (u : C) (n : TreeN) : F :=
    let y := cut p c (SixArm.prepare p c v) a L
    SixArm.score p c b u plus y n + SixArm.score p c b u minus y n

theorem unchanged (p : N) (c : SixArm.Site) (v : C) (a : A)
        (ha : OmegaHaarAnchorLE (home c) a) (L : TreeN) :
        SixArm.read p c (cut p c (SixArm.prepare p c v) a L) = prepare v := by
    let x := P p a (SixArm.prepare p c v)
    have h := (complete_read p c a ha (SixArm.prepare p c v)).trans (SixArm.read_prepare p c v)
    have hb : SixArm.bank p c x = v := congrArg State.x h
    obtain ⟨h0,h1,h2,h3⟩ := omega_prefix_realization p c (SixArm.bank p c x) (SixArm.inlet p c x) L
    have hi : SixArm.inlet p c (preparePrefix p c (SixArm.bank p c x) (SixArm.inlet p c x) L) =
            fun _ => czero := by
        funext j
        rcases TreeN.le_or_lt L j with hj|hj
        · exact h3 j hj
        · exact (h2 j hj).trans (congrArg (fun z : State => z.inlet j) h)
    change SixArm.read p c (preparePrefix p c (SixArm.bank p c x) (SixArm.inlet p c x) L) = _
    rw [SixArm.read,h0,h1,hi,hb]
    rfl

theorem amount_eq (p : N) (c : SixArm.Site) (v : C) (hv : r173RotationUnit v) (a : A)
        (ha : OmegaHaarAnchorLE (home c) a) (L b : TreeN) (u : C) (hu : r173RotationUnit u) (n : TreeN) :
        amount p c v a L b u n = gain b n := by
    have h := SixArm.joint_ledger p c b u hu v hv n
    rw [SixArm.score_eq p c b u hu,SixArm.score_eq p c b u hu,SixArm.read_prepare] at h
    rw [amount,SixArm.score_eq p c b u hu,SixArm.score_eq p c b u hu,unchanged p c v a ha,gain,← h,
        add_assoc,add_neg_cancel,add_zero]

def Fits (g : TreeN → Prop) (s : TreeN → TreeN → F) (f : TreeN → F) (d : F) : Prop :=
    ∀ b, g b → ∀ n, s b n ≤ f n+d ∧ f n ≤ s b n+d

variable {g : TreeN → Prop} {s : TreeN → TreeN → F} {f : TreeN → F} {d : F}

theorem pointwise (hg : Unbounded g) (hs : ∀ b, g b → ∀ n, s b n = gain b n)
        (h : Fits g s f d) (n : TreeN) : f n ≤ d := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨j,hj⟩ := FixedOmega.uniform_gain n 𝟙 k
    obtain ⟨b,hb,hb'⟩ := hg j
    have hn := (hj b hb).1
    dsimp only at hn
    rw [mul_one,zero_add] at hn
    have hf := (h b hb' n).2
    rw [hs b hb' n,add_comm] at hf
    exact TreeR.le_trans hf (TreeR.add_le_add_left d hn)

private theorem upper {z : TreeN → F} {r a : F}
        (hc : ConvergesTo z r) (hz : ∀ n, z n ≤ a) : r ≤ a := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨j,hj⟩ := hc k
    exact TreeR.le_trans (hj j (TreeN.le_refl j)).2 (TreeR.add_le_add_right _ (hz j))

theorem total_limit (b : TreeN) : ConvergesTo (gain b) 𝟙 := by
    have eq : (fun n => sumRL (omegaChildPrefix n) (outletMass (R b))) =
            gain b := funext (outlet_mass_prefix (R b))
    rw [← eq]
    exact fixed_arity_mass_limit b

theorem lower (hg : Unbounded g) (hs : ∀ b, g b → ∀ n, s b n = gain b n)
        (h : Fits g s f d) : 𝟙 ≤ d+d := by
    obtain ⟨b,hb,hb'⟩ := hg o
    apply upper (total_limit b)
    intro n
    rw [← hs b hb' n]
    exact TreeR.le_trans (h b hb' n).1 (TreeR.add_le_add_right d (pointwise hg hs h n))

theorem full_cost (hg : Unbounded g) (hs : ∀ b, g b → ∀ n, s b n = gain b n)
        (h : Fits g s f d) (hf : ConvergesTo f 𝟙) : 𝟙 ≤ d :=
    upper hf (pointwise hg hs h)

theorem midpoint (hs : ∀ b, g b → ∀ n, s b n = gain b n) :
        Fits g s (fun _ => c109Half) c109Half := by
    intro b hb n
    rw [hs b hb n,c109_half_double]
    have hn : 𝟘 ≤ cl104Pow (R b) n := OmegaTerminalDecision.reserve_nonnegative b n
    have h := TreeR.add_le_add_left (gain b n) hn
    rw [add_zero,gain,add_assoc,neg_add_cancel,add_zero] at h
    have hf := TreeR.add_le_add_right c109Half (gain_nonneg b n)
    rw [zero_add] at hf
    exact ⟨h,hf⟩

theorem sharp (p : N) (c : SixArm.Site) (v : C) (hv : r173RotationUnit v)
        (e : TreeN → A) (L : TreeN → TreeN) (u : TreeN → C)
        (hu : ∀ b, r173RotationUnit (u b)) (hg : Unbounded g)
        (he : ∀ b, g b → OmegaHaarAnchorLE (home c) (e b)) :
        let z := fun b => amount p c v (e b) (L b) b (u b)
        Fits g z (fun _ => c109Half) c109Half ∧
        ∀ f d, Fits g z f d → 𝟙 ≤ d+d ∧ (ConvergesTo f 𝟙 → 𝟙 ≤ d) := by
    intro z
    have hs (b : TreeN) (hb : g b) (n : TreeN) : z b n = gain b n :=
        amount_eq p c v hv _ (he b hb) _ _ _ (hu b) n
    exact ⟨midpoint hs,fun _ _ h => ⟨lower hg hs h,full_cost hg hs h⟩⟩

end CNNA.OneHistory
