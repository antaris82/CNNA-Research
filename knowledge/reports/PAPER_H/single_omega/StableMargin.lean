import JointReduction

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.RealProtectedDecision
open CNNA.ReducedScores CNNA.ReducedDecision CNNA.JointReduction
namespace CNNA.StableMargin

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => OmegaHaarAnchorIndex
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE

def Margin (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (x : V p) (n k : TreeN) : Prop :=
    let l := SixArm.score p c b u plus x
    let r := SixArm.score p c b u minus x
    ∀ j, l j + r j + E k ≤ l n + l n

theorem protected_iff (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (n : TreeN) :
        Protected p c b u hu x n ↔ ∃ k, Margin p c b u x n k := by
    constructor
    · rintro ⟨t,ht,_,hs⟩
      let l := omegaLedger p c b u hu x t ht
      have hh := (left_lock_iff_majority (l.balance n)).mp (hs n (TreeN.le_refl n))
      obtain ⟨v,hv,hg⟩ := positive_gap_from_apart hh
      obtain ⟨k,hk⟩ := small_double hv
      have he : E k + E k < v := hk
      refine ⟨k,?_⟩
      intro j
      have h := TreeR.add_le_add_left (l.left j+l.right j) (l.nonnegativeRest j)
      rw [add_zero,l.balance] at h
      have ha : 𝟘 ≤ E k := by
          rw [← ofQ_zero]
          exact ofQ_le_ofQ (eps_nonneg _)
      have h2 := TreeR.add_le_add_left (E k) ha
      rw [add_zero] at h2
      have he' := TreeR.le_trans h2 (TreeR.le_of_lt he)
      have h3 := TreeR.le_trans (TreeR.add_le_add h he') hg
      change l.left j+l.right j+E k ≤ l.left n+l.left n at h3
      have hr := omega_ledger_reads p c b u hu x t ht
      rw [(hr j).1,(hr j).2.1,(hr n).1] at h3
      exact h3
    rintro ⟨k,hk⟩
    obtain ⟨t,ht,ht'⟩ := inlet_total_exists p c x
    let l := omegaLedger p c b u hu x t ht'
    obtain ⟨v,w,hv,hw,htm⟩ := omega_terminal_exists p c b u hu x t ht' ht
    have hc := TreeR.converges_add (TreeR.converges_add hv hw) (omegaRealConverges_constant (E k))
    have hm := TreeR.lub_of_monotone_converges
        (f:=fun i => l.left i+l.right i+E k)
        (fun _ _ h => TreeR.add_le_add_right _
          (TreeR.add_le_add (l.accounts_monotone h).1 (l.accounts_monotone h).2)) hc
    have ha : v+w+E k ≤ l.left n+l.left n := by
        apply hm.2
        rintro z ⟨j,rfl⟩
        have hr := omega_ledger_reads p c b u hu x t ht'
        change l.left j+l.right j+E k ≤ _
        rw [(hr j).1,(hr j).2.1,(hr n).1]
        exact hk j
    have hp : 𝟘 < E k := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    have hlt := TreeR.add_lt_add_right (v+w) hp
    rw [zero_add,add_comm (E k)] at hlt
    have h := TreeR.lt_of_lt_of_le hlt ha
    rw [htm.1] at h
    exact ⟨t,ht',ht,l.stable_left ((left_lock_iff_majority (l.balance n)).mpr h)⟩

private theorem move {a d v w : F} {k : TreeN}
        (ha : d ≤ a+E (s (s k))) (hv : v ≤ w+E (s (s k))) (h : a+E k ≤ v) :
        d+E (s k) ≤ w := by
    have e : (d+E (s k)) + E (s (s k)) ≤ a+E k := by
        have h1 := TreeR.add_le_add_right (E (s k)+E (s (s k))) ha
        rw [← add_assoc d,add_assoc a,add_comm (E (s k)),← add_assoc (E (s (s k))),half,half] at h1
        exact h1
    have ht := TreeR.add_le_add_right (-(E (s (s k))))
        (TreeR.le_trans e (TreeR.le_trans h hv))
    rw [add_assoc (d+_),add_neg_cancel,add_zero,add_assoc w,add_neg_cancel,add_zero] at ht
    exact ht

theorem transfer (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (x y : V p) (n k : TreeN)
        (h : ∀ j d, Near (s (s (s k)))
            (SixArm.score p c b u (weight d) y j) (SixArm.score p c b u (weight d) x j))
        (hm : Margin p c b u x n k) : Margin p c b u y n (s k) := by
    intro j
    have h1 := TreeR.add_le_add (h j false).1 (h j true).1
    have h2 := TreeR.add_le_add (h n false).2 (h n false).2
    rw [add_add_add_comm,half] at h1 h2
    exact move h1 h2 (hm j)

theorem robust_iff (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) (n : TreeN) :
        Protected p c b u hu x n ↔
        ∃ (k : TreeN) (a : A) (m : TreeN), ∀ e, OmegaHaarAnchorLE a e → ∀ L, m ≤ₚ L →
            Margin p c b u (cut p c x e L) n k := by
    rw [protected_iff]
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨a,m,ha⟩ := joint_uniform p x (s (s (s k)))
      exact ⟨s k,a,m,fun e he L hL => transfer p c b u x _ n k (ha e he L hL c b u hu) hk⟩
    rintro ⟨k,a,m,ha⟩
    obtain ⟨d,r,hd⟩ := joint_uniform p x (s (s (s k)))
    obtain ⟨e,he,he'⟩ := omegaHaarAnchorLE_common a d
    let L := TreeN.maxN m r
    have hx := hd e he' L (TreeN.le_maxN_right _ _) c b u hu
    exact ⟨s k,transfer p c b u _ x n k (fun j q => ⟨(hx j q).2,(hx j q).1⟩)
        (ha e he L (TreeN.le_maxN_left _ _))⟩

theorem fixed_word (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (hu : r173RotationUnit u)
        (x : V p) :
        ∃ v w : F, ConvergesTo (SixArm.score p c b u plus x) v ∧
        ConvergesTo (SixArm.score p c b u minus x) w ∧
        (w < v ↔ ∃ (n k : TreeN) (a : A) (m : TreeN), ∀ e, OmegaHaarAnchorLE a e →
            ∀ L, m ≤ₚ L → Margin p c b u (cut p c x e L) n k) := by
    obtain ⟨t,ht,v,w,hc,hv,hw,hd,hT,_⟩ := omega_complete_decision p c b u hu x
    let l := omegaLedger p c b u hu x t ht
    refine ⟨v,w,hv,hw,?_⟩
    constructor
    · intro hg
      obtain ⟨n,hn⟩ := l.finite_certificate_left hT hd hg
      exact ⟨n,(robust_iff p c b u hu x n).mp ⟨t,ht,hc,hn⟩⟩
    rintro ⟨n,hn⟩
    obtain ⟨r,hr,hc',hs⟩ := (robust_iff p c b u hu x n).mpr hn
    have he := TreeR.limit_unique hc' hc
    subst r
    exact l.terminal_left_gap_of_fire hT (hs n (TreeN.le_refl n))

end CNNA.StableMargin
