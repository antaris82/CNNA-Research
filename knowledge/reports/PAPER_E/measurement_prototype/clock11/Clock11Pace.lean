import Clock11Pair

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService CNNA.PaperEPadding
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
open CNNA.NullScreen CNNA.PaperEScreen

namespace CNNA.PaperEClock
open CNNA.IntrinsicCounter
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "num" => (TreeR.natR : TreeN → F)
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
local notation "U" => r173RotationOne
local notation "drv" => CNNA.PaperEActivation.drive
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "V" => R175Coordinates
local notation "W" => CNNA.PaperEScreen.total q

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

local notation "P" => CNNA.PaperEActivation.price
local notation "Mx" => TreeN.maxN
local notation "ph" => CNNA.PaperEPadding.path

theorem slow (h : gain r) (hκ : 𝟙 < r.κ) (B : TreeN) :
    ∃ D, ∀ E, L D E → Scheduled r n (gaps E) ∧ L B (period E) := by
    obtain ⟨D,hD⟩ := sufficient r n h hκ
    refine ⟨Mx D B,fun E he => ⟨hD E (TreeN.le_of_maxN_le_left he),?_⟩⟩
    exact TreeN.le_trans (TreeN.le_of_maxN_le_right he)
        (TreeN.le_trans (TreeN.le_add E E)
          (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_trans (TreeN.le_succ _)
            (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)))))

def lastFill (bonus : TreeN → TreeN) : TreeN → TreeN
    | [] => o
    | [_] => o
    | [_,_] => o
    | [_,_,_] => bonus o
    | _::_::_::_::t => lastFill (fun j => bonus (s j)) t

theorem last_only (bonus : TreeN → TreeN) (k : TreeN) :
    lastFill bonus (tick k) = o ∧
    lastFill bonus (s (tick k)) = o ∧
    lastFill bonus (s (s (tick k))) = o ∧
    lastFill bonus (s (s (s (tick k)))) = bonus k := by
    induction k generalizing bonus with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons h k ih => cases h; exact ih (fun j => bonus (s j))

def slack (goal : TreeN → TreeN) (k : TreeN) :=
    TreeN.diff (span d k u) (Mx (span d k u) (goal k))

def paced (goal : TreeN → TreeN) (t : TreeN) := d t + lastFill (slack d goal) t

theorem adjust (goal : TreeN → TreeN) (k : TreeN) :
    span (paced d goal) k u = Mx (span d k u) (goal k) := by
    have h : span (paced d goal) k u = span d k u + slack d goal k := by
        obtain ⟨h₁,h₂,h₃,h₄⟩ := last_only (slack d goal) k
        have four (e : TreeN → TreeN) : span e k u =
            tick u + (((e (tick k) + e (s (tick k))) + e (s (s (tick k)))) +
                e (s (s (s (tick k))))) := by
            change tick u + (o + e (tick k+o) + e (tick k+u) +
                e (tick k+TreeN.two) + e (tick k+s TreeN.two)) = _
            simp only [show TreeN.two = s u from rfl,show u = s o from rfl,TreeN.add_succ,
                TreeN.add_zero,TreeN.zero_add]
        rw [four,four]
        simp only [paced,h₁,h₂,h₃,h₄,TreeN.add_zero,TreeN.add_assoc]
    exact h.trans (TreeN.add_diff (TreeN.le_maxN_left _ _))

theorem test_next (g : FFLateralSite) {κ K y : F} {j b : TreeN} (hκ : 𝟙 ≤ κ)
    (ht : testRow p g κ K y j b) : testRow p g κ K y j (s b) := by
    let x := y + -((num j+𝟙)*P)
    let v := CNNA.PaperEWindow.contact p g K x (ffDRPPhaseReady p g)
    have hv : Live p g v := live_contact p g _ _ (ready_live p g)
    change y ≤ (num j+𝟙)*P ∨ 𝟙 ≤ κ * lamp p g (CNNA.PaperERegeneration.orbit p g κ v b)
    cases b with
    | nil =>
        rcases ht with hc|hw
        · exact Or.inl hc
        · right
          have hs : Stored p g v := contact_span p g _ _ (ready_live p g).1 (fun _ => Or.inr hw)
          change 𝟙 ≤ κ * lamp p g v
          rw [stored_lamp p g hs hv.2,mul_one]
          exact hκ
    | cons c b =>
        rcases ht with hc|hw
        · exact Or.inl hc
        · right
          have hr := live_orbit p g κ hv b
          change 𝟙 ≤ κ * lamp p g (renew p g κ (CNNA.PaperERegeneration.orbit p g κ v b))
          rw [(saturated p g hr hw).2,mul_one]
          exact hκ

theorem test_pad (g : FFLateralSite) {κ K y : F} {j b c : TreeN} (hκ : 𝟙 ≤ κ)
    (ht : testRow p g κ K y j b) (hl : L b c) : testRow p g κ K y j c := by
    obtain ⟨v,hv⟩ := TreeN.exists_of_le hl
    rw [hv]
    clear hv hl
    induction v with
    | nil => change testRow p g κ K y j (b+o); rw [TreeN.add_zero]; exact ht
    | cons d v ih =>
        cases d
        change testRow p g κ K y j (b+s v)
        rw [TreeN.add_succ]
        exact test_next g hκ ih

theorem lag_more (goal : TreeN → TreeN) (a t : TreeN) :
    L (lag a d t) (lag a (paced d goal) t) := by
    rcases TreeN.le_or_lt a t with h|h
    · obtain ⟨b,hb⟩ := TreeN.exists_of_le h
      rw [hb,lag_add,lag_add,paced]
      exact TreeN.le_add _ _
    · rw [lag_zero d h,lag_zero (paced d goal) h]
      exact TreeN.le_refl _

def rowChecks : Prop :=
    ∀ i, rowTests p r.g r.κ r.K
        (received p r.c (routed p r.c r.T r.z r.a r.b) n r.z i)
        (lag (ph r.a r.b i) d) (station (ph r.a r.b i) n)

theorem pace_rows (h : gain r) (hκ : 𝟙 ≤ r.κ) (ht : rowChecks r n d) (goal : TreeN → TreeN) :
    rowChecks r n (paced d goal) ∧ Scheduled r n (paced d goal) ∧
    ∀ k, span (paced d goal) k u = Mx (span d k u) (goal k) := by
    have hh : rowChecks r n (paced d goal) :=
        fun i t hl j lo hi => test_pad r.g hκ (ht i t hl j lo hi) (lag_more d goal _ t)
    exact ⟨hh,sufficient_variable r n _ h hh,adjust d goal⟩

theorem any_pace (h : gain r) (hκ : 𝟙 < r.κ) :
    ∃ D, ∀ goal, Scheduled r n (paced (gaps D) goal) ∧
        ∀ k, span (paced (gaps D) goal) k u = Mx (period D) (goal k) := by
    obtain ⟨D,hD⟩ := CNNA.PaperEPadding.actual r.g r.hh r.z r.a r.b n h.1 h.2 hκ
    refine ⟨D,fun goal => ⟨?_,fun k => ?_⟩⟩
    · have hp : Prep (CNNA.PaperESpace.stream p q n) (paced (gaps D) goal) (tick n) D := by
          intro t ht
          rcases two_gaps p n D t ht with hc|hl
          · exact Or.inl hc
          · exact Or.inr (TreeN.le_trans hl (TreeN.le_add _ _))
      intro k hk i
      dsimp only [snapshot]
      rw [← row_epoch,pick_run]
      obtain ⟨m,hm⟩ := TreeN.exists_of_le (variable_reserve r.a r.b (paced (gaps D) goal) i false hk)
      unfold runAt
      rw [hm]
      exact hD _ hp k hk i false m
    · rw [adjust,fixed_span,TreeN.one_mul]

end CNNA.PaperEClock
