import Long11Result
import Clock11Zero
import Cert11Values

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperELagCoding
open CNNA.PaperECarry CNNA.PaperEAngle
open LocalStar.Rootless.PortBridge
open CNNA.PaperELimit CNNA.PaperFOutletLimit
namespace CNNA.PaperELag.Long

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "p" => D u
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

open CNNA.PaperEClock CNNA.PaperEPadding CNNA.NullScreen
local notation "L" => TreeN.PathLE
local notation "V" => R175Coordinates
local notation "N" => OmegaNode o

def reach := lag100+lag752
theorem h100 : L lag100 reach := TreeN.le_add _ _
theorem h752 : L lag752 reach := by
  unfold reach
  rw [TreeN.add_comm]
  exact TreeN.le_add _ _

def Request (l : TreeN) (a : F) := (l=lag100 ∧ a=C100) ∨ (l=lag752 ∧ a=C752)

theorem fits {l : TreeN} {a : F} (h : Request l a) : L l reach := by
  rcases h with ⟨e,_⟩|⟨e,_⟩
  · rw [e];exact h100
  rw [e];exact h752

theorem together (k : TreeN) :
    ∃ B, ∀ n, L B n → ∀ l a, Request l a →
      average (event l) n ≤ a + ofQ (eps k) ∧ a ≤ average (event l) n + ofQ (eps k) := by
  obtain ⟨a,ha⟩ := mean100.converges k
  obtain ⟨b,hb⟩ := mean752.converges k
  refine ⟨TreeN.maxN a b,fun n hn l v h => ?_⟩
  rcases h with ⟨t,r⟩|⟨t,r⟩
  · rw [t,r];exact ha n (TreeN.le_of_maxN_le_left hn)
  rw [t,r];exact hb n (TreeN.le_of_maxN_le_right hn)

theorem cubic_both (root : N) (k : TreeN) :
    ∃ B, ∀ n, L B n → ∃ K, ∀ j, L K j → ∀ l a, Request l a →
      let q := launch root cubicWindow j
      Observed root q l n (mark l) ∧
        ∀ m, Observed root q l n m → closeCount m n a k := by
  obtain ⟨B,hB⟩ := together k
  refine ⟨B,fun n hn => ?_⟩
  obtain ⟨K,hK⟩ := finite_cubic root n reach
  refine ⟨K,fun j hj l a e => ?_⟩
  obtain ⟨ht,hm⟩ := hK j hj l (fits e)
  refine ⟨ht,fun m h => ?_⟩
  rw [closeCount,measured,← (hm m h).2]
  exact hB n hn l a e

variable {root : N} (r : Setup root)

theorem common_run (h : gain r) (hκ : 𝟙 < r.κ) (k : TreeN) :
    ∃ B, ∀ n, L B n → ∃ D₀, ∀ E, L D₀ E →
      Scheduled r (coverage n reach) (gaps E) ∧
      ∀ (Λ : Lorentz) (z : V) (x y : F) l a, Request l a →
        Selected r (gaps E) n reach Λ z x y l (mark l) ∧
        ∀ m, Selected r (gaps E) n reach Λ z x y l m → closeCount m n a k := by
  obtain ⟨B,hB⟩ := together k
  refine ⟨B,fun n hn => ?_⟩
  obtain ⟨D₀,hD⟩ := sufficient r (coverage n reach) h hκ
  refine ⟨D₀,fun E hE => ⟨hD E hE,fun Λ z x y l a e => ?_⟩⟩
  obtain ⟨ht,hm⟩ := CNNA.PaperEClock.select r (gaps E) n reach (hD E hE) Λ z x y (fits e)
  refine ⟨ht,fun m h' => ?_⟩
  rw [closeCount,hm m h']
  exact hB n hn l a e

end CNNA.PaperELag.Long
