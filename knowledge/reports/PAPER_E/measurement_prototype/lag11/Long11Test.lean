import Long11Geometry
import Clock11Gate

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
set_option maxHeartbeats 140000
set_option maxRecDepth 8192

open CNNA.PaperEClock CNNA.PaperEPadding CNNA.NullScreen
local notation "L" => TreeN.PathLE
local notation "V" => R175Coordinates
local notation "N" => OmegaNode o
variable {root : N}

def Gated (r : Setup root) (n : TreeN) (d : TreeN → TreeN) (τ ρ : F)
    (read : Bool → TreeN → F) (l : TreeN) (f : TreeN → Bool) : Prop :=
  ∀ i, TreeN.PathLT i n → (f i = true ↔
    hit r (coverage n reach) d τ ρ read true i ∧
    hit r (coverage n reach) d τ ρ read false (i+l))

def Test (r : Setup root) (n : TreeN) (d : TreeN → TreeN) (k : TreeN) : Prop :=
  Scheduled r (coverage n reach) d ∧
  ∀ τ ρ, 𝟘 < τ → ρ+ρ < τ * num (CNNA.PaperETrain.tick u) →
    ∀ (read : Bool → TreeN → F) (Λ : Lorentz) (z : V) (x : Bool → F),
    bounded r (coverage n reach) d τ ρ read Λ z x →
    ∀ l a, Request l a →
    Gated r n d τ ρ read l (mark l) ∧
    ∀ f, Gated r n d τ ρ read l f → closeCount f n a k

theorem gate_checkpoints (k : TreeN) :
    ∃ B, ∀ n, L B n → ∀ (r : Setup root) d, Scheduled r (coverage n reach) d → Test r n d k := by
  obtain ⟨B,hB⟩ := together k
  refine ⟨B,fun n hn r d hs => ⟨hs,?_⟩⟩
  intro τ ρ ht hr read Λ z x hb l a he
  have ok := always_separated d ht hr
  have g (i : TreeN) (hi : TreeN.PathLT i n) :=
    jitter_pair r (coverage n reach) d hs hb ok (k:=i) (l:=l)
      (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _
        (TreeN.le_trans (TreeN.add_le_add_right l (TreeN.le_of_lt hi))
          (TreeN.add_le_add_left n (fits he)))))
  refine ⟨fun i hi => (event_mark l i).symm.trans (g i hi).symm,fun f hf => ?_⟩
  have e := total_marks l n f (fun i hi => (g i hi).symm.trans (hf i hi).symm)
  have w := hB n hn l a he
  rw [closeCount,measured,← e]
  exact w

theorem paced_checkpoints (r : Setup root) (h : gain r) (hκ : 𝟙 < r.κ) (k : TreeN) :
    ∃ B, ∀ n, L B n → ∃ E, ∀ goal,
      Test r n (paced (gaps E) goal) k ∧
      ∀ i, span (paced (gaps E) goal) i u = TreeN.maxN (period E) (goal i) := by
  obtain ⟨B,hB⟩ := gate_checkpoints (root:=root) k
  refine ⟨B,fun n hn => ?_⟩
  obtain ⟨E,hE⟩ := any_pace r (coverage n reach) h hκ
  exact ⟨E,fun goal => ⟨hB n hn r _ (hE goal).1,(hE goal).2⟩⟩

theorem two_runs (r : Setup root) (h : gain r) (hκ : 𝟙 < r.κ) (k m d : TreeN)
    (f : TreeZ → F) (hf : CNNA.PaperESpace.Fixed f d)
    (hp : 𝟘 < CNNA.PaperESpace.baseline f (m+d)) (short : TreeN.PathLT (m+m) d) :
    ∃ B, ∀ n, L B n → ∃ D₀, ∀ E, L D₀ E →
      Test (equalRun r m d) n (gaps E) k ∧ Test (movedRun r m d) n (gaps E) k ∧
      ∀ Λ z, firstInterval (equalRun r m d) (coverage n reach) (gaps E) f Λ z < 𝟘 ∧
       𝟘 < firstInterval (movedRun r m d) (coverage n reach) (gaps E) f Λ z := by
  obtain ⟨B,hB⟩ := gate_checkpoints (root:=root) k
  refine ⟨B,fun n hn => ?_⟩
  obtain ⟨D₁,h₁⟩ := sufficient (equalRun r m d) (coverage n reach) h hκ
  obtain ⟨D₂,h₂⟩ := sufficient (movedRun r m d) (coverage n reach) h hκ
  have hu : L u (coverage n reach) := TreeN.PathLE.succ_le _ _ (TreeN.zero_le _)
  exact ⟨TreeN.maxN D₁ D₂,fun E hE => ⟨hB n hn _ _ (h₁ E (TreeN.le_of_maxN_le_left hE)),
    hB n hn _ _ (h₂ E (TreeN.le_of_maxN_le_right hE)),
    signs_at_first r _ hu _ f m d hf hp short⟩⟩

end CNNA.PaperELag.Long
