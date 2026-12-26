import Phase3_0266.Res17Frame

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.ClosedReturn (slot)
open CNNA.LoadedContact (pulse)
open CNNA.Radiative (orbit inlet_orbit arrival)
open LocalStar.Rootless.ClockGeometry
open LocalStar.Rootless.ResponseDynamics
open LocalStar.Rootless.ResponseCone
open LocalStar.Rootless.PaperG.Dynamics

namespace CNNA.Res17Time

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i" => TreeN.one
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "M" => omegaHaarCompletion_difference
set_option maxHeartbeats 260000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "h" => ClockInlet.inlet c.g.second
local notation "O" => orbit p c b
local notation "W" => ffLateralIn p c.g.second
local notation "I" => slot p c.toPorts
local notation "P" => pulse p c
local notation "H" => graphEnergy p h
local notation "G" => hArmFrame p h
local notation "R" => p3ea_readH p G
local notation "U" => p3ea_writeH p G
local notation "L" => signedSquare p G

local notation "T" => CNNA.PaperFO6Concurrent.mode p c.g.first c.l o
local infix:50 " ≤ₚ " => TreeN.PathLE

private theorem quiet_frame (r u t : F) (n j : TreeN) (hn : s (s (s (s n))) ≤ₚ j) :
    R (O (P r u t j) n) = ⟨𝟘,𝟘,𝟘,𝟘⟩ := by
    have hz (k : TreeN) (hk : k ≤ₚ s (s (s n))) :
            I (O (P r u t j) (s k)) = 𝟘 := by
        have hne := TreeN.ne_of_lt (TreeN.lt_of_le_of_lt hk (TreeN.lt_of_succ_le hn))
        rw [arrival,LoadedContact.feed_read,cl104_gWWne p c.g.second k j hne,mul_zero]
    have ha := TreeN.le_succ (s (s n))
    have hb := TreeN.le_trans (TreeN.le_succ (s n)) ha
    rw [four_reads,hz n (TreeN.le_trans (TreeN.le_succ n) hb),hz _ hb,hz _ ha,
        hz _ (TreeN.le_refl _)]

theorem hidden_delay (r u t : F) (hr : r ≠ 𝟘) (ht : u*t = 𝟙) (m : TreeN) :
    let j := s (s (s (s m)))
    let x := P r u t j
    let y := P r u t (s j)
    (∀ n, E p (O x n) = E p (O y n)) ∧
    (∀ n, n ≤ₚ m → R (O x n) = ⟨𝟘,𝟘,𝟘,𝟘⟩ ∧ R (O y n) = ⟨𝟘,𝟘,𝟘,𝟘⟩) ∧
    (R (O x (s m))).x3 = t ∧ (R (O y (s m))).x3 = 𝟘 ∧
    B p T (O x (s (s j))) = 𝟘 ∧ B p T (O y (s (s j))) = r ∧
    B p T (O x (s (s j))) ≠ B p T (O y (s (s j))) := by
    let j := s (s (s (s m)))
    obtain ⟨hx,hy,_⟩ := delayed_depletion p c b r u t ht j
    refine ⟨?_,?_,?_,?_,hx,hy,?_⟩
    · intro n
      exact ((Radiative.autonomous_release p c b r u t ht j).2.1 n).trans
          ((Radiative.autonomous_release p c b r u t ht (s j)).2.1 n).symm
    · intro n hn
      have up {l k : TreeN} (hl : l ≤ₚ k) : s l ≤ₚ s k :=
          TreeN.PathLE.succ_le UnitChild.only UnitChild.only hl
      have hj := up (up (up (up hn)))
      exact ⟨quiet_frame p c b r u t n j hj,
          quiet_frame p c b r u t n (s j) (TreeN.le_trans hj (TreeN.le_succ j))⟩
    · rw [four_reads]
      change I (O (P r u t j) (s j)) = _
      rw [arrival,LoadedContact.feed_read,cl104_gWW,mul_one]
    · rw [quiet_frame p c b r u t (s m) (s j) (TreeN.le_refl _)]
    · intro he
      exact hr (hy.symm.trans (he.symm.trans hx))

theorem no_prefix_decoder (r u t : F) (hr : r ≠ 𝟘) (ht : u*t = 𝟙) (m : TreeN) :
    let j := s (s (s (s m)))
    ¬ ∃ f : F → ((n : TreeN) → n ≤ₚ m → Quat.H4 R175Scalar) → F,
        ∀ d : TreeN, let x := P r u t d
        f (E p x) (fun n _ => R (O x n)) = B p T (O x (s (s j))) := by
    intro j
    rintro ⟨f,hf⟩
    obtain ⟨he,hq,_,_,_,_,hne⟩ := hidden_delay p c b r u t hr ht m
    have hc : E p (P r u t j) = E p (P r u t (s j)) := he o
    have hp : (fun (n : TreeN) (_ : n ≤ₚ m) => R (O (P r u t j) n)) =
              (fun (n : TreeN) (_ : n ≤ₚ m) => R (O (P r u t (s j)) n)) := by
        funext n hn
        exact (hq n hn).1.trans (hq n hn).2.symm
    apply hne
    change B p T (O (P r u t j) (s (s j))) = B p T (O (P r u t (s j)) (s (s j)))
    refine (hf j).symm.trans (Eq.trans ?_ (hf (s j)))
    rw [hc,hp]

end CNNA.Res17Time
