import ActiveRecurrence
import ActiveFeedback
import ActiveAverages

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open LocalStar.Rootless.JoinedMean LocalStar.Rootless.ContrastMemory
open CNNA.CriticalHistory

namespace CNNA.ActiveResponse

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "F" => TreeR QStar
local notation "I" => Child (r248Arity o)
variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "Z" => omegaHaarCompletion_zero p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "A" => omegaHaarCompletion_add p
local notation "L" => omegaHaarCompletion_scale p
local notation "E" => omegaHaarCompletion_energy p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "T" => first p
local notation "S" => second p i
local notation "M" => keep p i
local notation "J" => ConflictDynamics.cost p i
local notation "run" => Alternate.execute p i
local notation "R" => Interleave.lost p i
local notation "Q" => ReverseRead.lost p i
local notation "dark" => Alternate.Dark p i
set_option maxHeartbeats 520000
set_option maxRecDepth 4096

open CNNA.PreferenceMargin CNNA.UniformFoil CNNA.FoilObserver ListOps

local notation "Edge" => OmegaOrientedEdge o
local notation "cut" => r164EdgeProjection p

theorem weaken (x : H) (s t : F) (h : s < t) (w : List Bool)
    (hw : valid p i x t w) : valid p i x s w := by
    induction w with
    | nil => exact True.intro
    | cons b w ih =>
        cases b
        · exact ⟨ih hw.1,TreeR.lt_trans h hw.2⟩
        · have g := TreeR.add_lt_add_right (value p i (run x w)) h
          rw [add_comm s,add_comm t] at g
          exact ⟨ih hw.1,TreeR.lt_trans g hw.2⟩

theorem all_horizons (x : H) (t : F) (ht : 𝟘 < t) (r : TreeN) :
    ∃ l : List Edge, (∃ d, ∀ j, TreeN.PathLE d j → covers l (omegaEdgeExhaustion j)) ∧
        ∀ m : List Edge, NodupL m → covers l m →
            ∀ w : List Bool, valid p i x t w →
            valid p i (cut m x) 𝟘 w ∧
            (∀ v, valid p i (cut m x) 𝟘 v → v.length = w.length → v = w) ∧
            ∀ (b : TreeN) (c : Child (r248Arity b)) (n : TreeN),
            SComplex.absR (increment p b c n (run x w) + -increment p b c n (run (cut m x) w)) ≤
                chord p b c n * ofQ (eps r : QStar) := by
    obtain ⟨l,hl⟩ := common_margin p x t ht
    obtain ⟨u,hu⟩ := common_core p x r
    refine ⟨l ++ u,possible _,?_⟩
    intro m hm hc w hw
    obtain ⟨ha,hb⟩ := both l u m hc
    have hg := transport p i x (cut m x) w (weaken p i x _ _ (hl m hm ha) w hw)
    refine ⟨hg,fun v hv h => unique p i _ v w hv hg h,?_⟩
    intro b c n
    apply TreeR.le_trans (coherent_bound p b c n _ _)
    apply TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p _)
    rw [← Alternate.run_diff]
    have he := norm_iso p (fun y => run y w) (WordTransport.word_pair p i w) (D x (cut m x))
    rw [he]
    exact hu m hm hb

theorem lock_cycles (x : H) (a : Bool) (h : valid p i x 𝟘 (block a)) :
    ∃ l : List Edge, (∃ d, ∀ j, TreeN.PathLE d j → covers l (omegaEdgeExhaustion j)) ∧
        ∀ m : List Edge, NodupL m → covers l m →
            ∀ n : TreeN, valid p i (cut m x) 𝟘 (laps a n) ∧
            run (cut m x) (laps a n) = cut m x ∧
            ∀ v, valid p i (cut m x) 𝟘 v → v.length = (laps a n).length → v = laps a n := by
    obtain ⟨l,hl,hc⟩ := finite_lock p i x _ h
    refine ⟨l,hl,?_⟩
    intro m hm ht n
    obtain ⟨ha,hb⟩ := recurrent p i (cut m x) a (hc m hm ht).1 n
    exact ⟨ha,hb,fun v hv hv' => unique p i _ _ _ hv ha hv'⟩

end CNNA.ActiveResponse
