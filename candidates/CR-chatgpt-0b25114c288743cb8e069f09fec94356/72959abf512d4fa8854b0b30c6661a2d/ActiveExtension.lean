import ActiveBend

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

open CNNA.PreferenceMargin CNNA.UniformFoil
open CNNA.RadiativeStability (dist)
local notation "N" => r85D_energyNorm p
local notation "δ" => (eps : TreeN → QStar)
local notation "abs" => SComplex.absR
local notation "X" => rootSignal p i

theorem pullback (w : List Bool) (x : H) (hx : observable p i x) :
    ∃ r : H, observable p i r ∧ run r w = x := by
    induction w generalizing x with
    | nil => exact ⟨x,hx,rfl⟩
    | cons b w ih =>
        let v := [b,b,b,b,b]
        obtain ⟨r,hr,h⟩ := ih (run x v) (observable_word p i x hx v)
        refine ⟨r,hr,?_⟩
        have g := return_six p i x b
        cases b
        · exact (congrArg U h).trans g
        · exact (congrArg V h).trans g

theorem displaced (x r : H) (w : List Bool) (s : F) :
    run (A x (L s r)) w = A (run x w) (L s (run r w)) := by
    have e := WordTransport.word_pair p i w
    rw [EdgeLift.maps_add p (fun y => run y w) e,EdgeLift.maps_scale p (fun y => run y w) e]

theorem inside (x r : H) (hx : observable p i x) (hr : observable p i r) (s : F) :
    observable p i (A x (L s r)) := by
    have h := observable_mix p i x r hx hr 𝟙 s
    rwa [omegaHaarCompletion_scale_one] at h

theorem extend_small (x : H) (hx : observable p i x) (w : List Bool) (hw : valid p i x 𝟘 w)
    (r : H) (hr : observable p i r) (he : run r w = X) :
    ∃ j, ∀ n, TreeN.PathLE j n →
        ∃ (y : H) (b : Bool), observable p i y ∧ valid p i y 𝟘 (b::w) ∧
        (y = x ∨ y = A x (L (ofQ (δ n)) r) ∨ y = A x (L (-ofQ (δ n)) r)) := by
    obtain ⟨j,hj⟩ := perturb p i x r w hw
    refine ⟨j,?_⟩
    intro n hn
    have h := TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) n)
    rw [ofQ_zero] at h
    have t (s : F) (hs : abs s = ofQ (δ n)) (ht : valid p i (A (run x w) (L s X)) 𝟘 [false]) :
        valid p i (A x (L s r)) 𝟘 (false::w) := by
        refine ⟨hj n hn s hs,?_⟩
        rw [displaced,he]
        exact ht.2
    have g := SComplex.absR_of_nonneg (TreeR.le_of_lt h)
    rcases resolve p i (run x w) _ h with e|e|e
    · exact ⟨x,true,hx,⟨hw,e.2⟩,Or.inl rfl⟩
    · exact ⟨_,false,inside p i x r hx hr _,t _ g e,Or.inr (Or.inl rfl)⟩
    · exact ⟨_,false,inside p i x r hx hr _,t _ ((SComplex.absR_neg _).trans g) e,Or.inr (Or.inr rfl)⟩

theorem extend (x : H) (hx : observable p i x) (w : List Bool) (hw : valid p i x 𝟘 w) :
    ∃ (y : H) (b : Bool), observable p i y ∧ valid p i y 𝟘 (b::w) := by
    obtain ⟨r,hr,he⟩ := pullback p i w X (upper_observed p i)
    obtain ⟨j,hj⟩ := extend_small p i x hx w hw r hr he
    obtain ⟨y,b,hy,hv,_⟩ := hj j (TreeN.le_refl j)
    exact ⟨y,b,hy,hv⟩

theorem horizons (x : H) (hx : observable p i x) (w : List Bool) (hw : valid p i x 𝟘 w)
    (n : TreeN) :
    ∃ (y : H) (v : List Bool), v.length = n.length ∧ observable p i y ∧ valid p i y 𝟘 (v ++ w) := by
    induction n with
    | nil => exact ⟨x,[],rfl,hx,hw⟩
    | cons a n ih =>
        obtain ⟨y,v,he,hy,hv⟩ := ih
        obtain ⟨z,b,hz,ht⟩ := extend p i y hy _ hv
        exact ⟨z,b::v,by rw [List.length_cons,List.length_cons,he],hz,ht⟩

end CNNA.ActiveResponse
