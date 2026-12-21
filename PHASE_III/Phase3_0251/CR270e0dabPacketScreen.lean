import Phase3_0251.CR270e0dabSwitchArea

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent
namespace CNNA.PairedRadiation

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g
local notation "Y" => ffLateralOut p h
local notation "U" => cl104U p g c.k
local notation "T" => run p c b

open CNNA.NullScreen
local notation "K" => R175Coordinates
local notation "P" => r175Embed p
local notation "C" => r175Coords p
local notation "e" => ((𝟙,𝟘) : F × F)
local notation "f" => ((𝟘,𝟙) : F × F)

theorem low_cross (j : TreeN) (v w : F × F) : B p (low p c j v) (pulse p c j w) = 𝟘 :=
    (omegaHaarCompletion_pair_comm _ _ _).trans (packet_gram p c j w v).2.2

def waveFrame (j : TreeN) : R175Frame p := by
    refine ⟨low p c j e,low p c j f,pulse p c j e,pulse p c j f,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,
        low_cross p c j _ _,low_cross p c j _ _,low_cross p c j _ _,low_cross p c j _ _⟩
    · rw [(packet_gram p c j _ _).2.1]
      dsimp only
      rw [one_mul,zero_mul,add_zero]
    · rw [(packet_gram p c j _ _).2.1]
      dsimp only
      rw [one_mul,zero_mul,zero_add]
    · rw [(packet_gram p c j _ _).2.1]
      dsimp only
      rw [one_mul,zero_mul,zero_add]
    · rw [(packet_gram p c j _ _).1]
      dsimp only
      rw [one_mul,zero_mul,add_zero]
    · rw [(packet_gram p c j _ _).1]
      dsimp only
      rw [one_mul,zero_mul,zero_add]
    · rw [(packet_gram p c j _ _).1]
      dsimp only
      rw [one_mul,zero_mul,zero_add]

local notation "W" => waveFrame p c

theorem pulse_coords (j : TreeN) (v : F × F) :
    C (W j) (pulse p c j v) = (lift v).val := by
    apply Cliff.v4_ext
    · exact (packet_gram p c j v e).2.2
    · exact (packet_gram p c j v f).2.2
    · change B p (pulse p c j v) (pulse p c j e) = v.1
      rw [(packet_gram p c j _ _).1]
      dsimp only
      rw [mul_one,mul_zero,add_zero]
    · change B p (pulse p c j v) (pulse p c j f) = v.2
      rw [(packet_gram p c j _ _).1]
      dsimp only
      rw [mul_one,mul_zero,zero_add]

theorem pulse_rep (j : TreeN) (v : F × F) :
    pulse p c j v = P (W j) (lift v).val := by
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,(packet_gram p c j v v).1,
        omegaHaarCompletion_pair_comm p (P (W j) (lift v).val) (pulse p c j v),
        r175Embed_dot,r175Embed_dot,pulse_coords,r175Coords_embed]
    simp only [r175Dot,lift,zero_mul,zero_add,add_neg_cancel,neg_zero]

theorem wave_frame_step (j : TreeN) (x : K) :
    T (P (W j) x) = P (W (s j)) x := by
    have scale_step (t : F) (z : V p) : T (S p t z) = S p t (T z) := by
        rw [run,run,cl104_step_scale p g c.k,cl104_step_scale p h c.k]
    simp only [r175Embed,r169Frame,waveFrame,step_sum,scale_step]
    rw [(pulse_step p c b j e).1,(pulse_step p c b j e).2,
        (pulse_step p c b j f).1,(pulse_step p c b j f).2]

theorem wave_read_step (j : TreeN) (z : V p) :
    C (W (s j)) (T z) = C (W j) z := by
    have low_read (v : F × F) : B p (T z) (low p c (s j) v) = B p z (low p c j v) := by
        rw [← (pulse_step p c b j v).2,preserved_pair]
    have pulse_read (v : F × F) : B p (T z) (pulse p c (s j) v) = B p z (pulse p c j v) := by
        rw [← (pulse_step p c b j v).1,preserved_pair]
    apply Cliff.v4_ext
    · exact low_read e
    · exact low_read f
    · exact pulse_read e
    · exact pulse_read f

def waveAct (j : TreeN) (L : Lorentz) (z : V p) := P (W j) (L.run (C (W j) z))

theorem wave_covariance (j : TreeN) (L : Lorentz) (z : V p) :
    T (waveAct p c j L z) = waveAct p c (s j) L (T z) := by
    unfold waveAct
    rw [wave_frame_step,wave_read_step]

theorem wave_action (j : TreeN) (L : Lorentz) (v : F × F) :
    ∃ x : Rep (L.run ray), waveAct p c j L (pulse p c j v) = P (W j) x.val ∧
        NullScreen.put (L.run ray) x = NullScreen.map L ray (point v) := by
    refine ⟨act L ray _ rfl (lift v),?_,rfl⟩
    rw [waveAct,pulse_coords]
    rfl

theorem wave_quarter (j : TreeN) (v : F × F) :
    waveAct p c j quarter (pulse p c j v) = pulse p c j (-v.2,v.1) := by
    rw [waveAct,pulse_coords,pulse_rep]
    rfl

theorem wave_axial (j : TreeN) (a d : F) (hs : a*a + -(d*d) = 𝟙) (v : F × F) :
    waveAct p c j (boost a d hs) (pulse p c j v) = pulse p c j v := by
    rw [waveAct,pulse_coords,pulse_rep]
    apply congrArg (P (W j))
    apply Cliff.v4_ext <;> simp only [boost,axial,lift,mul_zero,add_zero]

theorem ordinary_frame_test (j : TreeN) (v : F × F) :
    metric ray (C (frame p c j) (pulse p c j v)) = 𝟘 ↔ -(scale*v.1) = -(scale*v.2) := by
    rw [pulse,r175Coords_embed,perp]
    rfl

end CNNA.PairedRadiation
