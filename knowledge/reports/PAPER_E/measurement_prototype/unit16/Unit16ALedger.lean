import Unit16AFeedback
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.PaperERadar
namespace CNNA.PaperEUnit.Arrival

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "J" => c109Half
local notation "X" => ffLateralOut
local notation "readAt" => CNNA.PaperECapture.read
set_option maxHeartbeats 670000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p) (g : FFLateralSite)

open CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap CNNA.PaperFNativeSampling

theorem clear {x y : H p} (h : History r x y) (z : TreeZ) :
    cell p r.c (r.T y) z = cell p r.c (r.T x) z := by
  induction h with
  | start => rfl
  | term h i k a ih =>
    let w := past r i (offset r i + k)
    have hd : ∀ t, cell p r.c w t = czero := by
      cases i
      · exact old_left_dark p r.c _
      · exact old_right_dark p r.c _
    have ht := native_pair r.hh r173Rotation_one_unit r173Rotation_one_unit
    have hw := fixed_dark r.hh w hd
    have th := translation r.T ht w w rfl (fun y => by rw [← hw, ht, hw])
    change cell p r.c (r.T (A p _ (S p a w))) z = _
    rw [th,← ih]
    have hl : B p w (left p r.c (z+𝟘)) = 𝟘 := congrArg Prod.snd (hd z)
    have hr : B p w (right p r.c z) = 𝟘 := congrArg Prod.fst (hd z)
    unfold cell probe
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
      hl,hr,mul_zero,add_zero,add_zero]

variable (op : Bank p u → Bank p u)

theorem port_unobstructed (f : TreeN → C) (t : TreeN) :
    cell p r.c (r.T (field r g op f t)) r.z = czero :=
  (clear r (tracked r g op f t) _).trans (clear_tapped r f t)

def archive (f h : TreeN → C) : TreeN → F
  | [] => 𝟘
  | _::t => archive f h t + J*(form p u (sent r g op f t) (sent r g op h t)).1

theorem next_archive (f h : TreeN → C) (t : TreeN) :
    archive r g op f h (s t) =
       archive r g op f h t + J*(form p u (sent r g op f t) (sent r g op h t)).1 := rfl

theorem debit {back : Bank p u → Bank p u} (hi : Iso p u op back)
    (f h : TreeN → C) (t : TreeN) :
    B p (field r g op f (s t)) (field r g op h (s t)) +
      J*(form p u (sent r g op f t) (sent r g op h t)).1 =
    B p (entering r g op f t) (entering r g op h t) := by
  have he := congrArg Prod.fst ((chained r g hi).inner
    (admitField (entering r g op f t)) (admitField (entering r g op h t)))
  change (herm (feedback r g op f (s t)) (feedback r g op h (s t))).1 =
    (herm (admitField (entering r g op f t)) (admitField (entering r g op h t))).1 at he
  rw [herm,herm_parts] at he
  have hf (w : TreeN → C) : (feedback r g op w (s t)).1 =
      (field r g op w (s t),Z p) := by
    unfold field
    rw [feedback_eq]
  rw [hf,hf,externalHermitian_coordinates] at he
  simp only [join,r179ComplexScale,admitField,pack,re,im,pair,raw,
    omegaHaarCompletion_pair_zero_left,mul_zero,add_zero] at he
  exact he

theorem ledger {back : Bank p u → Bank p u} (hi : Iso p u op back)
    (f h : TreeN → C) (t : TreeN) :
    B p (field r g op f t) (field r g op h t) + archive r g op f h t = packetPair f h t := by
  induction t with
  | nil =>
    change B p (Z p) (Z p) + 𝟘 = 𝟘
    rw [omegaHaarCompletion_pair_zero_left,add_zero]
  | cons c t ih =>
    cases c
    change B p (field r g op f (s t)) (field r g op h (s t)) + archive r g op f h (s t) = _
    rw [next_archive,add_comm (archive r g op f h t),← add_assoc,debit r g op hi,entering,entering,
      route_pair r _ _ _ _ (port_unobstructed r g op f t) (port_unobstructed r g op h t),
      add_assoc,add_comm _ (archive r g op f h t),← add_assoc,ih]
    rfl

end CNNA.PaperEUnit.Arrival
