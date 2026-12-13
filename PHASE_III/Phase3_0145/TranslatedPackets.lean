import Phase3_0144.FrontPackets
import Phase3_0144.OutputTransport



open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "WordB" => R248Word TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "J" => omegaHaarCompletion_rebase
local notation "Zc" => p3daBinaryChild
local notation "Oc" => cnnaBinaryOne

theorem p3ewHost_front_reanchor (o g : Node) (d n : TreeN) (x : H g) (v w : WordB) :
    p3frontGlobal o g d x n (appL v w) =
      p3frontGlobal (omegaSelectedWordNode TreeN.zero o w) g d x n v := by
  induction n generalizing v with
  | nil =>
    change P g ⟨omegaSelectedWordNode TreeN.zero o (appL v w), d⟩ x =
      P g ⟨omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o w) v, d⟩ x
    rw [omegaSelectedWordNode_appL]
  | cons z n ih =>
    cases z
    change ad g (p3frontGlobal o g d x n (appL (Zc::v) w)) (p3frontGlobal o g d x n (appL (Oc::v) w)) =
      ad g (p3frontGlobal (omegaSelectedWordNode TreeN.zero o w) g d x n (Zc::v))
        (p3frontGlobal (omegaSelectedWordNode TreeN.zero o w) g d x n (Oc::v))
    rw [ih (Zc::v), ih (Oc::v)]

theorem p3ewHost_front_spine_later (z : TreeZ) (g : Node) (d n : TreeN) (x : H g) :
    p3frontGlobal (.spine z) g d x n [Zc] = p3frontGlobal (.spine (z+TreeZ.oneZ)) g d x n [] :=
  p3ewHost_front_reanchor (.spine z) g d n x [] [Zc]

theorem p3ewHost_front_translate_later (z : TreeZ) (g : Node) (d n : TreeN) (x : H g) :
    p3selTransport (-TreeZ.oneZ) g (p3frontGlobal (.spine z) g d x n []) =
      p3frontGlobal (.spine z) g d (p3selTransport (-TreeZ.oneZ) g x) n [Zc] := by
  rw [p3eu_front_transport, p3ewHost_front_spine_later, neg_neg]
  rfl

theorem p3ewHost_root_translate (z : TreeZ) (g : Node) :
    p3selTransport (-TreeZ.oneZ) g (J (.spine z) g (p3daBinaryMode (.spine z) [])) =
      J (.spine z) g (p3daBinaryMode (.spine z) [Zc]) := by
  have ht := p3es_root_transport (-TreeZ.oneZ) g (.spine z)
  dsimp only at ht
  rw [ht, neg_neg]
  exact p3de_rebased_binary_mode (.spine z) g [Zc]

theorem p3ewHost_atom_translate_later (z : TreeZ) (g : Node) (d : TreeN) (k : Option TreeN) :
    p3selTransport (-TreeZ.oneZ) g (p3euAtom (.spine z) g d [] k) =
      p3euAtom (.spine z) g d (p3euSpineWord TreeN.one []) k := by
  cases k with
  | none => exact p3ewHost_root_translate z g
  | some n =>
    change p3selTransport (-TreeZ.oneZ) g
        (p3frontGlobal (.spine z) g d (J (.spine z) g (p3daBinaryMode (.spine z) [])) (TreeN.succ n) []) =
      p3frontGlobal (.spine z) g d (J (.spine z) g (p3daBinaryMode (.spine z) [Zc])) (TreeN.succ n) [Zc]
    rw [p3ewHost_front_translate_later, p3ewHost_root_translate]

theorem p3ewHost_packet_translate_later (z : TreeZ) (g : Node) (d : TreeN)
    (ps : List (Option TreeN × TreeR QStar)) :
    p3selTransport (-TreeZ.oneZ) g (p3euPacket (.spine z) g d [] ps) =
      p3euPacket (.spine z) g d (p3euSpineWord TreeN.one []) ps := by
  induction ps with
  | nil =>
    change p3selTransport (-TreeZ.oneZ) g (omegaHaarCompletion_zero g) = omegaHaarCompletion_zero g
    rw [← omegaHaarCompletion_scale_zero g (omegaHaarCompletion_zero g), p3sel_transport_scale,
      omegaHaarCompletion_scale_zero, omegaHaarCompletion_scale_zero]
  | cons p ps ih =>
    rw [p3euPacket, p3euPacket, p3sel_transport_add, p3sel_transport_scale,
      p3ewHost_atom_translate_later, ih]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ewHost_front_reanchor
#print axioms LocalStar.Rootless.p3ewHost_front_spine_later
#print axioms LocalStar.Rootless.p3ewHost_front_translate_later
#print axioms LocalStar.Rootless.p3ewHost_root_translate
#print axioms LocalStar.Rootless.p3ewHost_atom_translate_later
#print axioms LocalStar.Rootless.p3ewHost_packet_translate_later
