import Phase3_0267.Range

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RegisterTransfer
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => s o
local notation "i2" => s i1
local notation "i3" => s i2
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPRegisterMode
local notation "Y" => ffDRPRegisterInMode
local notation "KP" => ffDRPRegisterPacket
local notation "C" => ffDRPRegisterCut
local notation "U" => ffDRPProtectedRound
local notation "Q" => ffDRPPacket

theorem in_triple_pair (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b : Bool) (a t u a' t' u' : R) :
    B p (inTriple p g b a t u) (inTriple p g b a' t' u') =
      (a' * (a+a) + t' * t) + u' * u := by
    have hz (k : TreeN) : B p (Q p g o b) (Y p g b k) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm,inlet_source_orth p g h]
    unfold inTriple
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        ff_drp_packet_gram,ite_true,hz,inlet_source_orth p g h,(inlet_gram p g b).1,
        (inlet_gram p g b).2 _ _ (by decide : o ≠ i1),
        (inlet_gram p g b).2 _ _ (by decide : i1 ≠ o),
        mul_zero,mul_one,add_zero,zero_add,left_distrib]

theorem out_triple_pair (p : N) (g : FFLateralSite) (b : Bool) (a t u a' t' u' : R) :
    B p (outTriple p g b a t u) (outTriple p g b a' t' u') =
      (a' * (a+a) + t' * t) + u' * u := by
    unfold outTriple ffDRPRegisterPacket
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        (mode_gram p g b).1,
        (mode_gram p g b).2 _ _ (by decide : i2 ≠ i3),
        (mode_gram p g b).2 _ _ (by decide : i3 ≠ i2),
        (mode_gram p g b).2 _ _ (by decide : i2 ≠ i1),
        (mode_gram p g b).2 _ _ (by decide : i3 ≠ i1),
        (mode_gram p g b).2 _ _ (by decide : i2 ≠ o),
        (mode_gram p g b).2 _ _ (by decide : i3 ≠ o),
        (mode_gram p g b).2 _ _ (by decide : i1 ≠ i2),
        (mode_gram p g b).2 _ _ (by decide : i1 ≠ i3),
        (mode_gram p g b).2 _ _ (by decide : o ≠ i2),
        (mode_gram p g b).2 _ _ (by decide : o ≠ i3),
        (mode_gram p g b).2 _ _ (by decide : i1 ≠ o),
        (mode_gram p g b).2 _ _ (by decide : o ≠ i1),
        mul_zero,mul_one,add_zero,zero_add]

theorem whole_round_triple (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (a t u : R) :
    U p g f (inTriple p g b a t u) = outTriple p g b a t u := by
    have hp := all_triples p g h f b a t u
    have he : E p (P p (C g b) (U p g f (inTriple p g b a t u))) =
        E p (U p g f (inTriple p g b a t u)) := by
        rw [hp, ← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self,
            ff_drp_protected_round_isometry p g h,
            in_triple_pair p g h, out_triple_pair]
    have hx := (omegaHaarCompletion_reminimize_energy_eq_iff p (C g b) _).mp he
    exact hx ▸ hp

end LocalStar.Rootless.RegisterTransfer
