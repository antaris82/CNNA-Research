import Phase3_0266.CommonExecution
import Phase3_0265.PreparationBudget

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.IntrinsicContact
open CNNA.Radiative CNNA.Radiative.DonorReload

namespace CNNA.RadiativeEnergy
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "a" => L o
local notation "k" => cl104U p c.g.first c.k
local notation "u" => LoadedContact.pilot p c
local notation "i" => slot p c.toPorts
local notation "G" => DonorReload.next p c b
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def post (x : V p) :=
    swap p c (ffLateralLimit p (ffDRPSiblingSideSite c.g.first.node) false
        (SiblingCapture.write p c (round p c.toPorts b x)))

def frozen (q : F) (x : V p) := post p c b (r174AmbientRotation p a k (CNNA.ContactTreeN.turn q) x)

theorem post_pair : Common p (post p c b) := by
    intro x y
    unfold post
    rw [swap_pair,ff_lateral_limit_pair,SiblingCapture.write_pair,round_pair]

theorem frozen_pair (q : F) : Common p (frozen p c b q) := by
    intro x y
    unfold frozen
    rw [post_pair,r174AmbientRotation_pair p _ _ _ _ (Radiative.frame p c) _ (CNNA.ContactTreeN.turn_unit q)]

theorem selected (x : V p) : G x = frozen p c b (LoadedContact.control p c x) x := rfl

theorem frozen_zero (x : V p) : frozen p c b 𝟘 x = post p c b x := by
    unfold frozen
    rw [CNNA.ContactTreeN.turn_zero,r174AmbientRotation_one]

def plane (r t : F) : V p := r169Frame p a k r t

theorem plane_pilot (r t : F) : u (plane p c r t) = 𝟘 := by
    unfold LoadedContact.pilot plane
    rw [r169Frame_pair_right,LoadedContact.apart p c (by decide +kernel),Radiative.spare p c _,mul_zero,mul_zero,add_zero]

theorem plane_slot (r t : F) : i (plane p c r t) = 𝟘 := by
    unfold slot plane
    have hk : B p (ffLateralOut p c.g.second o) k = 𝟘 := cl104_gVU p c.g.second c.k c.lo o
    rw [r169Frame_pair_right,LoadedContact.slot_orth,hk,mul_zero,mul_zero,add_zero]

theorem add_control (x v : V p) (hu : u v = 𝟘) (hi : i v = 𝟘) :
    LoadedContact.control p c (A p x v) = LoadedContact.control p c x := by
    unfold LoadedContact.control
    change (B p (L (s (s o))) (A p x v))*(B p (ffLateralOut p c.g.second o) (A p x v)) = _
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        show B p (L (s (s o))) v = 𝟘 from hu,show B p (ffLateralOut p c.g.second o) v = 𝟘 from hi,add_zero,add_zero]
    rfl

theorem negative_control (x v : V p) (hu : u v = 𝟘) (hi : i v = 𝟘) :
    LoadedContact.control p c (A p x (S p (-𝟙) v)) = LoadedContact.control p c x := by
    apply add_control
    · change B p (L (s (s o))) (S p (-𝟙) v) = 𝟘
      rw [omegaHaarCompletion_pair_scale_right,show B p (L (s (s o))) v = 𝟘 from hu,mul_zero]
    · change B p (ffLateralOut p c.g.second o) (S p (-𝟙) v) = 𝟘
      rw [omegaHaarCompletion_pair_scale_right,show B p (ffLateralOut p c.g.second o) v = 𝟘 from hi,mul_zero]

theorem affine_pair (x v : V p) (hu : u v = 𝟘) (hi : i v = 𝟘) :
    let w := frozen p c b (LoadedContact.control p c x) v
    G (A p x v) = A p (G x) w ∧
    G (A p x (S p (-𝟙) v)) = A p (G x) (S p (-𝟙) w) := by
    dsimp only
    constructor
    · rw [selected p c b (A p x v),add_control p c x v hu hi,common_add p _ (frozen_pair p c b _),← selected p c b x]
    · rw [selected p c b (A p x (S p (-𝟙) v)),negative_control p c x v hu hi,
          common_add p _ (frozen_pair p c b _),common_scale p _ (frozen_pair p c b _),← selected p c b x]

def centered (Q : V p → F) (x v : V p) : Prop :=
    Q (A p x v)+Q (A p x (S p (-𝟙) v)) = (Q x+Q x)+(Q v+Q v)

theorem fiber_energy (Q : V p → F) (x v : V p)
    (hu : u v = 𝟘) (hi : i v = 𝟘)
    (hc : centered p Q x v)
    (hd : centered p Q (G x) (frozen p c b (LoadedContact.control p c x) v))
    (h0 : Q (G x) = Q x)
    (hp : Q (G (A p x v)) = Q (A p x v))
    (hm : Q (G (A p x (S p (-𝟙) v))) = Q (A p x (S p (-𝟙) v))) :
    Q (frozen p c b (LoadedContact.control p c x) v) = Q v := by
    obtain ⟨ha,hb⟩ := affine_pair p c b x v hu hi
    rw [ha] at hp
    rw [hb] at hm
    unfold centered at hc hd
    rw [hp,hm,h0,hc] at hd
    have hh := CRing.add_left_cancel hd
    have ht : (𝟙+𝟙 : F) ≠ 𝟘 := by
        have h : (𝟘 : QStar) < 𝟙+𝟙 := by decide +kernel
        have h' := ofQ_lt_ofQ h
        rw [ofQ_zero,ofQ_add,ofQ_one] at h'
        intro he
        rw [he] at h'
        exact TreeR.lt_irrefl _ h'
    have double (r : F) : r+r = (𝟙+𝟙)*r := by rw [right_distrib,one_mul]
    have hh' := (double (Q v)).symm.trans (hh.trans (double _))
    exact (TreeR.mul_left_cancel_of_ne ht hh').symm

end CNNA.RadiativeEnergy
