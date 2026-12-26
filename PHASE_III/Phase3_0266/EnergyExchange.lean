import Phase3_0266.EnergySwap

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.Radiative CNNA.Radiative.DonorReload

namespace CNNA.RadiativeEnergy
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "a" => L o
local notation "m" => L (s (s (s o)))
local notation "u" => LoadedContact.pilot p c
local notation "k" => bank p c.toPorts
local notation "C" => Radiative.contact p c
local notation "G" => DonorReload.next p c b
local notation "H" => DonorReload.previous p c b
local notation "arm" => ReserveHamilton.arm c
local notation "K" => ClockGeometry.turn p arm
local notation "J" => ClockGeometry.graphEnergy p arm
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def square (t : F) := t*t

def graphDebit (x y : V p) : F := J x + -J y

def bankGain (x y : V p) : F := square (k y) + -square (k x)

theorem graph_contact (x : V p) : graphDebit p c x (C x) =
    square (B p a x) + -square (B p a (C x)) := by
    have hh : B p (L TreeN.one) (C x) = B p (L TreeN.one) x :=
        Radiative.untouched p c _ x (LoadedContact.apart p c (by decide +kernel))
            (Radiative.spare p c _) _ (CNNA.ContactTreeN.turn_unit _)
    unfold graphDebit ClockGeometry.graphEnergy square
    rw [ReserveHamilton.graph,ReserveHamilton.graph,hh]
    rw [neg_add,add_assoc,add_left_comm (B p (L TreeN.one) x*B p (L TreeN.one) x),add_neg_cancel,add_zero]

theorem contact_balance (x : V p) :
    square (B p a (C x))+square (k (C x)) = square (B p a x)+square (k x) := by
    have h := congrArg r173RotationNorm (Radiative.read p c x)
    rw [r173Rotation_norm_mul,
        show r173RotationNorm (CNNA.ContactTreeN.turn (LoadedContact.control p c x)) = 𝟙 from CNNA.ContactTreeN.turn_unit _,one_mul] at h
    exact h

theorem operational_exchange (x : V p) : graphDebit p c x (C x) = bankGain p c x (C x) := by
    rw [graph_contact]
    unfold bankGain
    have h := congrArg (fun t => t + -square (B p a (C x)) + -square (k x)) (contact_balance p c x)
    rw [add_right_comm (square (B p a (C x))),add_neg_cancel,zero_add,
        add_right_comm (square (B p a x)),add_assoc (square (B p a x)+ -square (B p a (C x))),
        add_neg_cancel,add_zero] at h
    exact h.symm

theorem debit_antisym (x y : V p) : graphDebit p c y x = -graphDebit p c x y := by
    unfold graphDebit
    rw [neg_add,neg_neg,add_comm]

theorem reverse_exchange (x : V p) :
    graphDebit p c (C x) (Radiative.undoContact p c (C x)) = -bankGain p c x (C x) := by
    rw [(Radiative.contact_inverse p c x).1,debit_antisym,operational_exchange]

theorem exchange_scaled (w : F) (x : V p) :
    w*graphDebit p c x (C x) = w*bankGain p c x (C x) ∧
    w*graphDebit p c (C x) (Radiative.undoContact p c (C x)) = -(w*bankGain p c x (C x)) := by
    rw [operational_exchange,reverse_exchange,mul_neg]
    exact ⟨rfl,rfl⟩

def reserveAccount (x : V p) : F := square (B p a x)+square (B p m x)
def rest (x : V p) : V p := strip p m (strip p a x)

theorem full_account (x : V p) : E p x = reserveAccount p c x + E p (rest p c x) := by
    unfold reserveAccount square rest
    have h := strip_ledger p a x (LoadedContact.same p c o)
    rw [strip_ledger p m (strip p a x) (LoadedContact.same p c _),
        strip_pair p a m x (LoadedContact.apart p c (by decide +kernel)),← add_assoc] at h
    exact h

def reserveDebit (x y : V p) : F := reserveAccount p c x + -reserveAccount p c y
def restGain (x y : V p) : F := E p (rest p c y)+ -E p (rest p c x)

theorem debit_of_energy (x y : V p) (h : E p x = E p y) :
    reserveDebit p c x y = restGain p c x y := by
    rw [full_account p c x,full_account p c y] at h
    have hh := congrArg (fun t => t + -reserveAccount p c y + -E p (rest p c x)) h
    rw [add_right_comm (reserveAccount p c x),add_assoc (reserveAccount p c x+ -reserveAccount p c y),
        add_neg_cancel,add_zero,add_right_comm (reserveAccount p c y),add_neg_cancel,zero_add] at hh
    exact hh

theorem funded_exchange (x : V p) :
    reserveDebit p c x (G x) = restGain p c x (G x) ∧
    reserveDebit p c (G x) (H (G x)) = -(reserveDebit p c x (G x)) := by
    constructor
    · exact debit_of_energy p c x _ (next_energy p c b x).symm
    · rw [(inverse p c b x).1,reserveDebit,reserveDebit,neg_add,neg_neg,add_comm]

theorem no_hidden_reservoir_in_silent_swap :
    reserveDebit p c a (G a) = 𝟘 ∧ graphDebit p c a (G a) = 𝟙 := by
    rw [reserve_to_donor]
    unfold reserveDebit reserveAccount square graphDebit
    rw [LoadedContact.same,LoadedContact.same,LoadedContact.apart p c (show s (s (s o)) ≠ o by decide +kernel),
        LoadedContact.apart p c (show o ≠ s (s (s o)) by decide +kernel),mul_zero,one_mul,add_zero,zero_add,add_neg_cancel,
        (graph_weights p c).1,(graph_weights p c).2,neg_zero,add_zero]
    exact ⟨rfl,rfl⟩

theorem pilot_weight_distinct (w v : F) (h : w ≠ v) : pilotEnergy p c w ≠ pilotEnergy p c v := by
    intro he
    have hh := congrFun he (L (s (s o)))
    unfold pilotEnergy at hh
    change E p (L (s (s o))) + w*(B p (L (s (s o))) (L (s (s o)))*B p (L (s (s o))) (L (s (s o)))) =
        E p (L (s (s o))) + v*(B p (L (s (s o))) (L (s (s o)))*B p (L (s (s o))) (L (s (s o)))) at hh
    rw [LoadedContact.same,one_mul,mul_one,mul_one] at hh
    exact h (CRing.add_left_cancel hh)

end CNNA.RadiativeEnergy
