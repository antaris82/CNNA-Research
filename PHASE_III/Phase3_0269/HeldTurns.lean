import Phase3_0269.SixArmBudget
import Phase3_0269.InletMotion

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.InletMotion CNNA.ExteriorChoice

namespace CNNA.HeldTurns

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "a" => cl104A
local notation "q" => cl104Beta
local notation "B" => omegaHaarCompletion_pair

def recip (b : TreeN) : F := ofQ (inv (cl104BetaSqQ b))
def betaRecip (b : TreeN) : F := q b*recip b

theorem recip_sq (b : TreeN) : (q b*q b)*recip b=𝟙 := by
    unfold recip
    rw [cl104_beta_sq_rational,← ofQ_mul,TField.mul_inv_cancel _ (fun h => TOField.ne_of_lt (cl104_beta_sq_pos b) h.symm),ofQ_one]

theorem beta_recip (b : TreeN) : q b*betaRecip b=𝟙 := by
    rw [betaRecip,← mul_assoc,recip_sq]

theorem scaled_recover (b : TreeN) (x : C) : scaled (q b) (scaled (betaRecip b) x)=x := by
    unfold scaled
    rw [← r173Rotation_mul_assoc,← creal_mul,beta_recip]
    exact r173Rotation_mul_comm _ _ |>.trans (r173Rotation_mul_one x)

def input (b : TreeN) (u x y : C) : C :=
    aim b u (scaled (betaRecip b) x) (scaled (betaRecip b) y)

theorem input_reaches (b : TreeN) (u x y : C) (hu : r173RotationUnit u) :
        driven b u x (input b u x y)=y := by
    have h := steer b u (scaled (betaRecip b) x) (scaled (betaRecip b) y) hu
    rw [scaled_recover,scaled_recover] at h
    exact h

def desired (x : C) (v : TreeN → C) : TreeN → C
    | [] => x
    | _::n => M (v n) (desired x v n)

def planned (b : TreeN) (u x : C) (v : TreeN → C) (n : TreeN) : C :=
    input b u (desired x v n) (desired x v (s n))

theorem desired_norm (x : C) (v : TreeN → C) (hv : ∀ n, r173RotationUnit (v n)) (n : TreeN) :
        D (desired x v n)=D x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change D (M (v n) (desired x v n))=D x
        rw [r173Rotation_norm_mul,show D (v n)=𝟙 from hv n,one_mul,ih]

def prepare (p : N) (c : SixArm.Site) (b : TreeN) (u x : C) (v : TreeN → C) (n : TreeN) : V p :=
    preparePrefix p c x (planned b u x v) n

theorem bank_reaches (p : N) (c : SixArm.Site) (b : TreeN) (u x : C)
        (v : TreeN → C) (n k : TreeN) (hu : r173RotationUnit u) (hk : TreeN.PathLE k n) :
        SixArm.bank p c (SixArm.path p c b u (prepare p c b u x v n) k)=desired x v k := by
    let y := prepare p c b u x v n
    have he := omega_prefix_realization p c x (planned b u x v) n
    induction k with
    | nil => exact he.1
    | cons d k ih =>
        cases d
        have hlt : TreeN.PathLT k n := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self k) hk
        have hle : TreeN.PathLE k n := TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self k)) hk
        have hi : SixArm.inlet p c (SixArm.path p c b u y k) o=planned b u x v k := by
            change (SixArm.read p c (SixArm.path p c b u y k)).inlet o=_
            rw [SixArm.read_path p c b u hu,inlet_clock,TreeN.add_zero]
            exact he.2.2.1 k hlt
        change SixArm.bank p c (SixArm.step p c b u (SixArm.path p c b u y k))=_
        rw [SixArm.read_bank,ih hle,hi]
        exact input_reaches b u _ _ hu

theorem blank_after (p : N) (c : SixArm.Site) (b : TreeN) (u x : C)
        (v : TreeN → C) (n : TreeN) (hu : r173RotationUnit u) :
        quiet (SixArm.read p c (SixArm.path p c b u (prepare p c b u x v n) n)) := by
    intro j
    rw [SixArm.read_path p c b u hu,inlet_clock]
    exact (omega_prefix_realization p c x (planned b u x v) n).2.2.2 _ (TreeN.le_add_right n j)

end CNNA.HeldTurns
