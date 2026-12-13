import Phase3_0184.GenesisDRPSharpPackets

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut

def ffDRPMemoryWeight (g : FFLateralSite) (f : TreeN) : R :=
    (𝟙 + -ffRecordAngle g f) * ffRecordAngle g f

private theorem drpPortPair (p : N) (g : FFLateralSite) (f j : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t d u : R) :
    B p (A p (S p a (X p g j)) (S p t (ffRecordTransverse p g f)))
      (A p (S p d (X p g j)) (S p u (ffRecordTransverse p g f))) =
        a*d + (t*u)*ffDRPMemoryWeight g f := by
    have hu : B p (X p g j) (X p g j) = 𝟙 := (ff_buffer_arm_gram p g.node g.arity g.out).1 j
    have hh : B p (X p g j) (ffRecordTransverse p g f) = 𝟘 := by
        have hx : omegaHaarCompletion_reminimize p (ffPhaseOutput g) (X p g j) = X p g j :=
            ff_buffer_read_same p g.node g.arity g.out j
        rw [← hx,omegaHaarCompletion_reminimize_selfAdjoint,ff_record_foreign_transverse_dark p g f hf,
            omegaHaarCompletion_pair_zero_right]
    have hh' : B p (ffRecordTransverse p g f) (X p g j) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans hh
    have he : B p (ffRecordTransverse p g f) (ffRecordTransverse p g f) = ffDRPMemoryWeight g f := by
        rw [omegaHaarCompletion_pair_self]
        exact ff_record_foreign_transverse_energy p g f hf
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        hu,hh,hh',he,mul_one,mul_zero,add_zero,zero_add,mul_assoc]
    rw [mul_comm d a,← mul_assoc u t,mul_comm u t,mul_assoc]

theorem ff_drp_port_polarized_balance (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t d u : R) :
    ffDRPEmit g f a t * ffDRPEmit g f d u +
        (ffDRPNext g f a t * ffDRPNext g f d u)*ffDRPMemoryWeight g f =
      a*d + (t*u)*ffDRPMemoryWeight g f := by
    let x := A p (S p a (X p g o)) (S p t (ffRecordTransverse p g f))
    let y := A p (S p d (X p g o)) (S p u (ffRecordTransverse p g f))
    have hb : B p (ffRecordMixedStep p g f x) (ffRecordMixedStep p g f y) = B p x y := by
        unfold ffRecordMixedStep
        rw [ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair]
    dsimp only [x,y] at hb
    rw [ff_drp_port_step p g f hf,ff_drp_port_step p g f hf,
        drpPortPair p g f (s o) hf,drpPortPair p g f o hf] at hb
    exact hb

def ffDRPProcess (g : FFLateralSite) (f : TreeN) (t : R) : List R → List R
    | [] => []
    | a :: xs => ffDRPEmit g f a t :: ffDRPProcess g f (ffDRPNext g f a t) xs

def ffDRPFinal (g : FFLateralSite) (f : TreeN) (t : R) : List R → R
    | [] => t
    | a :: xs => ffDRPFinal g f (ffDRPNext g f a t) xs

def ffDRPCrossSum : List R → List R → R
    | a :: xs, d :: ys => a*d + ffDRPCrossSum xs ys
    | _, _ => 𝟘

theorem ff_drp_cross_balance (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (t u : R) (xs ys : List R)
    (hlen : LocalStar.countL xs = LocalStar.countL ys) :
    ffDRPCrossSum (ffDRPProcess g f t xs) (ffDRPProcess g f u ys) +
        (ffDRPFinal g f t xs * ffDRPFinal g f u ys)*ffDRPMemoryWeight g f =
      ffDRPCrossSum xs ys + (t*u)*ffDRPMemoryWeight g f := by
    induction xs generalizing ys t u with
    | nil =>
        cases ys with
        | nil => rfl
        | cons d ys => cases hlen
    | cons a xs ih =>
        cases ys with
        | nil => cases hlen
        | cons d ys =>
            have hh : LocalStar.countL xs = LocalStar.countL ys := TreeN.succ_injective (show s (LocalStar.countL xs) = s (LocalStar.countL ys) from hlen)
            rw [ffDRPProcess,ffDRPProcess,ffDRPFinal,ffDRPFinal,ffDRPCrossSum,ffDRPCrossSum,
                add_assoc,ih _ _ _ hh,← add_assoc]
            have swap (x y z : R) : (x+y)+z = (x+z)+y := by
                rw [add_assoc,add_comm y z,← add_assoc]
            rw [swap _ (ffDRPCrossSum xs ys) _,ff_drp_port_polarized_balance p g f hf,
                swap (a*d) ((t*u)*ffDRPMemoryWeight g f) (ffDRPCrossSum xs ys)]

theorem ff_drp_shifted_drive (g : FFLateralSite) (f : TreeN) (t a : R) (xs : List R) :
    (ffDRPProcess g f t (a :: xs)).tail = ffDRPProcess g f (ffDRPNext g f a t) xs := rfl

theorem ff_drp_process_realized (g : FFLateralSite) (f : TreeN) (a t pad : R)
    (xs bs : List R) :
    ffDRPTerminal g f a t (xs ++ [pad]) bs =
        (pad,ffDRPFinal g f t (a :: xs),(ffDRPProcess g f t (a :: xs)).reverse ++ bs) := by
    induction xs generalizing a t bs with
    | nil =>
        rw [List.nil_append,ffDRPTerminal,ffDRPTerminal,ffDRPFinal,ffDRPFinal,ffDRPProcess,ffDRPProcess]
        rfl
    | cons d xs ih =>
        rw [List.cons_append,ffDRPTerminal,ih]
        simp only [ffDRPFinal,ffDRPProcess,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]

def ffDRPBridge (a : R) : List R → R
    | [] => 𝟘
    | d :: _ => d*a

def ffDRPSeam : List R → List R → R
    | [], _ => 𝟘
    | [a], ys => ffDRPBridge a ys
    | _ :: d :: xs, ys => ffDRPSeam (d :: xs) ys

theorem ff_drp_lag_concat (xs ys : List R) :
    ffDRPLagSum (xs ++ ys) = (ffDRPLagSum xs + ffDRPLagSum ys) + ffDRPSeam xs ys := by
    induction xs with
    | nil => rw [List.nil_append,ffDRPLagSum,ffDRPSeam,zero_add,add_zero]
    | cons a xs ih =>
        cases xs with
        | nil =>
            cases ys with
            | nil => rw [List.append_nil,ffDRPLagSum,ffDRPSeam,ffDRPBridge,ffDRPLagSum,zero_add,add_zero]
            | cons d ys =>
                change d*a + ffDRPLagSum (d :: ys) = (𝟘 + ffDRPLagSum (d :: ys)) + d*a
                rw [zero_add,add_comm]
        | cons d xs =>
            change d*a + ffDRPLagSum ((d :: xs) ++ ys) =
                (d*a + ffDRPLagSum (d :: xs) + ffDRPLagSum ys) + ffDRPSeam (d :: xs) ys
            simp only [ih,add_assoc]

theorem ff_drp_square_concat (xs ys : List R) :
    ffDRPSquareSum (xs ++ ys) = ffDRPSquareSum xs + ffDRPSquareSum ys := by
    induction xs with
    | nil => rw [List.nil_append,ffDRPSquareSum,zero_add]
    | cons a xs ih =>
        change a*a + ffDRPSquareSum (xs ++ ys) = (a*a + ffDRPSquareSum xs) + ffDRPSquareSum ys
        rw [ih,add_assoc]

theorem ff_drp_joint_packet_records_both (p : N) (g : FFLateralSite) (j : TreeN) :
    let z := ffDRPBank p g j [𝟙+𝟙,𝟘]
    (omegaHaarCompletion_energy p (ffDRPSharp p g j false z) = 𝟙+𝟙) ∧
    (omegaHaarCompletion_energy p (ffDRPSharp p g j true z) = 𝟙+𝟙) := by
    have h := ff_drp_sharp_bank_energies p g j 𝟙 𝟙
    rw [add_neg_cancel,one_mul,one_mul] at h
    exact h

#print axioms LocalStar.Rootless.ff_drp_port_polarized_balance
#print axioms LocalStar.Rootless.ff_drp_cross_balance
#print axioms LocalStar.Rootless.ff_drp_shifted_drive
#print axioms LocalStar.Rootless.ff_drp_process_realized
#print axioms LocalStar.Rootless.ff_drp_lag_concat
#print axioms LocalStar.Rootless.ff_drp_square_concat
#print axioms LocalStar.Rootless.ff_drp_joint_packet_records_both
end LocalStar.Rootless
