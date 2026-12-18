import Phase3_0215.CL113Metric
-- CL-113 (claim 544f92715d2d47be9fdd55112f6c1260): accepted candidate file candidates/CL-113/544f92715d2d47be9fdd55112f6c1260/CL113FullEdge.lean, body verbatim; integrated as native module Phase3_0215.CL113FullEdge; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

local notation "V" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero

def gf113EdgeLoad (a : V) (e : E) (x : V) : QStar :=
    gf110Orientation a e * (pt e.1 x + -pt (gf113Far e) x)

private theorem gf113_pair_load (F : V → QStar) (a : V) (e : E) (B : List V)
    (hB : NodupL B) (hp : InL e.1 B) (hc : InL (gf113Far e) B) :
    gf113Dot B F (gf113EdgeLoad a e) =
      gf110Orientation a e * (F e.1 + -F (gf113Far e)) := by
    unfold gf113Dot gf113EdgeLoad
    calc
      _ = sumL B (fun x => gf110Orientation a e *
            (pt e.1 x * F x + -(pt (gf113Far e) x * F x))) := by
        apply sumL_congr
        intro x _
        rw [mul_comm (F x),mul_assoc,right_distrib,neg_mul]
      _ = _ := by
        rw [sumL_mul_left,sumL_add,sumL_neg,
          sumL_pt_mem hB hp,sumL_pt_mem hB hc]

theorem gf113_full_edge_load_solves (a : V) (e : E) (B : List V)
    (hB : NodupL B) (hp : InL e.1 B) (hc : InL (gf113Far e) B) (x : V) :
    gf113Act (omegaGreenUnitColumn a) B (gf113EdgeLoad a e) x = gf113Chi a e x := by
    change gf113Dot B (omegaGreenUnitColumn a x) (gf113EdgeLoad a e) = _
    rw [gf113_pair_load _ a e B hB hp hc]
    change gf110Orientation a e * omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a x) e = _
    rw [gf110_column_drop,← mul_assoc,gf110_orientation_square,one_mul]
    rfl

theorem gf113_edge_cut_orientation (a : V) (e : E) :
    gf113Chi a e e.1 + -gf113Chi a e (gf113Far e) = gf110Orientation a e := by
    letI : Decidable (OmegaInCone TreeN.zero (gf113Far e) a) := omegaConeDecidable (gf113Far e) a
    have hc : gf113Bit e (gf113Far e) = true := (gf113_bit_true _ _).mpr ⟨[],rfl⟩
    have hp : gf113Bit e e.1 = false := by
      cases h : gf113Bit e e.1
      · rfl
      · exact (omega_not_inCone_child_parent TreeN.zero e.1 e.2
          ((gf113_bit_true _ _).mp h)).elim
    rw [gf113_chi_bits,gf113_chi_bits,hp,hc]
    change gf113Mismatch (gf113Bit e a) false + -gf113Mismatch (gf113Bit e a) true =
      if OmegaInCone TreeN.zero (gf113Far e) a then 𝟙 else -𝟙
    by_cases h : OmegaInCone TreeN.zero (gf113Far e) a
    · rw [(gf113_bit_true _ _).mpr h,ite_eq_left h,gf113Mismatch,gf113Mismatch]
      simp only [Bool.true_eq_false,ite_false,ite_true,neg_zero,add_zero]
    · have hbit : gf113Bit e a = false := by
        cases hh : gf113Bit e a
        · rfl
        · exact (h ((gf113_bit_true _ _).mp hh)).elim
      rw [hbit,ite_eq_right h,gf113Mismatch,gf113Mismatch]
      simp only [Bool.false_eq_true,ite_false,ite_true,zero_add]

theorem gf113_full_edge_leverage (a : V) (e : E) (B : List V)
    (hB : NodupL B) (hp : InL e.1 B) (hc : InL (gf113Far e) B) :
    gf113Dot B (gf113Chi a e) (gf113EdgeLoad a e) = 𝟙 := by
    rw [gf113_pair_load _ a e B hB hp hc,gf113_edge_cut_orientation,gf110_orientation_square]

theorem gf113_full_edge_denominator (a : V) (e : E) (B : List V) (r : QStar)
    (hB : NodupL B) (hp : InL e.1 B) (hc : InL (gf113Far e) B) :
    𝟙 + (r + -𝟙)*gf113Dot B (gf113Chi a e) (gf113EdgeLoad a e) = r := by
    rw [gf113_full_edge_leverage a e B hB hp hc,mul_one,add_comm,add_assoc,neg_add_cancel,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.gf113_full_edge_load_solves
#print axioms LocalStar.Rootless.gf113_edge_cut_orientation
#print axioms LocalStar.Rootless.gf113_full_edge_leverage
#print axioms LocalStar.Rootless.gf113_full_edge_denominator
