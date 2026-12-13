module

public import LocalStar.ResponseGenesisLongitudinalTriangularFirst

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23aj6_pair_wedge_column
    (a c d : LV four → QStar) (v : LV four) :
    pair a (fun x => wedge c d x v) =
      pair a c * d v + -(pair a d * c v) := by
  calc
    pair a (fun x => wedge c d x v) =
        sumV four (fun x => (a x * c x) * d v +
          -((a x * d x) * c v)) := by
      change sumV four (fun x => a x *
        (c x * d v + -(d x * c v))) = _
      exact sumV_congr (fun x => by
        rw [left_distrib, mul_neg,
          ← mul_assoc (a x) (c x) (d v),
          ← mul_assoc (a x) (d x) (c v)])
    _ = sumV four (fun x => (a x * c x) * d v) +
          -sumV four (fun x => (a x * d x) * c v) := by
      rw [sumV_sub]
    _ = pair a c * d v + -(pair a d * c v) := by
      rw [sumV_mul_right, sumV_mul_right]
      rfl

theorem b23aj6_wedge_product_entry
    (a b c d : LV four → QStar) (u v : LV four) :
    opMul (wedge a b) (wedge c d) u v =
      a u * (pair b c * d v + -(pair b d * c v)) +
        -(b u * (pair a c * d v + -(pair a d * c v))) := by
  calc
    opMul (wedge a b) (wedge c d) u v =
        act (wedge a b) (fun z => wedge c d z v) u := rfl
    _ = a u * pair b (fun z => wedge c d z v) +
        -(b u * pair a (fun z => wedge c d z v)) :=
          act_wedge a b (fun z => wedge c d z v) u
    _ = a u * (pair b c * d v + -(pair b d * c v)) +
        -(b u * (pair a c * d v + -(pair a d * c v))) := by
      rw [b23aj6_pair_wedge_column b c d v,
        b23aj6_pair_wedge_column a c d v]

theorem b23aj6_wedge_comm_entry
    (a b c d : LV four → QStar) (u v : LV four) :
    comm (wedge a b) (wedge c d) u v =
      (a u * (pair b c * d v + -(pair b d * c v)) +
        -(b u * (pair a c * d v + -(pair a d * c v)))) +
      -(c u * (pair d a * b v + -(pair d b * a v)) +
        -(d u * (pair c a * b v + -(pair c b * a v)))) := by
  change opMul (wedge a b) (wedge c d) u v +
    -opMul (wedge c d) (wedge a b) u v = _
  rw [b23aj6_wedge_product_entry a b c d u v,
    b23aj6_wedge_product_entry c d a b u v]

theorem b23aj6_bracket_smul
    (r s : QStar) (a b c d : LV four → QStar) (u v : LV four) :
    comm (opSmul r (wedge a b)) (opSmul s (wedge c d)) u v =
      r * (s * comm (wedge a b) (wedge c d) u v) := by
  rw [comm_smul_left, comm_smul_right]

theorem b23aj6_B12_bridge (u v : LV four) :
    b23aj2B12 u v =
      (inv (card (K := QStar) four b15Stage2) *
       inv (card (K := QStar) four b15Stage2)) *
      ((inv (card (K := QStar) four b15Stage3) *
        inv (card (K := QStar) four b15Stage3)) *
       comm (wedge (sigR b15Stage2) (sigR b15Stage1))
         (wedge (sigR b15Stage3) (sigR b15Stage2)) u v) := by
  change comm
    (comm (b23aaStageQCandidate b15Stage2)
      (b23aaStageQCandidate b15Stage1))
    (comm (b23aaStageQCandidate b15Stage3)
      (b23aaStageQCandidate b15Stage2)) u v = _
  rw [b23ah_longitudinal_stage12, b23ah_longitudinal_stage23]
  exact b23aj6_bracket_smul _ _ _ _ _ _ u v

theorem b23aj6_B13_bridge (u v : LV four) :
    b23aj2B13 u v =
      (inv (card (K := QStar) four b15Stage2) *
       inv (card (K := QStar) four b15Stage2)) *
      ((inv (card (K := QStar) four b15Stage4) *
        inv (card (K := QStar) four b15Stage4)) *
       comm (wedge (sigR b15Stage2) (sigR b15Stage1))
         (wedge (sigR b15Stage4) (sigR b15Stage3)) u v) := by
  change comm
    (comm (b23aaStageQCandidate b15Stage2)
      (b23aaStageQCandidate b15Stage1))
    (comm (b23aaStageQCandidate b15Stage4)
      (b23aaStageQCandidate b15Stage3)) u v = _
  rw [b23ah_longitudinal_stage12, b23ah_longitudinal_stage34]
  exact b23aj6_bracket_smul _ _ _ _ _ _ u v

theorem b23aj6_B23_bridge (u v : LV four) :
    b23aj2B23 u v =
      (inv (card (K := QStar) four b15Stage3) *
       inv (card (K := QStar) four b15Stage3)) *
      ((inv (card (K := QStar) four b15Stage4) *
        inv (card (K := QStar) four b15Stage4)) *
       comm (wedge (sigR b15Stage3) (sigR b15Stage2))
         (wedge (sigR b15Stage4) (sigR b15Stage3)) u v) := by
  change comm
    (comm (b23aaStageQCandidate b15Stage3)
      (b23aaStageQCandidate b15Stage2))
    (comm (b23aaStageQCandidate b15Stage4)
      (b23aaStageQCandidate b15Stage3)) u v = _
  rw [b23ah_longitudinal_stage23, b23ah_longitudinal_stage34]
  exact b23aj6_bracket_smul _ _ _ _ _ _ u v

end PLie
end LocalStar
