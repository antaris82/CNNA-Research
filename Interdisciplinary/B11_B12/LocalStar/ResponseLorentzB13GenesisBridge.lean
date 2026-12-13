module

public import LocalStar.ResponseLorentzB13BasisNondegenerate

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b15Stage1 (i : Child four) : Bool := single q1 i

def b15Stage2 (i : Child four) : Bool := b15Stage1 i || single q2 i

def b15Stage3 (i : Child four) : Bool := b15Stage2 i || single q3 i

def b15Stage4 (i : Child four) : Bool := b15Stage3 i || single q4 i

def b15LastTransition : Op four :=
  comm (respR b15Stage4) (respR b15Stage3)

theorem b15_stage3_subset (i : Child four)
    (hi : b15Stage3 i = true) : b15Stage4 i = true := by
  change (b15Stage3 i || single q4 i) = true
  rw [hi]
  rfl

theorem b15_last_birth :
    (fun i : Child four => b15Stage4 i && !b15Stage3 i) = single q4 := by
  funext i
  rcases four_cases i with hi | hi | hi | hi <;> subst i <;> rfl

theorem b15_stage4_full (i : Child four) : b15Stage4 i = true := by
  rcases four_cases i with hi | hi | hi | hi <;> subst i <;> rfl

theorem b15_last_transition_wedge (u w : LV four) :
    b15LastTransition u w =
      wedge (sigR (single q4)) (sigR b15Stage3) u w := by
  unfold b15LastTransition
  calc
    comm (respR b15Stage4) (respR b15Stage3) u w =
        wedge (sigR (fun i => b15Stage4 i && !b15Stage3 i))
          (sigR b15Stage3) u w :=
      comm_respR_wedge_nested b15_stage3_subset u w
    _ = wedge (sigR (single q4)) (sigR b15Stage3) u w := by
      rw [b15_last_birth]

end PLie
end LocalStar
