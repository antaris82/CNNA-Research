import Phase3_0250.CL160NativeSourceRecordBirth

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.ClosedReturn
namespace CNNA.MaxwellChannel

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "Y" => ffLateralOut p h
local notation "W" => ffLateralIn p h
local notation "T" => round p c b

def outgoing (z : V p) (j : TreeN) : F := B p (Y (s j)) z
def incoming (z : V p) (j : TreeN) : F := B p (W j) z

theorem shift_out (z : V p) (j : TreeN) :
    outgoing p c (T z) (s j) = outgoing p c z j := by
    let L := ffLateralLimit p g true
    have hh := (retained p c b (L z) j).2
    have hf := ff_lateral_other_cut_fixed p g true c.g.secondOut (Ne.symm c.g.outOut)
        (Ne.symm c.g.inOut) (Y (s j))
    rw [show omegaHaarCompletion_reminimize p (ffBufferRead c.g.first.node c.g.first.arity c.g.secondOut)
        (Y (s j)) = Y (s j) from ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.secondOut (s j)] at hf
    have hy := ff_lateral_limit_pair p g true (Y (s j)) z
    rw [hf] at hy
    exact hh.trans hy

theorem shift_in (z : V p) (j : TreeN) :
    incoming p c (T z) j = incoming p c z (s j) :=
    right_inlet p c b z j

theorem shift_axis (j : TreeN) : T (Y (s j)) = Y (s (s j)) := by
    apply RetentionFeedback.unit_on_axis p _ _ (cl104_gVV p h _)
    · rw [round_pair,cl104_gVV]
    · exact (shift_out p c b (Y (s j)) j).trans (cl104_gVV p h _)

local notation "R" => outgoing p c
local notation "I" => incoming p c

def electric (z : V p) (j : TreeN) := R z j + I z j
def magnetic (z : V p) (j : TreeN) := R z j + -(I z j)

local notation "E" => electric p c
local notation "M" => magnetic p c

theorem recover (z : V p) (j : TreeN) :
    E z j + M z j = R z j + R z j ∧ E z j + -(M z j) = I z j + I z j := by
    let x := PE.var o
    let y := PE.var (s o)
    exact ⟨polyCheck_sound (lookup [R z j,I z j])
        (show polyCheck ((x+y)+(x+ -y)) (x+x) = true from by decide +kernel),
        polyCheck_sound (lookup [R z j,I z j])
        (show polyCheck ((x+y)+ -(x+ -y)) (y+y) = true from by decide +kernel)⟩

theorem characteristic (z : V p) (j : TreeN) :
    E (T z) (s j) + M (T z) (s j) = E z j + M z j ∧
    E (T z) j + -(M (T z) j) = E z (s j) + -(M z (s j)) := by
    rw [(recover p c (T z) (s j)).1,(recover p c z j).1,shift_out,
        (recover p c (T z) j).2,(recover p c z (s j)).2,shift_in]
    exact ⟨rfl,rfl⟩

theorem coupled (z : V p) (j : TreeN) :
    E (T z) (s j) + E (T z) (s j) = (E z j + M z j) + (E z (s (s j)) + -(M z (s (s j)))) ∧
    M (T z) (s j) + M (T z) (s j) = (E z j + M z j) + -(E z (s (s j)) + -(M z (s (s j)))) := by
    rw [(recover p c z j).1,(recover p c z (s (s j))).2]
    unfold electric magnetic
    rw [shift_in,shift_out]
    let x := PE.var o
    let y := PE.var (s o)
    exact ⟨polyCheck_sound (lookup [R z j,I z (s (s j))])
        (show polyCheck ((x+y)+(x+y)) ((x+x)+(y+y)) = true from by decide +kernel),
        polyCheck_sound (lookup [R z j,I z (s (s j))])
        (show polyCheck ((x+ -y)+(x+ -y)) ((x+x)+ -(y+y)) = true from by decide +kernel)⟩

theorem wave (z : V p) (j : TreeN) :
    E (T (T z)) (s j) + E z (s j) = E (T z) j + E (T z) (s (s j)) ∧
    M (T (T z)) (s j) + M z (s j) = M (T z) j + M (T z) (s (s j)) := by
    unfold electric magnetic
    rw [shift_out,shift_in,shift_in,shift_in,shift_out]
    let x := PE.var o
    let y := PE.var (s o)
    let u := PE.var (s (s o))
    let v := PE.var (s (s (s o)))
    let vals := lookup [R (T z) j,I z (s (s (s j))),R z (s j),I z (s j)]
    exact ⟨polyCheck_sound vals
        (show polyCheck ((x+y)+(u+v)) ((x+v)+(u+y)) = true from by decide +kernel),
        polyCheck_sound vals
        (show polyCheck ((x+ -y)+(u+ -v)) ((x+ -v)+(u+ -y)) = true from by decide +kernel)⟩

theorem clean_travel (z : V p) (hz : ClosedReturn.clean p c z) (n j : TreeN) :
    let w := UnaryPath.iterate T n z
    E w j = R w j ∧ M w j = R w j := by
    dsimp only
    have hi : I (UnaryPath.iterate T n z) j = 𝟘 := (clean_orbit p c b z hz n).2 j
    unfold electric magnetic
    rw [hi,neg_zero,add_zero]
    exact ⟨rfl,rfl⟩

end CNNA.MaxwellChannel
