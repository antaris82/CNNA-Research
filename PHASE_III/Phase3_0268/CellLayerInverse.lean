import Phase3_0268.CellNamedLayer
import Phase3_0218.CL216CompletionDynamics

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN CNNA.CellLayerLimit CNNA.CellNamedLayer
namespace CNNA.CellLayerInverse

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "I" => r173RotationInv
local notation "M" => r173RotationMul
local notation "B" => omegaHaarCompletion_pair
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "D" => r73HaarSqDist
local notation "conv" => OmegaHaarCompletionConverges
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable (p : N) (c : Site)

def delta (d : TreeZ) (z : C) (j : TreeZ) (x : C) (y : H p) : F :=
    -B p (r169Frame p (right p c j) (left p c (j+d)) x.1 x.2) y +
        B p (r169Frame p (right p c j) (left p c (j+d)) (M z x).1 (M z x).2) y

theorem gate_delta (d : TreeZ) (z : C) (j : TreeZ) (x y : H p) :
    B p (gate p c d z j x) y = B p x y + delta p c d z j (probe p c d x j) y := by
    unfold gate r174AmbientRotation r174PlaneComplement r174PlaneProjection r173RotationAction delta probe
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_left,add_assoc]
    rfl

theorem commute (d : TreeZ) (z v : C) (hz : G z) (hv : G v) (i j : TreeZ) (h : i ≠ j) (x : H p) :
    gate p c d z i (gate p c d v j x) = gate p c d v j (gate p c d z i x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_comm p y _,omegaHaarCompletion_pair_comm p y _]
    rw [gate_delta p c d z i,gate_delta p c d v j,gate_off p c d v hv h]
    rw [gate_delta p c d v j,gate_delta p c d z i,gate_off p c d z hz (Ne.symm h)]
    rw [add_assoc,add_assoc,add_comm (delta p c d v j _ _)]

theorem layer_commute (d : TreeZ) (z v : C) (hz : G z) (hv : G v) (i : TreeZ) (L : List TreeZ)
    (hi : i ∉ L) (x : H p) :
    layer p c d v L (gate p c d z i x) = gate p c d z i (layer p c d v L x) := by
    induction L with
    | nil => rfl
    | cons j L ih =>
        rw [layer,layer,ih (fun h => hi (List.mem_cons.mpr (.inr h)))]
        exact commute p c d v z hv hz j i (fun h => hi (List.mem_cons.mpr (.inl h.symm))) _

theorem layer_inverse (d : TreeZ) (z : C) (hz : G z) (L : List TreeZ) (hL : L.Nodup) (x : H p) :
    layer p c d (I z) L (layer p c d z L x) = x := by
    induction L with
    | nil => rfl
    | cons j L ih =>
        obtain ⟨hj,hL⟩ := List.nodup_cons.mp hL
        rw [layer,layer,layer_commute p c d z (I z) hz (r173Rotation_inv_unit z hz) j L hj,ih hL]
        exact r174AmbientRotation_inverse p _ _ _ (frame p c j (j+d)) z hz

theorem limit_distance (r : Bool) (a b : CSeq QStar) (hz : G (coord a b)) (x y : H p) :
    D p (limitLayer p c r a b hz x) (limitLayer p c r a b hz y) = D p x y := by
    have h := CompletionDynamics.distance_limit p _ _ _ _
        (layer_limit p c r a b hz x) (layer_limit p c r a b hz y)
    have he : (fun w => D p (layer p c (offset r) (coord a b) (window w) x)
        (layer p c (offset r) (coord a b) (window w) y)) = fun _ => D p x y :=
        funext (fun w => layer_distance p c _ _ hz w x y)
    rw [he] at h
    exact TreeR.limit_unique h (omegaRealConverges_constant _)

theorem inverse_unit (a b : CSeq QStar) (hz : G (coord a b)) : G (coord a (negSeq b)) :=
    r173Rotation_inv_unit (coord a b) hz

theorem limit_inverse (r : Bool) (a b : CSeq QStar) (hz : G (coord a b)) (x : H p) :
    limitLayer p c r a (negSeq b) (inverse_unit a b hz) (limitLayer p c r a b hz x) = x := by
    let y := limitLayer p c r a b hz x
    apply omegaHaarCompletion_limit_unique p _ _ _ (layer_limit p c r a (negSeq b) (inverse_unit a b hz) y)
    apply (r73_haarConverges_iff_sqDist p _ _).2
    intro k
    obtain ⟨l,hl⟩ := (r73_haarConverges_iff_sqDist p _ _).1 (layer_limit p c r a b hz x) k
    refine ⟨l,fun m hm => ?_⟩
    change D p x (layer p c (offset r) (I (coord a b)) (window m) y) ≤ _
    calc
      _ = D p (layer p c (offset r) (I (coord a b)) (window m)
        (layer p c (offset r) (coord a b) (window m) x))
        (layer p c (offset r) (I (coord a b)) (window m) y) := by
        rw [layer_inverse p c _ _ hz _ (nodup m)]
      _ = D p (layer p c (offset r) (coord a b) (window m) x) y :=
        layer_distance p c _ _ (inverse_unit a b hz) m _ _
      _ = D p y (layer p c (offset r) (coord a b) (window m) x) := p3g_sqdist_symm _ _ _
      _ ≤ _ := hl m hm

end CNNA.CellLayerInverse
