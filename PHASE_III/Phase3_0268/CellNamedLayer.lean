import Phase3_0268.CellLayerLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN CNNA.CellLayerLimit
namespace CNNA.CellNamedLayer
open Energy

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "I" => r173RotationInv
local notation "B" => omegaHaarCompletion_pair
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Name" => OmegaHaarNamedEnergyCauchy
local notation "N" => OmegaNode TreeN.zero
local notation "J" => omegaHaarNamedEnergy_class
local notation "D" => r73HaarSqDist
local notation "E" => omegaHaarCompletion_energy
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local infix:50 " ≤ₚ " => TreeN.PathLE

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable (p : N) (c : Site)

def coord (a b : CSeq QStar) : C := (mkR a,mkR b)

def nameRight (j : TreeZ) : Name p :=
    ffNamedBlock p c.g.first.node c.g.first.arity (ffBufferWord c.g.first.arity c.k (address j))

def nameLeft (j : TreeZ) : Name p :=
    ffNamedBlock p c.g.first.node c.g.first.arity (ffBufferWord c.g.first.arity c.l (address j))

theorem name_right (j : TreeZ) : J p (nameRight p c j) = right p c j := rfl
theorem name_left (j : TreeZ) : J p (nameLeft p c j) = left p c j := rfl

def namedFrame (u v : Name p) (a b : CSeq QStar) : Name p :=
    omegaHaarNamedSum p (omegaHaarNamedScale p a u) (omegaHaarNamedScale p b v)

theorem named_frame (u v : Name p) (a b : CSeq QStar) :
    J p (namedFrame p u v a b) = r169Frame p (J p u) (J p v) (mkR a) (mkR b) := rfl

def namedGate (d : TreeZ) (a b : CSeq QStar) (j : TreeZ) (x : Name p) : Name p :=
    let u := nameRight p c j
    let v := nameLeft p c (j+d)
    let f := ffNamedPairScalar p x u
    let h := ffNamedPairScalar p x v
    omegaHaarNamedSum p (ffNamedDifference p x (namedFrame p u v f h))
        (namedFrame p u v (addSeq (mulSeq a f) (negSeq (mulSeq b h)))
            (addSeq (mulSeq b f) (mulSeq a h)))

theorem named_gate (d : TreeZ) (a b : CSeq QStar) (j : TreeZ) (x : Name p) :
    J p (namedGate p c d a b j x) = gate p c d (coord a b) j (J p x) := rfl

def namedLayer (d : TreeZ) (a b : CSeq QStar) : List TreeZ → Name p → Name p
    | [], x => x
    | j::js,x => namedGate p c d a b j (namedLayer d a b js x)

theorem named_layer (d : TreeZ) (a b : CSeq QStar) (L : List TreeZ) (x : Name p) :
    J p (namedLayer p c d a b L x) = layer p c d (coord a b) L (J p x) := by
    induction L with
    | nil => rfl
    | cons j L ih => rw [namedLayer,named_gate,ih,layer]

def modulus (x : Name p) (k : TreeN) : TreeN := ffTailNamedModulus p x (s (s k))

theorem tail_bound (x : Name p) (k l : TreeN) (hl : modulus p x k ≤ₚ l) :
    omegaRealTwo * E p (tail p c l (J p x)) + omegaRealTwo * E p (tail p c l (J p x)) ≤
    ofQ (eps (K := QStar) k) := by
    have h := ff_tail_named_two_arms p x (s (s k)) c.g.first.z c.g.first.height c.g.first.side c.g.first.address
        c.g.first.arity c.g.first.arity c.k c.l c.sep l l hl hl
    change E p (tail p c l (J p x)) ≤ ofQ (eps (K := QStar) (s (s k))) at h
    have h₁ := TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h
    have h₂ := TreeR.add_le_add h₁ h₁
    rw [omegaRealTwo_mul_eq_add (ofQ (eps (K := QStar) (s (s k)))),← ofQ_add,eps_succ_add,← ofQ_add,eps_succ_add] at h₂
    exact h₂

theorem named_cauchy (r : Bool) (a b : CSeq QStar) (hz : G (coord a b)) (x : Name p) :
    OmegaPinnedRealEnergyCauchy
        (fun l => omegaHaarNamedEnergyLimit p (namedLayer p c (offset r) a b (window l) x))
        (modulus p x) := by
    apply (r73_haarCauchy_iff_sqDist p (fun l => J p (namedLayer p c (offset r) a b (window l) x))
        (modulus p x)).2
    intro k l m hl hm
    rw [named_layer,named_layer]
    rcases TreeN.le_or_lt l m with h|h
    · exact TreeR.le_trans (layer_error p c r _ hz l m h _) (tail_bound p c x k l hl)
    · rw [p3g_sqdist_symm]
      exact TreeR.le_trans (layer_error p c r _ hz m l (TreeN.le_of_lt h) _) (tail_bound p c x k m hm)

def limitName (r : Bool) (a b : CSeq QStar) (hz : G (coord a b)) (x : Name p) : Name p :=
    omegaHaarNamedDiagonal p (fun l => namedLayer p c (offset r) a b (window l) x)
        (modulus p x) (named_cauchy p c r a b hz x)

theorem named_limit (r : Bool) (a b : CSeq QStar) (hz : G (coord a b)) (x : Name p) :
    OmegaHaarCompletionConverges p
        (fun l => layer p c (offset r) (coord a b) (window l) (J p x))
        (J p (limitName p c r a b hz x)) := by
    have he := funext (fun l => named_layer p c (offset r) a b (window l) x)
    rw [← he]
    exact omegaHaarNamedDiagonal_strong p _ _ (named_cauchy p c r a b hz x)

def limitLayer (r : Bool) (a b : CSeq QStar) (hz : G (coord a b)) : H p → H p :=
    Quotient.lift (fun x => J p (limitName p c r a b hz x)) (by
        intro x y he
        have hh := Quotient.sound he
        change J p x = J p y at hh
        have hy := named_limit p c r a b hz y
        rw [← hh] at hy
        exact omegaHaarCompletion_limit_unique p _ _ _ (named_limit p c r a b hz x) hy)

theorem layer_limit (r : Bool) (a b : CSeq QStar) (hz : G (coord a b)) (x : H p) :
    OmegaHaarCompletionConverges p
        (fun l => layer p c (offset r) (coord a b) (window l) x)
        (limitLayer p c r a b hz x) := by
    refine Quotient.inductionOn x ?_
    intro y
    exact named_limit p c r a b hz y

theorem limit_error (r : Bool) (a b : CSeq QStar) (hz : G (coord a b)) (l : TreeN) (x : H p) :
    D p (limitLayer p c r a b hz x) (layer p c (offset r) (coord a b) (window l) x) ≤
        omegaRealTwo * E p (tail p c l x) + omegaRealTwo * E p (tail p c l x) := by
    apply p3c_limit_sqdist_bound p _ _ (layer_limit p c r a b hz x) l l
    intro m hm
    rw [p3g_sqdist_symm]
    exact layer_error p c r _ hz l m hm x

end CNNA.CellNamedLayer
