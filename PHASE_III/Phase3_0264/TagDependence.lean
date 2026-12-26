import Phase3_0264.TagTransport
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm CNNA.OmegaCellTreeN CNNA.ContactTreeN CNNA.TagTransport
namespace CNNA.TagDependence
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "tri" => s (s (s o))
local infix:50 " ≤ₚ " => TreeN.PathLE
local notation "rad" => TreeZ.absN

variable (p : N) (c : Site)

def inputProduct (x : H p) (j : TreeZ) (n : TreeN) : F :=
    (cell p c x (stride (walkR j n))).1 * (cell p c x (stride (walkL j n))).2

def ControlWindow (w : TreeN) (j : TreeZ) (n : TreeN) : Prop :=
    rad (stride j)+tri*n ≤ₚ w

def SameControl (w : TreeN) (L K : List TreeZ) (x y : H p)
        (j : TreeZ) (n : TreeN) : Prop :=
    (j ∈ L ↔ j ∈ K) ∧
    (j ∈ L → ControlWindow w j n ∧ inputProduct p c x j n = inputProduct p c y j n)

theorem same_control_turn (w : TreeN) (L K : List TreeZ) (x y : H p)
        (j : TreeZ) (n : TreeN) (h : SameControl p c w L K x y j n) :
        atTurn p c L j (run p c w L x n) =
        atTurn p c K j (run p c w K y n) := by
    obtain ⟨hm,he⟩ := h
    by_cases hj : j ∈ L
    · obtain ⟨hw,hxy⟩ := he hj
      rw [atTurn,atTurn,ite_eq_left hj,ite_eq_left (hm.mp hj),
          trigger p c w L x n j hw,trigger p c w K y n j hw]
      exact congrArg turn hxy
    · rw [atTurn,atTurn,ite_eq_right hj,ite_eq_right (fun h => hj (hm.mpr h))]

def RightInputs (w : TreeN) (L K : List TreeZ) (x y : H p) (j : TreeZ) : TreeN → Prop
    | [] => rtag p c (stride j) x = rtag p c (stride j) y
    | _::n => TagWindow w j ∧ SameControl p c w L K x y (j+ -𝟙) n ∧
        RightInputs w L K x y (j+ -𝟙) n

def LeftInputs (w : TreeN) (L K : List TreeZ) (x y : H p) (j : TreeZ) : TreeN → Prop
    | [] => ltag p c (stride j) x = ltag p c (stride j) y
    | _::n => TagWindow w j ∧ SameControl p c w L K x y (j+𝟙) n ∧
        LeftInputs w L K x y (j+𝟙) n

theorem right_exact_domain (w : TreeN) (L K : List TreeZ) (hL : L.Nodup) (hK : K.Nodup)
        (x y : H p) (j : TreeZ) (n : TreeN) (h : RightInputs p c w L K x y j n) :
        rtag p c (stride j) (run p c w L x n) =
        rtag p c (stride j) (run p c w K y n) := by
    induction n generalizing j with
    | nil => exact h
    | cons d n ih =>
      cases d
      obtain ⟨hw,hc,hr⟩ := h
      rw [run,run,right_step p c w L hL _ j hw,right_step p c w K hK _ j hw,
          same_control_turn p c w L K x y (j+ -𝟙) n hc,ih (j+ -𝟙) hr]

theorem left_exact_domain (w : TreeN) (L K : List TreeZ) (hL : L.Nodup) (hK : K.Nodup)
        (x y : H p) (j : TreeZ) (n : TreeN) (h : LeftInputs p c w L K x y j n) :
        ltag p c (stride j) (run p c w L x n) =
        ltag p c (stride j) (run p c w K y n) := by
    induction n generalizing j with
    | nil => exact h
    | cons d n ih =>
      cases d
      obtain ⟨hw,hc,hr⟩ := h
      rw [run,run,left_step p c w L hL _ j hw,left_step p c w K hK _ j hw,
          same_control_turn p c w L K x y (j+𝟙) n hc,ih (j+𝟙) hr]

theorem no_trigger_at (w : TreeN) (L : List TreeZ) (x : H p) (j : TreeZ) (n : TreeN)
        (hw : ControlWindow w j n) (h : inputProduct p c x j n = 𝟘) :
        hit p c (stride j) (run p c w L x n) = run p c w L x n := by
    apply quiet
    rw [trigger p c w L x n j hw]
    exact h

theorem no_trigger_from_right (w : TreeN) (L : List TreeZ) (x : H p) (j : TreeZ) (n : TreeN)
        (hw : ControlWindow w j n) (h : (cell p c x (stride (walkR j n))).1 = 𝟘) :
        hit p c (stride j) (run p c w L x n) = run p c w L x n := by
    apply no_trigger_at p c w L x j n hw
    rw [inputProduct,h,zero_mul]

theorem no_trigger_from_left (w : TreeN) (L : List TreeZ) (x : H p) (j : TreeZ) (n : TreeN)
        (hw : ControlWindow w j n) (h : (cell p c x (stride (walkL j n))).2 = 𝟘) :
        hit p c (stride j) (run p c w L x n) = run p c w L x n := by
    apply no_trigger_at p c w L x j n hw
    rw [inputProduct,h,mul_zero]

end CNNA.TagDependence
