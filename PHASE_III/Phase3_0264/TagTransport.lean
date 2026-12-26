import Phase3_0264.ContactTreeN
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.SixArm CNNA.OmegaCellTreeN CNNA.ContactTreeN CNNA.TreeCellCoordinates
namespace CNNA.TagTransport
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "B" => omegaHaarCompletion_pair
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "tri" => s (s (s o))
local notation "t" => TreeZ.ofN tri
local infix:50 " ≤ₚ " => TreeN.PathLE
local notation "rad" => TreeZ.absN

variable (p : N) (c : Site)

def TagWindow (w : TreeN) (j : TreeZ) : Prop :=
    rad (next (stride j))+tri ≤ₚ w ∧ rad (next2 (stride j))+tri ≤ₚ w

private theorem offset (a b z : TreeZ) : a+b+z=a+z+b := by
    rw [add_assoc,add_comm b z,← add_assoc]

theorem right_fly (w : TreeN) (x : H p) (j : TreeZ) (hw : TagWindow w j) :
        rtag p c (stride j) (fly p c w x) =
        rtag p c (stride (j+ -𝟙)) x := by
    unfold rtag
    rw [shift_read p c w x _ hw.1,shift_read p c w x _ hw.2]
    change ((cell p c x (next (stride j)+ -t)).1,
        (cell p c x (next2 (stride j)+ -t)).1) = _
    rw [next,next2,next,next2,stride_prev]
    rw [offset (stride j) 𝟙 (-t),offset (stride j+𝟙) 𝟙 (-t),
        offset (stride j) 𝟙 (-t)]
    rfl

theorem left_fly (w : TreeN) (x : H p) (j : TreeZ) (hw : TagWindow w j) :
        ltag p c (stride j) (fly p c w x) =
        ltag p c (stride (j+𝟙)) x := by
    unfold ltag
    rw [shift_read p c w x _ hw.1,shift_read p c w x _ hw.2]
    change ((cell p c x (next (stride j)+t)).2,
        (cell p c x (next2 (stride j)+t)).2) = _
    rw [next,next2,next,next2,stride_next]
    rw [offset (stride j) 𝟙 t,offset (stride j+𝟙) 𝟙 t,
        offset (stride j) 𝟙 t]
    rfl

def atTurn (L : List TreeZ) (j : TreeZ) (x : H p) : C :=
    if j ∈ L then turn (strength p c (stride j) x) else U

theorem atTurn_unit (L : List TreeZ) (j : TreeZ) (x : H p) :
        r173RotationUnit (atTurn p c L j x) := by
    unfold atTurn
    split
    · exact turn_unit _
    · exact r173Rotation_one_unit

theorem right_hits (L : List TreeZ) (hL : L.Nodup) (x : H p) (j : TreeZ) :
        rtag p c (stride j) (hits p c L x) =
        M (atTurn p c L j x) (rtag p c (stride j) x) := by
    by_cases hj : j ∈ L
    · rw [atTurn,ite_eq_left hj]
      exact (hits_on p c L x j hL hj).1
    · rw [atTurn,ite_eq_right hj,r173Rotation_mul_comm U,r173Rotation_mul_one]
      exact (hits_off p c L x j hj).1

theorem left_hits (L : List TreeZ) (hL : L.Nodup) (x : H p) (j : TreeZ) :
        ltag p c (stride j) (hits p c L x) =
        M (atTurn p c L j x) (ltag p c (stride j) x) := by
    by_cases hj : j ∈ L
    · rw [atTurn,ite_eq_left hj]
      exact (hits_on p c L x j hL hj).2
    · rw [atTurn,ite_eq_right hj,r173Rotation_mul_comm U,r173Rotation_mul_one]
      exact (hits_off p c L x j hj).2

theorem right_step (w : TreeN) (L : List TreeZ) (hL : L.Nodup)
        (x : H p) (j : TreeZ) (hw : TagWindow w j) :
        rtag p c (stride j) (step p c w L x) =
        M (atTurn p c L (j+ -𝟙) x) (rtag p c (stride (j+ -𝟙)) x) := by
    rw [ContactTreeN.step,right_fly p c w _ j hw,right_hits p c L hL]

theorem left_step (w : TreeN) (L : List TreeZ) (hL : L.Nodup)
        (x : H p) (j : TreeZ) (hw : TagWindow w j) :
        ltag p c (stride j) (step p c w L x) =
        M (atTurn p c L (j+𝟙) x) (ltag p c (stride (j+𝟙)) x) := by
    rw [ContactTreeN.step,left_fly p c w _ j hw,left_hits p c L hL]

def walkR (j : TreeZ) (n : TreeN) : TreeZ := j+ -(TreeZ.ofN n)
def walkL (j : TreeZ) (n : TreeN) : TreeZ := j+TreeZ.ofN n

theorem walkR_zero (j : TreeZ) : walkR j o=j := by
    rw [walkR,TreeZ.ofN_zero,neg_zero,add_zero]
theorem walkL_zero (j : TreeZ) : walkL j o=j := by
    rw [walkL,TreeZ.ofN_zero,add_zero]
theorem walkR_succ (j : TreeZ) (n : TreeN) : walkR j (s n)=walkR (j+ -𝟙) n := by
    rw [walkR,walkR,← TreeN.one_add n,TreeZ.ofN_add,TreeZ.ofN_one,neg_add,add_assoc]
theorem walkL_succ (j : TreeZ) (n : TreeN) : walkL j (s n)=walkL (j+𝟙) n := by
    rw [walkL,walkL,← TreeN.one_add n,TreeZ.ofN_add,TreeZ.ofN_one,add_assoc]

def TrailR (w : TreeN) (j : TreeZ) : TreeN → Prop
    | [] => True
    | _::n => TagWindow w j ∧ TrailR w (j+ -𝟙) n
def TrailL (w : TreeN) (j : TreeZ) : TreeN → Prop
    | [] => True
    | _::n => TagWindow w j ∧ TrailL w (j+𝟙) n

theorem right_norm (w : TreeN) (L : List TreeZ) (hL : L.Nodup) (x : H p)
        (j : TreeZ) (n : TreeN) (hw : TrailR w j n) :
        D (rtag p c (stride j) (run p c w L x n)) =
        D (rtag p c (stride (walkR j n)) x) := by
    induction n generalizing j with
    | nil =>
      change D (rtag p c (stride j) x) = D (rtag p c (stride (walkR j o)) x)
      rw [walkR_zero]
    | cons d n ih =>
      cases d
      obtain ⟨h,ht⟩ := hw
      rw [run,right_step p c w L hL _ j h,r173Rotation_norm_mul]
      have u := atTurn_unit p c L (j+ -𝟙) (run p c w L x n)
      change D _ = 𝟙 at u
      rw [u,one_mul]
      change _ = D (rtag p c (stride (walkR j (s n))) x)
      rw [walkR_succ]
      exact ih (j+ -𝟙) ht

theorem left_norm (w : TreeN) (L : List TreeZ) (hL : L.Nodup) (x : H p)
        (j : TreeZ) (n : TreeN) (hw : TrailL w j n) :
        D (ltag p c (stride j) (run p c w L x n)) =
        D (ltag p c (stride (walkL j n)) x) := by
    induction n generalizing j with
    | nil =>
      change D (ltag p c (stride j) x) = D (ltag p c (stride (walkL j o)) x)
      rw [walkL_zero]
    | cons d n ih =>
      cases d
      obtain ⟨h,ht⟩ := hw
      rw [run,left_step p c w L hL _ j h,r173Rotation_norm_mul]
      have u := atTurn_unit p c L (j+𝟙) (run p c w L x n)
      change D _ = 𝟙 at u
      rw [u,one_mul]
      change _ = D (ltag p c (stride (walkL j (s n))) x)
      rw [walkL_succ]
      exact ih (j+𝟙) ht

end CNNA.TagTransport
