import Phase3_0264.TagDependence
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm CNNA.ContactTreeN CNNA.TagTransport
namespace CNNA.TagSeparation
local notation "D" => r173RotationNorm
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
variable (p : N) (c : Site)

theorem right_location (j a : TreeZ) (n : TreeN) :
        walkR j n=a ↔ j=a+TreeZ.ofN n := by
    constructor
    · intro h
      rw [walkR] at h
      rw [← h,add_assoc,neg_add_cancel,add_zero]
    · intro h
      rw [walkR,h,add_assoc,add_neg_cancel,add_zero]

theorem left_location (j a : TreeZ) (n : TreeN) :
        walkL j n=a ↔ j=a+ -(TreeZ.ofN n) := by
    constructor
    · intro h
      rw [walkL] at h
      rw [← h,add_assoc,add_neg_cancel,add_zero]
    · intro h
      rw [walkL,h,add_assoc,neg_add_cancel,add_zero]

theorem right_localized (w : TreeN) (L : List TreeZ) (hL : L.Nodup) (x : H p)
        (a j : TreeZ) (n : TreeN) (hw : TrailR w j n)
        (h : ∀ i, i≠a → D (rtag p c (stride i) x)=𝟘)
        (hj : j≠a+TreeZ.ofN n) :
        D (rtag p c (stride j) (run p c w L x n))=𝟘 := by
    rw [right_norm p c w L hL x j n hw]
    exact h _ (fun e => hj ((right_location j a n).mp e))

theorem left_localized (w : TreeN) (L : List TreeZ) (hL : L.Nodup) (x : H p)
        (a j : TreeZ) (n : TreeN) (hw : TrailL w j n)
        (h : ∀ i, i≠a → D (ltag p c (stride i) x)=𝟘)
        (hj : j≠a+ -(TreeZ.ofN n)) :
        D (ltag p c (stride j) (run p c w L x n))=𝟘 := by
    rw [left_norm p c w L hL x j n hw]
    exact h _ (fun e => hj ((left_location j a n).mp e))

theorem right_marker (w : TreeN) (L : List TreeZ) (hL : L.Nodup) (x : H p)
        (a : TreeZ) (n : TreeN) (hw : TrailR w (a+TreeZ.ofN n) n) :
        D (rtag p c (stride (a+TreeZ.ofN n)) (run p c w L x n)) =
        D (rtag p c (stride a) x) := by
    rw [right_norm p c w L hL x _ n hw,(right_location _ a n).mpr rfl]

theorem left_marker (w : TreeN) (L : List TreeZ) (hL : L.Nodup) (x : H p)
        (a : TreeZ) (n : TreeN) (hw : TrailL w (a+ -(TreeZ.ofN n)) n) :
        D (ltag p c (stride (a+ -(TreeZ.ofN n))) (run p c w L x n)) =
        D (ltag p c (stride a) x) := by
    rw [left_norm p c w L hL x _ n hw,(left_location _ a n).mpr rfl]

theorem separated (a : TreeZ) (n : TreeN) (hn : n≠o) :
        a+TreeZ.ofN n ≠ a+ -(TreeZ.ofN n) := by
    intro h
    have e := CRing.add_left_cancel h
    have z := congrArg TreeZ.pos e
    cases n with
    | nil => exact hn rfl
    | cons d n => exact nomatch z

theorem no_joint_marker (w : TreeN) (L : List TreeZ) (hL : L.Nodup) (x : H p)
        (a j : TreeZ) (n : TreeN) (hn : n≠o) (hr : TrailR w j n) (hl : TrailL w j n)
        (hR : ∀ i, i≠a → D (rtag p c (stride i) x)=𝟘)
        (hL' : ∀ i, i≠a → D (ltag p c (stride i) x)=𝟘) :
        D (rtag p c (stride j) (run p c w L x n))=𝟘 ∨
        D (ltag p c (stride j) (run p c w L x n))=𝟘 := by
    by_cases h : j=a+TreeZ.ofN n
    · right
      apply left_localized p c w L hL x a j n hl hL'
      rw [h]
      exact separated a n hn
    · left
      exact right_localized p c w L hL x a j n hr hR h

end CNNA.TagSeparation
