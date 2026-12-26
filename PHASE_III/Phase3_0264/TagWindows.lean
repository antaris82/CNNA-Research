import Phase3_0264.TagSeparation
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ContactTreeN CNNA.TreeCellCoordinates CNNA.TagTransport CNNA.TagDependence
namespace CNNA.TagWindows
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "two" => s (s o)
local notation "tri" => s two
local notation "t" => TreeZ.ofN tri
local notation "rad" => TreeZ.absN
local infix:50 " ≤ₚ " => TreeN.PathLE

def Bound (w : TreeN) (j : TreeZ) (n : TreeN) : Prop :=
    rad (stride j)+tri*n+two ≤ₚ w

private theorem t_eq : t = (𝟙 : TreeZ)+𝟙+𝟙 := rfl

private theorem prev3 (j : TreeZ) : rad (j+ -t) ≤ₚ rad j+tri := by
    rw [t_eq,neg_add,neg_add,← add_assoc,← add_assoc]
    have h := TreeN.le_trans (radius_prev ((j+ -𝟙)+ -𝟙))
        (TreeN.le_trans (succ_le_succ (radius_prev (j+ -𝟙)))
        (succ_le_succ (succ_le_succ (radius_prev j))))
    rw [TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_zero]
    exact h

private theorem next3 (j : TreeZ) : rad (j+t) ≤ₚ rad j+tri := by
    rw [t_eq,← add_assoc,← add_assoc]
    have h := TreeN.le_trans (radius_next ((j+𝟙)+𝟙))
        (TreeN.le_trans (succ_le_succ (radius_next (j+𝟙)))
        (succ_le_succ (succ_le_succ (radius_next j))))
    rw [TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_zero]
    exact h

theorem tag_pad (j : TreeZ) : rad (next (stride j)) ≤ₚ rad (stride j)+two ∧
        rad (next2 (stride j)) ≤ₚ rad (stride j)+two := by
    rw [next,next2,TreeN.add_succ,TreeN.add_succ,TreeN.add_zero]
    exact ⟨TreeN.le_trans (radius_next (stride j)) (TreeN.le_of_lt (TreeN.lt_succ_self _)),
        TreeN.le_trans (radius_next (stride j+𝟙)) (succ_le_succ (radius_next (stride j)))⟩

theorem bound_step {w : TreeN} {j : TreeZ} {n : TreeN}
        (h : Bound w j (s n)) : TagWindow w j := by
    unfold Bound at h
    rw [TreeN.mul_succ,← TreeN.add_assoc,TreeN.add_assoc,TreeN.add_comm (tri*n) two,← TreeN.add_assoc,
        TreeN.add_assoc (rad (stride j)) tri two,TreeN.add_comm tri two,← TreeN.add_assoc] at h
    have h' : rad (stride j)+two+tri ≤ₚ w := TreeN.le_trans (TreeN.le_add _ (tri*n)) h
    exact ⟨TreeN.le_trans (TreeN.add_le_add_right tri (tag_pad j).1) h',
        TreeN.le_trans (TreeN.add_le_add_right tri (tag_pad j).2) h'⟩

theorem bound_prev {w : TreeN} {j : TreeZ} {n : TreeN}
        (h : Bound w j (s n)) : Bound w (j+ -𝟙) n := by
    unfold Bound at *
    rw [stride_prev]
    have e := TreeN.add_le_add_right two (TreeN.add_le_add_right (tri*n) (prev3 (stride j)))
    change _ ≤ₚ (rad (stride j)+tri+tri*n)+two at e
    rw [TreeN.add_assoc (rad (stride j)),← TreeN.mul_succ] at e
    exact TreeN.le_trans e h

theorem bound_next {w : TreeN} {j : TreeZ} {n : TreeN}
        (h : Bound w j (s n)) : Bound w (j+𝟙) n := by
    unfold Bound at *
    rw [stride_next]
    have e := TreeN.add_le_add_right two (TreeN.add_le_add_right (tri*n) (next3 (stride j)))
    change _ ≤ₚ (rad (stride j)+tri+tri*n)+two at e
    rw [TreeN.add_assoc (rad (stride j)),← TreeN.mul_succ] at e
    exact TreeN.le_trans e h

theorem bound_control {w : TreeN} {j : TreeZ} {n : TreeN}
        (h : Bound w j n) : ControlWindow w j n :=
    TreeN.le_trans (TreeN.le_add _ two) h

theorem trail_right (w : TreeN) (j : TreeZ) (n : TreeN) (h : Bound w j n) :
        TrailR w j n := by
    induction n generalizing j with
    | nil => exact True.intro
    | cons d n ih =>
      cases d
      exact ⟨bound_step h,ih _ (bound_prev h)⟩

theorem trail_left (w : TreeN) (j : TreeZ) (n : TreeN) (h : Bound w j n) :
        TrailL w j n := by
    induction n generalizing j with
    | nil => exact True.intro
    | cons d n ih =>
      cases d
      exact ⟨bound_step h,ih _ (bound_next h)⟩

end CNNA.TagWindows
