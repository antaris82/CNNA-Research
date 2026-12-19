import FiringDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.CycleReserve
open JoinedStar MutualRead

local notation "o" => TreeN.zero
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "A" => omegaHaarCompletion_add p
local notation "D" => omegaHaarCompletion_difference p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "Z" => omegaHaarCompletion_zero p
local notation "R" => TreeR QStar

def Additive (P : H → H) := ∀ x y, P (A x y) = A (P x) (P y)
def Visible (P : H → H) := Additive p P ∧ ∀ x, E (P x) ≤ E x
def Step (U : H → H) := Additive p U ∧ ∀ x, E (U x) = E x

theorem anchor (a : OmegaHaarAnchorIndex) : Visible p (omegaHaarCompletion_reminimize p a) :=
    ⟨omegaHaarCompletion_reminimize_add p a,omegaHaarCompletion_reminimize_energy_le p a⟩

theorem difference (P : H → H) (h : Additive p P) (x y : H) :
    P (D x y) = D (P x) (P y) := by
    have hh : A (D x y) y = x := by
        apply omegaHaarCompletion_pair_ext p
        intro u
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
            add_assoc,neg_add_cancel,add_zero]
    have he := h (D x y) y
    rw [hh] at he
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [omegaHaarCompletion_pair_difference_right,he,omegaHaarCompletion_pair_add_right,
        add_assoc,add_neg_cancel,add_zero]

theorem half_le (a b : R) (h : a+a ≤ b+b) : a ≤ b := by
    have ht : (𝟘 : R) ≤ ofQ omegaHalfQ := TreeR.ofQ_le_ofQ omegaHalfQ_nonneg
    have he := TreeR.mul_le_mul_of_nonneg_left ht h
    rw [left_distrib,left_distrib,← right_distrib,← right_distrib,
        MeanResponse.half_sum,one_mul,one_mul] at he
    exact he

theorem duplicate (x : H) : E (A x x) = (E x + E x) + (E x + E x) := by
    have h := omegaHaarCompletion_parallelogram p x x
    rw [(omegaHaarCompletion_difference_zero_iff p x x).mpr rfl,
        ← omegaHaarCompletion_pair_self p Z,omegaHaarCompletion_pair_zero_left,zero_add] at h
    exact h

theorem ledger (U : H → H) (h : Step p U) (x : H) :
    E (A (A x (U (U x))) (D (U x) (U (U (U x))))) +
      E (D (A x (U (U x))) (D (U x) (U (U (U x))))) =
    ((E x + E x) + (E x + E x)) + ((E x + E x) + (E x + E x)) := by
    rw [add_comm,omegaHaarCompletion_parallelogram,← difference p U h.1,h.2,
        add_comm,add_add_add_comm,omegaHaarCompletion_parallelogram,h.2,h.2]

theorem shift (U : H → H) (h : Step p U) (x : H) :
    E (D (A (U (U x)) (U (U (U (U x))))) (D (U (U (U x))) (U (U (U (U (U x))))))) =
      E (D (A x (U (U x))) (D (U x) (U (U (U x))))) := by
    rw [← h.1,← h.1,← difference p U h.1,← difference p U h.1,
        ← difference p U h.1,← difference p U h.1,h.2,h.2]

def Six (P U : H → H) (x c l r : H) :=
    P x = c ∧ P (U x) = l ∧ P (U (U x)) = c ∧ P (U (U (U x))) = r ∧
    P (U (U (U (U x)))) = c ∧ P (U (U (U (U (U x))))) = l

theorem reserve (P U : H → H) (hp : Visible p P) (hu : Step p U)
    (x c l r w : H) (h : Six p P U x c l r) (hw : A (A c c) (D l r) = A w w) :
    E w ≤ E x := by
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
    have ha := hp.2 (A (A x (U (U x))) (D (U x) (U (U (U x)))))
    have hb := hp.2 (D (A (U (U x)) (U (U (U (U x)))))
        (D (U (U (U x))) (U (U (U (U (U x)))))))
    have eq : D (A c c) (D r l) = A (A c c) (D l r) := by
        apply omegaHaarCompletion_pair_ext p
        intro z'
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_add_right p z' (A c c),omegaHaarCompletion_pair_difference_right,
            neg_add,neg_neg,add_comm (-(B z' r))]
    rw [hp.1,hp.1,difference p P hp.1,h0,h1,h2,h3,hw,duplicate] at ha
    rw [difference p P hp.1,hp.1,difference p P hp.1,h2,h4,h3,h5,eq,hw,duplicate,shift p U hu] at hb
    have hh := TreeR.add_le_add ha hb
    rw [ledger p U hu] at hh
    exact half_le _ _ (half_le _ _ (half_le _ _ hh))

theorem offset (c l r : H) :
    A (A c c) (D l r) = A (A c l) (D c r) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right]
    rw [add_add_add_comm]

theorem signed_flip (a : Bool) (x w : H) :
    B w (signed p (!a) x) = -(B w (signed p a x)) := by
    cases a
    · change B w x = -(B w (omegaHaarCompletion_neg p x))
      rw [omegaHaarCompletion_pair_neg_right,neg_neg]
    · exact omegaHaarCompletion_pair_neg_right p _ _

variable (i : Child (r248Arity o))
local notation "X" => prep p i
local notation "r" => Interleave.lost p i
local notation "v" => ReverseRead.lost p i
local notation "z₀" => z p i

theorem upper_cost (a b : Bool) :
    A (A (X a b) (X a b)) (D (X a (!b)) (X (!a) b)) =
    A (A z₀ (A (signed p a r) (signed p a r))) (A z₀ (A (signed p a r) (signed p a r))) := by
    rw [offset]
    apply omegaHaarCompletion_pair_ext p
    intro w
    simp only [prep,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        signed_flip]
    rw [add_add_add_comm (B w z₀),add_add_add_comm (B w (signed p a r)),
        add_neg_cancel,add_zero,neg_add,neg_add,neg_neg,
        add_add_add_comm (B w z₀) _ (-(B w z₀)),add_neg_cancel,zero_add,
        add_add_add_comm (B w (signed p a r)),add_neg_cancel,add_zero,
        add_add_add_comm (B w z₀) (B w (signed p a r) + B w (signed p a r)),add_assoc (B w z₀+B w z₀)]

theorem firings (P U : H → H) (hp : Visible p P) (hu : Step p U) (x : H) (c d : Bool)
    (h : Six p P U x (Firing.state p i c d true true) (Firing.state p i c d true false)
        (Firing.state p i c d false true)) :
    E (A z₀ (A (signed p (!c) r) (signed p (!c) r))) ≤ E x := by
    apply reserve p P U hp hu _ _ _ _ _ h
    cases c <;> cases d <;> exact upper_cost p i _ _

theorem reference (a : Bool) :
    E (A z₀ (A (signed p a r) (signed p a r))) = 𝟙 + ((E r + E r) + (E r + E r)) := by
    have hz : B z₀ (signed p a r) = 𝟘 := by
        cases a
        · rw [show signed p false r = omegaHaarCompletion_neg p r from rfl,
            omegaHaarCompletion_pair_neg_right,Interleave.orthogonal,neg_zero]
        · exact Interleave.orthogonal p i
    have he : E (signed p a r) = E r := by
        cases a
        · exact Interleave.same_energy p r
        · rfl
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right p z₀,
        z_unit,hz,zero_add,add_zero,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_comm p _ z₀,omegaHaarCompletion_pair_add_right,
        hz,zero_add,zero_add,omegaHaarCompletion_pair_self,duplicate,he]

theorem lower_bound (P U : H → H) (hp : Visible p P) (hu : Step p U) (x : H) (c d : Bool)
    (h : Six p P U x (Firing.state p i c d true true) (Firing.state p i c d true false)
        (Firing.state p i c d false true)) :
    𝟙 + ((E r + E r) + (E r + E r)) ≤ E x := by
    have he := firings p i P U hp hu x c d h
    rw [reference] at he
    exact he

end LocalStar.Rootless.CycleReserve
