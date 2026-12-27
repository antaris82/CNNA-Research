import Phase3_0229.CL227Interleave

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open LocalStar.Rootless.StarResonance LocalStar.Rootless.Interleave

namespace CNNA.StarTriangle

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "F" => TreeR QStar
variable (p : OmegaNode o) (i : Child (r248Arity o))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "J" => childMirror p o k
local notation "R" => lost p i
local notation "L" => reading p i
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

theorem mirror_twice (x : H) : J (J x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [← child_self,child_orthogonal]

theorem reverse (x : H) : U (J (U x)) = J x := by
    let r := omegaHaarCompletion_reflection p (r249Base p o)
    change r (J (J (r (J x)))) = J x
    rw [mirror_twice]
    exact omegaHaarCompletion_reflection_involution p _ _

theorem mirror_lost : J R = G R := by
    have h : StarCompression.star p o k R = Z := hidden p i
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [child_read,h,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
        omegaHaarCompletion_pair_neg_right]

theorem cycle : U (U (U R)) = R := fixed_first p i

theorem mirror_two : J (U (U R)) = G (U R) := by
    have h := reverse p (U (U R))
    rw [cycle,mirror_lost,turn_neg0] at h
    exact h.symm

theorem mirror_one : J (U R) = G (U (U R)) := by
    have h := reverse p (U R)
    rw [mirror_two,turn_neg0] at h
    exact h.symm

theorem mirror_diff (x y : H) (h g : H) (hx : J x = G h) (hy : J y = G g) :
    J (D x y) = D g h := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [← child_self,omegaHaarCompletion_pair_difference_right,child_self,child_self,
        hx,hy,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
        neg_neg,add_comm,omegaHaarCompletion_pair_difference_right]

def a := D (U R) (U (U R))
def b := D (U (U R)) R
def c := D R (U R)
local notation "X" => a p i
local notation "Y" => b p i
local notation "T" => c p i

theorem rotate : U X = Y ∧ U Y = T ∧ U T = X := by
    have hd (x y : H) : U (D x y) = D (U x) (U y) := turn_difference p o k x y
    unfold a b c
    rw [hd,hd,hd,cycle]
    exact ⟨rfl,rfl,rfl⟩

theorem reflect : J X = X ∧ J Y = T ∧ J T = Y :=
    ⟨mirror_diff p _ _ _ _ (mirror_one p i) (mirror_two p i),
     mirror_diff p _ _ _ _ (mirror_two p i) (mirror_lost p i),
     mirror_diff p _ _ _ _ (mirror_lost p i) (mirror_one p i)⟩

theorem mirror_shared (x : H) : D1 p i (J x) = D1 p i x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    have h := shared_fixed p i (D1 p i w) (omegaHaarCompletion_reminimize_idem p _ _)
    change StarCompression.star p o k _ = _ at h
    have hw : B (D1 p i w) (J x) = B (D1 p i w) x := by
        rw [child_read,← StarCompression.star_pair,h,omegaRealTwo_mul_eq_add,
            add_assoc,add_neg_cancel,add_zero]
    exact (omegaHaarCompletion_reminimize_selfAdjoint p _ _ _).symm.trans
        (hw.trans (omegaHaarCompletion_reminimize_selfAdjoint p _ _ _))

theorem reads : L R = 𝟘 ∧ L (U R) = out ∧ L (U (U R)) = -out := by
    refine ⟨?_,released p i,?_⟩
    · rw [reading,hidden_shared,omegaHaarCompletion_pair_zero_right]
    · have h : L (J (U (U R))) = L (U (U R)) := by rw [reading,mirror_shared]; rfl
      rw [mirror_two,read_neg,released] at h
      exact h.symm

theorem contrasts : L X = out + out ∧ L Y = -out ∧ L T = -out := by
    have hd (x y : H) : L (D x y) = L x + -L y := by
        unfold reading D1
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_pair_difference_right]
    obtain ⟨h,g,j⟩ := reads p i
    rw [a,b,c,hd,hd,hd,h,g,j,neg_neg,neg_zero,add_zero,zero_add]
    exact ⟨rfl,rfl,rfl⟩

theorem split_read : out + out ≠ -out := by
    have ht := TreeR.ofQ_lt_ofQ r241C_two_pos
    rw [ofQ_zero,ofQ_add,ofQ_one] at ht
    have he := TreeR.ofQ_lt_ofQ (r249C_energy_pos o k (TreeN.zero_lt_succ _))
    have hu := TreeR.ofQ_lt_ofQ (TOField.lt_trans signal_positive
        (TOField.lt_add_of_pos_right (x := signal) signal_positive))
    rw [ofQ_zero] at he hu
    have hp : (𝟘 : F) < -out := by
        rw [out,neg_neg]
        exact TreeR.mul_pos ht (TreeR.mul_pos he hu)
    have hn := TreeR.add_lt_add_right out hp
    rw [zero_add,neg_add_cancel] at hn
    have hh := TreeR.add_lt_add_right out hn
    rw [zero_add] at hh
    intro e
    rw [e] at hh
    exact TreeR.lt_irrefl _ (TreeR.lt_trans hp (TreeR.lt_trans hh hn))

theorem distinct_axes : X ≠ Y ∧ X ≠ T ∧ Y ≠ T := by
    obtain ⟨h,g,j⟩ := contrasts p i
    have h₁ : X ≠ Y := fun e => split_read (h.symm.trans ((congrArg L e).trans g))
    have h₂ : X ≠ T := fun e => split_read (h.symm.trans ((congrArg L e).trans j))
    refine ⟨h₁,h₂,fun e => h₂ ?_⟩
    rw [← (rotate p i).2.2,← e,(rotate p i).2.1,e]

theorem order_visible : L (U (J Y)) ≠ L (J (U Y)) := by
    obtain ⟨_,h₂,h₃⟩ := rotate p i
    obtain ⟨_,g₂,g₃⟩ := reflect p i
    rw [g₂,h₃,h₂,g₃,(contrasts p i).1,(contrasts p i).2.1]
    exact split_read

end CNNA.StarTriangle
