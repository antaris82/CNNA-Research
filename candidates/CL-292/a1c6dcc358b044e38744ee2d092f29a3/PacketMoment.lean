import TreeAnalysis.RealOrderApartness
import TreeAnalysis.RationalOrder

open CSR CRing TField TOField
namespace CNNA.PacketMoment
local notation "F" => TreeR QStar

structure Cell where
    position : F
    right : F
    left : F

def mass : List Cell → F
    | [] => 𝟘
    | x::xs => (x.right+x.left)+mass xs

def current : List Cell → F
    | [] => 𝟘
    | x::xs => (x.right+ -x.left)+current xs

def firstMoment : List Cell → F
    | [] => 𝟘
    | x::xs => x.position*(x.right+x.left)+firstMoment xs

def shiftedMoment : List Cell → F
    | [] => 𝟘
    | x::xs => ((x.position+𝟙)*x.right+(x.position+ -𝟙)*x.left)+shiftedMoment xs

theorem shift_moment (xs : List Cell) : shiftedMoment xs = firstMoment xs+current xs := by
    induction xs with
    | nil => exact (zero_add _).symm
    | cons x xs ih =>
      rw [shiftedMoment,firstMoment,current,ih,right_distrib,right_distrib,one_mul,neg_mul,one_mul,left_distrib]
      simp only [add_assoc,add_comm,add_left_comm]

def mixed (rotate : Cell → F × F) (x : Cell) : Cell :=
    ⟨x.position,(rotate x).1,(rotate x).2⟩

theorem mix_moment (rotate : Cell → F × F)
        (hr : ∀ x, (rotate x).1+(rotate x).2=x.right+x.left)
        (xs : List Cell) :
        firstMoment (xs.map (mixed rotate)) = firstMoment xs ∧
        mass (xs.map (mixed rotate)) = mass xs := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨h₁,h₂⟩ := ih
      rw [List.map_cons,firstMoment,firstMoment,mass,mass,h₁,h₂,mixed,hr]
      exact ⟨rfl,rfl⟩

theorem mix_shift_moment (rotate : Cell → F × F)
        (hr : ∀ x, (rotate x).1+(rotate x).2=x.right+x.left)
        (xs : List Cell) :
        shiftedMoment (xs.map (mixed rotate)) = firstMoment xs+current (xs.map (mixed rotate)) := by
    rw [shift_moment,(mix_moment rotate hr xs).1]

def weighted (w v : Cell → F) : List Cell → F
    | [] => 𝟘
    | x::xs => w x*v x + weighted w v xs

theorem weighted_le (w v : Cell → F) (b : F) (xs : List Cell)
        (hw : ∀ x, x ∈ xs → 𝟘 ≤ w x) (hv : ∀ x, x ∈ xs → v x ≤ b) :
        weighted w v xs ≤ weighted w (fun _ => b) xs := by
    induction xs with
    | nil => exact TreeR.le_refl _
    | cons x xs ih =>
      rw [weighted,weighted]
      exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left
          (hw x List.mem_cons_self) (hv x List.mem_cons_self))
          (ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
              (fun y hy => hv y (List.mem_cons_of_mem _ hy)))

end CNNA.PacketMoment
