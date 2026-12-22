import ProductStep

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ProductPorts CNNA.ReflectedRouting CNNA.TreeCellCoordinates
namespace CNNA.ProductGrid

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Z" => TreeZ.ofN
local infix:50 " ≤ₚ " => TreeN.PathLE

def leftOffset (b : Bool) (n : TreeN) : TreeZ :=
    if b then Z n else Z (s n)

def rightOffset (n : TreeN) : TreeZ := Z (s n)

def physical (c : Cell) : TreeZ × TreeZ :=
    (c.center+ -(leftOffset c.parity c.depth),c.center+rightOffset c.depth)

theorem leftOffset_next (b : Bool) (n : TreeN) : leftOffset b (s n)=leftOffset b n+𝟙 := by
    cases b
    · change Z (s (s n))=Z (s n)+𝟙
      rw [← TreeZ.ofN_one,← TreeZ.ofN_add,TreeN.add_one]
    · change Z (s n)=Z n+𝟙
      rw [← TreeZ.ofN_one,← TreeZ.ofN_add,TreeN.add_one]

theorem rightOffset_next (n : TreeN) : rightOffset (s n)=rightOffset n+𝟙 := by
    unfold rightOffset
    rw [← TreeZ.ofN_one,← TreeZ.ofN_add,TreeN.add_one]

theorem rr_moves (b : Bool) (c : TreeZ) (n : TreeN) :
        physical (route ⟨⟨b,c,n⟩,false,false⟩).cell =
        ((physical ⟨b,c,n⟩).1+𝟙,(physical ⟨b,c,n⟩).2+𝟙) := by
    apply Prod.ext
    · change (c+𝟙)+ -(leftOffset b n)=(c+ -(leftOffset b n))+𝟙
      rw [add_assoc,add_comm 𝟙,← add_assoc]
    · change (c+𝟙)+rightOffset n=(c+rightOffset n)+𝟙
      rw [add_assoc,add_comm 𝟙,← add_assoc]

theorem ll_moves (b : Bool) (c : TreeZ) (n : TreeN) :
        physical (route ⟨⟨b,c,n⟩,true,true⟩).cell =
        ((physical ⟨b,c,n⟩).1+ -𝟙,(physical ⟨b,c,n⟩).2+ -𝟙) := by
    apply Prod.ext
    · change (c+ -𝟙)+ -(leftOffset b n)=(c+ -(leftOffset b n))+ -𝟙
      rw [add_assoc,add_comm (-𝟙),← add_assoc]
    · change (c+ -𝟙)+rightOffset n=(c+rightOffset n)+ -𝟙
      rw [add_assoc,add_comm (-𝟙),← add_assoc]

theorem lr_moves (b : Bool) (c : TreeZ) (n : TreeN) :
        physical (route ⟨⟨b,c,n⟩,true,false⟩).cell =
        ((physical ⟨b,c,n⟩).1+ -𝟙,(physical ⟨b,c,n⟩).2+𝟙) := by
    apply Prod.ext
    · change c+ -(leftOffset b (s n))=(c+ -(leftOffset b n))+ -𝟙
      rw [leftOffset_next,neg_add,add_assoc]
    · change c+rightOffset (s n)=(c+rightOffset n)+𝟙
      rw [rightOffset_next,add_assoc]

theorem rl_moves (b : Bool) (c : TreeZ) (n : TreeN) :
        physical (route ⟨⟨b,c,s n⟩,false,true⟩).cell =
        ((physical ⟨b,c,s n⟩).1+𝟙,(physical ⟨b,c,s n⟩).2+ -𝟙) := by
    apply Prod.ext
    · change c+ -(leftOffset b n)=(c+ -(leftOffset b (s n)))+𝟙
      rw [leftOffset_next,neg_add,← add_assoc,add_assoc (c+ -(leftOffset b n)),neg_add_cancel,add_zero]
    · change c+rightOffset n=(c+rightOffset (s n))+ -𝟙
      rw [rightOffset_next,← add_assoc,add_assoc (c+rightOffset n),add_neg_cancel,add_zero]

theorem boundary_even (c : TreeZ) :
        physical ⟨false,c,o⟩=(c+ -𝟙,c+𝟙) := rfl

theorem boundary_odd (c : TreeZ) :
        physical ⟨true,c,o⟩=(c,c+𝟙) := by
    change (c+ -(Z o),c+Z (s o))=_
    rw [TreeZ.ofN_zero,neg_zero,add_zero]
    rfl

theorem center_radius (a : Port) :
        TreeZ.absN (route a).cell.center ≤ₚ s (TreeZ.absN a.cell.center) := by
    rcases a with ⟨⟨b,c,n⟩,u,v⟩
    cases u <;> cases v
    · exact radius_next c
    · cases n <;> exact TreeN.le_succ _
    · exact TreeN.le_succ _
    · exact radius_prev c

theorem depth_radius (a : Port) : (route a).cell.depth ≤ₚ s a.cell.depth := by
    rcases a with ⟨⟨b,c,n⟩,u,v⟩
    cases u <;> cases v
    · exact TreeN.le_succ _
    · cases n with
      | nil => exact TreeN.le_succ _
      | cons z n =>
        cases z
        exact TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)
    · exact TreeN.le_refl _
    · exact TreeN.le_succ _

end CNNA.ProductGrid
