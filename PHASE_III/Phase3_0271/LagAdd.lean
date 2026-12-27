import Phase3_0271.LagCarry
import Phase3_0271.LagArc

/-!
The binary carry determines the full addition law on the actual orbit.
For any bounded realization of the doubling rule, failure of additivity
would give a nonzero bounded discrepancy doubling indefinitely.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperELagCoding CNNA.PaperELag CNNA.PaperEPrototype.ReturnStep
namespace CNNA.PaperECarry

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "num" => (TreeR.natR : TreeN → F)
local notation "two" => ((𝟙 : F)+𝟙)

private theorem cannot_grow (g : TreeN → TreeN → F)
    (bound : ∀ i j, g i j ≤ two)
    (grow : ∀ i j, g i j+g i j=g (i+i) (j+j)) (i j : TreeN) :
    g i j ≤ 𝟘 := by
  apply TreeR.le_of_not_lt
  intro hp
  have large (n : TreeN) : ∃ k l, num (s n)*g i j ≤ g k l := by
    induction n with
    | nil =>
      refine ⟨i,j,?_⟩
      change num TreeN.one*g i j ≤ g i j
      rw [TreeR.natR_one,one_mul]
      exact TreeR.le_refl _
    | cons h n ih =>
      cases h
      obtain ⟨k,l,hle⟩ := ih
      have hh := TreeR.add_le_add_right (g i j) (num_times_nonneg n hp)
      rw [zero_add] at hh
      have h' : g i j ≤ g k l := by
        apply TreeR.le_trans _ hle
        rwa [next_num,right_distrib,one_mul]
      refine ⟨k+k,l+l,?_⟩
      change num (s (s n))*g i j ≤ _
      rw [next_num (s n),right_distrib,one_mul,← grow]
      exact TreeR.add_le_add hle h'
  obtain ⟨n,hn⟩ := absorb hp two
  obtain ⟨k,l,hkl⟩ := large n
  rw [next_num,right_distrib,one_mul] at hkl
  exact TreeR.not_lt_of_le (TreeR.le_trans hkl (TreeR.le_trans (bound k l)
    (hn n (TreeN.le_refl _)))) (above hp)

private theorem drop_common (x y u v t : F) (hx : x+x=u+t) (hy : y+y=v+t) :
    (x + -y)+(x + -y)=u + -v := by
  rw [add_add_add_comm,← neg_add,hx,hy,add_sub_add_right]

private theorem pair_index (i j : TreeN) : (i+i)+(j+j) = (i+j)+(i+j) := by
  rw [TreeN.add_assoc,← TreeN.add_assoc i j j,TreeN.add_comm i j,TreeN.add_assoc j,
    ← TreeN.add_assoc i j,TreeN.add_comm j i]

private theorem bit_range (b : Bool) : 𝟘 ≤ bit b ∧ bit b ≤ 𝟙 := by
  cases b
  · exact ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
  · exact ⟨TreeR.le_of_lt TreeR.zero_lt_one,TreeR.le_refl _⟩

theorem turn_add (D : TreeN → F) (bd : ∀ i, 𝟘 ≤ D i ∧ D i ≤ 𝟙)
    (twice : ∀ i, D i+D i=D (i+i)+bit (carry i i)) (i j : TreeN) :
    D i+D j=D (i+j)+bit (carry i j) := by
  let g := fun k l => D k+D l + -(D (k+l)+bit (carry k l))
  have small (k l : TreeN) : Tiny (g k l) two := by
    have low := TreeR.add_le_add (bd k).1 (bd l).1
    have low' := TreeR.add_le_add (bd (k+l)).1 (bit_range (carry k l)).1
    rw [zero_add] at low low'
    exact band_diff ⟨low,TreeR.add_le_add (bd k).2 (bd l).2⟩
      ⟨low',TreeR.add_le_add (bd (k+l)).2 (bit_range (carry k l)).2⟩
  have grow (k l : TreeN) : g k l+g k l=g (k+k) (l+l) := by
    apply drop_common _ _ _ _ (bit (carry k k)+bit (carry l l))
    · rw [add_add_add_comm,twice,twice,add_add_add_comm (D (k+k))]
    · have h := carry_doubling k l
      rw [add_assoc (bit (carry (k+k) (l+l))),add_comm _ (bit (carry (k+l) (k+l)))] at h
      rw [add_add_add_comm,twice,add_assoc,← h,← add_assoc,← pair_index]
  have low := cannot_grow g (fun k l => (small k l).2) grow i j
  have hi := cannot_grow (fun k l => -g k l) (fun k l => (small k l).negate.2)
    (fun k l => by rw [← neg_add,grow]) i j
  have h := flip hi
  rw [neg_zero,neg_neg] at h
  have hh := TreeR.le_antisymm low h
  unfold g at hh
  have t := congrArg (fun x => x+(D (i+j)+bit (carry i j))) hh
  rwa [restore,zero_add] at t

end CNNA.PaperECarry
