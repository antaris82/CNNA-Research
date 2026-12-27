import Phase3_0271.D3Frequency
import Phase3_0271.LagLengths

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperELag CNNA.PaperELagCoding
open CNNA.PaperEWaiting CNNA.PaperECarry CNNA.PaperEAngle CNNA.PaperECompletion CNNA.DotActiveDetector

namespace CNNA.PaperEWaiting.PhaseArc

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "num" => (TreeR.natR : TreeN → F)

def rotateCode (j k n : TreeN) := bit (carry (j+(n+n)) (s k))

theorem orbit_arc (j k : TreeN) :
    Arc stride (phaseAt j) (rotateCode j k) (D (s k)) := by
    refine ⟨d_pos k,d_lt k,fun _ => d_range _,phase_shift j,?_⟩
    intro i
    unfold rotateCode phaseAt
    rw [d_add]
    cases carry (j+(i+i)) (s k) with
    | false =>
      rw [bit_zero,add_zero]
      exact Or.inl ⟨rfl,(d_range _).2⟩
    | true =>
      rw [bit_one]
      have w := TreeR.add_le_add_right 𝟙 (d_range (j+(i+i)+s k)).1
      rw [zero_add] at w
      exact Or.inr ⟨rfl,w⟩

theorem orbit_arc_mean (j k : TreeN) : Mean (rotateCode j k) (D (s k)) :=
    (orbit_arc j k).mean aperiodic

theorem dense_lengths {x y : F} (hx : 𝟘 ≤ x) (hxy : x < y) (hy : y < 𝟙) :
    ∃ k : TreeN, x < stride k ∧ stride k < y := aperiodic.dense hx hxy hy

theorem phase_advance_ne (j i k : TreeN) : phaseAt j (s k+i) ≠ phaseAt j i := by
    intro eq
    rcases phase_shift j i k with t|t
    · rw [eq] at t
      have h := add_left_cancel (t.trans (add_zero (phaseAt j i)).symm)
      exact TreeR.lt_irrefl _ (h ▸ aperiodic.pos k)
    · rw [eq] at t
      have h := add_left_cancel t
      exact TreeR.lt_irrefl _ (h ▸ aperiodic.lt k)

private theorem phase_lt_ne (j : TreeN) {i k : TreeN} (h : TreeN.PathLT i k) :
    phaseAt j k ≠ phaseAt j i := by
    obtain ⟨l,hl⟩ := (TreeN.le_iff_exists_add (s i) k).1 (TreeN.succ_le_of_lt h)
    rw [hl,TreeN.succ_add,TreeN.add_comm i l,← TreeN.succ_add]
    exact phase_advance_ne j i l

theorem phase_injective (j : TreeN) {i k : TreeN} (he : phaseAt j i = phaseAt j k) : i = k := by
    rcases TreeN.le_total i k with h|h
    · rcases TreeN.eq_or_lt_of_le h with t|t
      · exact t
      · exact False.elim (phase_lt_ne j t he.symm)
    · rcases TreeN.eq_or_lt_of_le h with t|t
      · exact t.symm
      · exact False.elim (phase_lt_ne j t he)

theorem codes_bdd {f : TreeN → F} {P : TreeN → Prop} (hf : Codes f P) : Bdd f := by
    intro k
    rcases hf k with a|a
    · rw [a.1]; exact ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
    · rw [a.1]; exact ⟨TreeR.le_of_lt TreeR.zero_lt_one,TreeR.le_refl _⟩

private theorem zero_prefix (f : TreeN → F) (n : TreeN)
    (hz : ∀ k, TreeN.PathLT k n → f k = 𝟘) : total f n = 𝟘 := by
    induction n with
    | nil => rfl
    | cons d n ih =>
      cases d
      change total f (s n) = 𝟘
      rw [total_next,ih (fun k hk => hz k (TreeN.lt_of_lt_of_le hk (TreeN.le_succ n))),
        hz n (TreeN.lt_succ_self n),add_zero]

theorem unique_hits_total {f : TreeN → F} {P : TreeN → Prop} (hf : Codes f P)
    (hP : ∀ i j, P i → P j → i = j) (n : TreeN) : total f n ≤ 𝟙 := by
    induction n with
    | nil => exact TreeR.le_of_lt TreeR.zero_lt_one
    | cons d n ih =>
      cases d
      change total f (s n) ≤ 𝟙
      rw [total_next]
      rcases hf n with a|a
      · rwa [a.1,add_zero]
      · have hz : total f n = 𝟘 := zero_prefix f n (fun i hi => by
          rcases hf i with b|b
          · exact b.1
          · have he := hP i n b.2 a.2
            exact False.elim (TreeN.lt_irrefl _ (he ▸ hi)))
        rw [hz,a.1,zero_add]
        exact TreeR.le_refl _

theorem unique_hits_mean {f : TreeN → F} {P : TreeN → Prop} (hf : Codes f P)
    (hP : ∀ i j, P i → P j → i = j) : Mean f 𝟘 := by
    intro e he
    refine ⟨𝟙,fun n => ?_⟩
    rw [mul_zero,neg_zero,add_zero]
    have hn := CNNA.PaperECompletion.num_nonneg n
    have hne : 𝟘 ≤ num n*e := prod_nonneg hn (TreeR.le_of_lt he)
    have h1 : (𝟙:F) ≤ 𝟙+num n*e := by
      have t := TreeR.add_le_add_left (𝟙:F) hne
      rwa [add_zero] at t
    have ht : Tiny (total f n) 𝟙 := by
      refine ⟨?_,unique_hits_total hf hP n⟩
      have q := (total_bounds (codes_bdd hf) n).1
      have h0 := TreeR.neg_le_neg (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar)))
      rw [neg_zero] at h0
      exact TreeR.le_trans h0 q
    exact ht.widen h1

theorem endpoint_mean (j : TreeN) (a : F) {f : TreeN → F}
    (hf : Codes f (fun i => phaseAt j i = a)) : Mean f 𝟘 :=
    unique_hits_mean hf (fun _ _ h g => phase_injective j (h.trans g.symm))

theorem initial_point_mean {f : TreeN → F}
    (hf : Codes f (fun i => i = o)) : Mean f 𝟘 :=
    unique_hits_mean hf (fun _ _ h g => h.trans g.symm)

end CNNA.PaperEWaiting.PhaseArc
