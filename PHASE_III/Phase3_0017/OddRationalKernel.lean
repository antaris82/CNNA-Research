import Phase3_0017.SkewPivot
import Foundation.Algebra
import Foundation.ListSums

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
local notation "S" => LocalStar.sumL

theorem p3q_find_nonzero (I : List TreeN) (f : TreeN → QStar) :
    (∀ i, InL i I → f i = 𝟘) ∨ ∃ i, InL i I ∧ f i ≠ 𝟘 := by
  induction I with
  | nil => exact Or.inl (fun _ h => False.elim h)
  | cons a I ih =>
    cases LocalStar.decEqK (f a) 𝟘 with
    | isTrue h =>
      rcases ih with hz | ⟨i,hi,hn⟩
      · refine Or.inl ?_
        intro j hj
        rcases hj with hj | hj
        · rw [hj]; exact h
        · exact hz j hj
      · exact Or.inr ⟨i,Or.inr hi,hn⟩
    | isFalse h => exact Or.inr ⟨a,Or.inl rfl,h⟩

theorem p3q_extract_one (I : List TreeN) (b : TreeN) (hI : NodupL I) (hb : InL b I) :
    ∃ R : List TreeN, NodupL R ∧ (¬ InL b R) ∧
      (∀ i, InL i I ↔ InL i (b::R)) ∧ countL I = TreeN.succ (countL R) := by
  induction I with
  | nil => exact False.elim hb
  | cons a I ih =>
    by_cases h : a = b
    · subst a
      exact ⟨I,hI.2,hI.1,fun _ => Iff.rfl,rfl⟩
    · obtain ⟨R,hR,hn,hm,hc⟩ := ih hI.2 (hb.resolve_left (fun e => h e.symm))
      refine ⟨a::R,⟨?_,hR⟩,?_,?_,?_⟩
      · intro hh
        exact hI.1 ((hm a).2 (Or.inr hh))
      · intro hh
        rcases hh with hh | hh
        · exact h hh.symm
        · exact hn hh
      · intro i
        constructor
        · intro hi
          rcases hi with hi | hi
          · exact Or.inr (Or.inl hi)
          · rcases (hm i).1 hi with hi | hi
            · exact Or.inl hi
            · exact Or.inr (Or.inr hi)
        · intro hi
          rcases hi with hi | hi | hi
          · exact Or.inr ((hm i).2 (Or.inl hi))
          · exact Or.inl hi
          · exact Or.inr ((hm i).2 (Or.inr hi))
      · change TreeN.succ (countL I) = TreeN.succ (TreeN.succ (countL R))
        rw [hc]

def p3qRationalKernel (I : List TreeN) (B : TreeN → TreeN → QStar) : Prop :=
  ∃ v : TreeN → QStar, (∃ i, InL i I ∧ v i ≠ 𝟘) ∧ ∀ i, InL i I → S I (fun j => B i j*v j) = 𝟘

theorem p3q_zero_row_kernel (a : TreeN) (I : List TreeN) (B : TreeN → TreeN → QStar)
    (ha : ¬ InL a I) (hs : ∀ i j, B i j = -B j i) (hz : ∀ i, InL i (a::I) → B a i = 𝟘) :
    p3qRationalKernel (a::I) B := by
  let v : TreeN → QStar := fun i => if i = a then 𝟙 else 𝟘
  have hva : v a = 𝟙 := by unfold v; rw [ite_eq_left rfl]
  refine ⟨v,⟨a,Or.inl rfl,fun h => one_ne_zero' (hva.symm.trans h)⟩,?_⟩
  intro i hi
  have hia : B i a = 𝟘 := by rw [hs i a,hz i hi,neg_zero]
  change B i a*v a + S I (fun j => B i j*v j) = 𝟘
  have hv : S I (fun j => B i j*v j) = 𝟘 := by
    apply LocalStar.sumL_eq_zero
    intro j hj
    have hn : j ≠ a := fun e => ha (e ▸ hj)
    unfold v
    rw [ite_eq_right hn,mul_zero]
  rw [hia,zero_mul,hv,add_zero]

theorem p3q_odd_rational_kernel (n : TreeN) (I : List TreeN) (B : TreeN → TreeN → QStar)
    (hcount : countL I = TreeN.succ (p3gTwice n)) (hI : NodupL I)
    (hs : ∀ i j, B i j = -B j i) (hz : ∀ i, B i i = 𝟘) : p3qRationalKernel I B := by
  induction n generalizing I B with
  | nil =>
    cases I with
    | nil => exact False.elim (TreeN.succ_ne_zero _ hcount.symm)
    | cons a I =>
      have hc : countL I = TreeN.zero := TreeN.succ_injective hcount
      cases I with
      | nil => exact p3q_zero_row_kernel a [] B hI.1 hs (fun i hi => by
          rcases hi with hi | hi
          · rw [hi]; exact hz a
          · exact False.elim hi)
      | cons j I => exact False.elim (TreeN.succ_ne_zero _ hc)
  | cons u n ih =>
    cases u
    cases I with
    | nil => exact False.elim (TreeN.succ_ne_zero _ hcount.symm)
    | cons a I =>
      have hca : countL I = TreeN.succ (TreeN.succ (p3gTwice n)) := TreeN.succ_injective hcount
      rcases p3q_find_nonzero I (B a) with hzero | ⟨b,hb,hp⟩
      · apply p3q_zero_row_kernel a I B hI.1 hs
        intro i hi
        rcases hi with hi | hi
        · rw [hi]; exact hz a
        · exact hzero i hi
      · obtain ⟨R,hR,hbr,hm,hc⟩ := p3q_extract_one I b hI.2 hb
        have hab : b ≠ a := fun h => hI.1 (h ▸ hb)
        have har : ¬ InL a R := fun h => hI.1 ((hm a).2 (Or.inr h))
        have hRcount : countL R = TreeN.succ (p3gTwice n) := TreeN.succ_injective (hc.symm.trans hca)
        obtain ⟨v,⟨j,hj,hvj⟩,hv⟩ := ih R (p3qSchur B a b) hRcount hR
          (p3q_schur_skew B hs a b) (p3q_schur_diagonal B hs a b)
        have hmem : ∀ i, InL i (a::I) ↔ InL i (a::b::R) := by
          intro i
          change (i = a ∨ InL i I) ↔ (i = a ∨ InL i (b::R))
          rw [hm i]
        have hnew : NodupL (a::b::R) := ⟨fun h => hI.1 ((hm a).2 h),⟨hbr,hR⟩⟩
        let w := p3qLift B a b R v
        refine ⟨w,⟨j,(hmem j).2 (Or.inr (Or.inr hj)),?_⟩,?_⟩
        · change p3qLift B a b R v j ≠ 𝟘
          rw [p3q_lift_rest B a b R v j (fun e => har (e ▸ hj)) (fun e => hbr (e ▸ hj))]
          exact hvj
        · intro i hi
          rw [LocalStar.sumL_perm hI hnew hmem]
          exact p3q_lift_kernel B a b R v hp hs hz hab har hbr hv i ((hmem i).1 hi)

theorem p3q_prefix_count (n : TreeN) : countL (p3gPrefix n) = n := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change TreeN.succ (countL (p3gPrefix n)) = TreeN.succ n
    rw [ih]

theorem p3q_odd_prefix_rational_kernel (n : TreeN) (B : TreeN → TreeN → QStar)
    (hs : ∀ i j, B i j = -B j i) (hz : ∀ i, B i i = 𝟘) :
    p3qRationalKernel (p3gPrefix (TreeN.succ (p3gTwice n))) B :=
  p3q_odd_rational_kernel n _ B (p3q_prefix_count _) (p3g_prefix_nodup _) hs hz

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3q_find_nonzero
#print axioms LocalStar.Rootless.p3q_extract_one
#print axioms LocalStar.Rootless.p3qRationalKernel
#print axioms LocalStar.Rootless.p3q_zero_row_kernel
#print axioms LocalStar.Rootless.p3q_odd_rational_kernel
#print axioms LocalStar.Rootless.p3q_prefix_count
#print axioms LocalStar.Rootless.p3q_odd_prefix_rational_kernel
