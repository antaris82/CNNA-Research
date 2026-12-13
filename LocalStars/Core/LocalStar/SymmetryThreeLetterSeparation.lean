module

public import LocalStar.ProvenanceFixedLetters
public import TreeAnalysis.RayEncodingSymmetry
public import LocalStar.ComplexObstruction

@[expose] public section



namespace LocalStar
namespace SymSep

open TreeR

def swap01 : Child three → Child three := fun i => if i = t3a then t3b else if i = t3b then t3a else i

theorem swap01_involutive (a : Child three) : swap01 (swap01 a) = a := by
  rcases three_cases a with h | h | h <;> rw [h] <;> rfl

theorem swap01_injective : Function.Injective swap01 := by
  intro a b h
  have e := congrArg swap01 h
  rw [swap01_involutive, swap01_involutive] at e
  exact e

theorem swap01_fixed_only_two (a : Child three) (h : swap01 a = a) : a = t3c := by
  rcases three_cases a with e | e | e
  · rw [e] at h
    exact False.elim ((show swap01 t3a ≠ t3a by decide) h)
  · rw [e] at h
    exact False.elim ((show swap01 t3b ≠ t3b by decide) h)
  · exact e

theorem swap01_trivial_on_rationals (t : TriplePath (Child three)) :
    TreeQ.mk (NumPre.mapA swap01 swap01_injective t) = TreeQ.mk t :=
  Prov.mk_mapA_self swap01 swap01_injective t

@[instance_reducible] def posTwo : TwoLetters (Child three) := ⟨t3a, t3c, by decide⟩
@[instance_reducible] def posZero : TwoLetters (Child three) := ⟨t3b, t3a, by decide⟩

theorem swap01_encode_posTwo_invariant {K : Type} [TOField K] (r : Ray (Child three)) :
    @Ray.encode (Child three) K _ posTwo _ (fun n => swap01 (r n)) = @Ray.encode (Child three) K _ posTwo _ r :=
  (Ray.r200Encode_rename_iff (K := K) posTwo swap01 swap01_injective).mpr (by decide) r

theorem swap01_encode_posZero_not_invariant {K : Type} [TOField K] :
    ¬ ∀ r : Ray (Child three),
      @Ray.encode (Child three) K _ posZero _ (fun n => swap01 (r n)) = @Ray.encode (Child three) K _ posZero _ r := by
  intro h
  have := (Ray.r200Encode_rename_iff (K := K) posZero swap01 swap01_injective).mp h
  exact absurd this (by decide)

theorem swap01_no_equivariant_section :
    ¬ ∃ s : TreeQ (Child three) → TriplePath (Child three),
      (∀ x, TreeQ.mk (s x) = x) ∧ ∀ x, s x = NumPre.mapA swap01 swap01_injective (s x) := by
  letI : TwoLetters (Child three) := posTwo
  rw [Prov.r195Equivariant_section_iff_fixed_pair swap01 swap01_injective]
  rintro ⟨a, b, hab, ha, hb⟩
  exact hab ((swap01_fixed_only_two a ha).trans (swap01_fixed_only_two b hb).symm)

end SymSep
end LocalStar

end
