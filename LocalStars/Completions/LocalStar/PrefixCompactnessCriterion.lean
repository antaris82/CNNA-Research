module

public import LocalStar.PrefixUniformCompletion

@[expose] public section

open TreeN ListOps Word Ray

namespace RayUniform

variable {α : Type}

theorem r203Compact_finite_alphabet
    (h : (prefixTopology α).Compact (fun _ => True)) :
    ∃ L : List α, ∀ a, InL a L := by
  obtain ⟨L, hL⟩ := h α (fun a => Cyl [a]) (fun a => cyl_open [a])
    (fun r _ => ⟨r TreeN.zero, by rfl⟩)
  refine ⟨L, fun a => ?_⟩
  obtain ⟨i, hi, he⟩ := hL (const a) True.intro
  change [a] = [i] at he
  have e : a = i := by injection he
  rw [e]
  exact hi

theorem r203Compact_iff_finite_fan :
    (prefixTopology α).Compact (fun _ => True) ↔
      (∃ L : List α, ∀ a, InL a L) ∧ FanPrinciple α := by
  constructor
  · intro h
    exact ⟨r203Compact_finite_alphabet h, fan_of_compact h⟩
  · rintro ⟨⟨L, hL⟩, hf⟩
    cases L with
    | nil =>
      intro ι F hF hc
      exact ⟨[], fun r _ => (hL (r TreeN.zero)).elim⟩
    | cons a L => exact compact_of_fan (a :: L) hL a hf

theorem r203Fan_bounded (hf : FanPrinciple α) (f : α → TreeN) :
    ∃ N : TreeN, ∀ a, PathLT (f a) N := by
  let B : Word α → Prop := fun w => ∀ r, Cyl w r → PathLT (f (r TreeN.zero)) (depth w)
  have hB : ∀ r : Ray α, ∃ n, B (prefixAt r n) := by
    intro r
    refine ⟨succ (f (r TreeN.zero)), fun s hs => ?_⟩
    have e := pointwise_of_agree (agree_of_cyl_prefixAt hs) TreeN.zero (zero_lt_succ _)
    rw [e, depth_prefixAt]
    exact lt_succ_self _
  obtain ⟨N, hN⟩ := hf B hB
  refine ⟨N, fun a => ?_⟩
  obtain ⟨n, hn, hb⟩ := hN (const a)
  have hd := hb (const a) (cyl_prefixAt (const a) n)
  rw [depth_prefixAt] at hd
  exact lt_of_lt_of_le hd hn

theorem r203Omega_not_fan : ¬ FanPrinciple TreeN := by
  intro h
  obtain ⟨N, hN⟩ := r203Fan_bounded h (fun a => a)
  exact lt_irrefl N (hN N)

end RayUniform
end
