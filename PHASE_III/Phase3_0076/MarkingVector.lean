import Phase3_0075.AncestorMarking
import LocalStar.BarycentricRealFlow

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "N" => p3boMarkedNormal p
local notation "C" => r164EdgeCoord p
local notation "U" => r163EdgeUnit p
local notation "sc" => omegaHaarCompletion_scale p
local notation "df" => omegaHaarCompletion_difference p
local notation "ad" => omegaHaarCompletion_add p

def p3bzOmit (d : TreeN) (cs : List TreeN) : List TreeN :=
  filterL (fun x => !(decide (x = d))) cs

theorem p3bz_omit_mem (d x : TreeN) (cs : List TreeN) : InL x (p3bzOmit d cs) ↔ InL x cs ∧ x ≠ d := by
  unfold p3bzOmit
  rw [inL_filterL_iff]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro he
    have hb := h.2
    rw [he,decide_eq_true rfl] at hb
    exact (nomatch hb)
  · intro h
    exact ⟨h.1,by rw [decide_eq_false h.2]; rfl⟩

private theorem omit_reinsert (d : TreeN) (cs : List TreeN) (hn : NodupL cs) (hd : InL d cs) :
    NodupL (d::p3bzOmit d cs) ∧ (∀ x, InL x (d::p3bzOmit d cs) ↔ InL x cs) := by
  refine ⟨⟨fun h => ((p3bz_omit_mem d d cs).mp h).2 rfl,nodup_filterL _ hn⟩,?_⟩
  intro x
  constructor
  · intro h
    cases h with
    | inl he => exact he.symm ▸ hd
    | inr ht => exact ((p3bz_omit_mem d x cs).mp ht).1
  · intro h
    by_cases he : x = d
    · exact Or.inl he
    · exact Or.inr ((p3bz_omit_mem d x cs).mpr ⟨h,he⟩)

theorem p3bz_omit_count (d : TreeN) (cs : List TreeN) (hn : NodupL cs) (hd : InL d cs) :
    countL (d::p3bzOmit d cs) = countL cs := by
  have h := omit_reinsert d cs hn hd
  have he := SComplex.sumRL_perm h.1 hn h.2 (fun _ => (𝟙 : TreeR QStar))
  rw [r164RealSumOnes,r164RealSumOnes] at he
  exact natCast_injective (K := QStar) (TreeR.ofQ_injective he)

def p3bzLocalFit (v : OmegaNode TreeN.zero) (c : TreeN) (cs : List TreeN) : H :=
  ad (N v cs) (p3bFiniteLinearSum p cs
    (fun d => df (N v (c::p3bzOmit d cs)) (N v (d::p3bzOmit d cs))) (fun _ => 𝟙))

theorem p3bz_local_fit_vector (v : OmegaNode TreeN.zero) (c : TreeN) (cs : List TreeN) :
    p3bzLocalFit p v c cs = df (sc (TreeR.ofQ (natCast (countL cs))) (U (v,c)))
      (U (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)) := by
  apply omegaHaarCompletion_pair_ext p
  intro X
  unfold p3bzLocalFit
  rw [omegaHaarCompletion_pair_add_right,p3bx_marked_pair_formula,p3b_finite_linear_sum_pair,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  change -C X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) +
    SComplex.sumRL (omegaMarkedStarEdges v cs) (C X) +
    SComplex.sumRL cs (fun d => 𝟙 * E X (df (N v (c::p3bzOmit d cs)) (N v (d::p3bzOmit d cs)))) =
    TreeR.ofQ (natCast (countL cs)) * C X (v,c) + -C X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)
  rw [SComplex.sumRL_congr (g := fun d => C X (v,c) + -C X (v,d)) cs (fun d _ => by rw [one_mul,p3by_marked_swap_pair]),SComplex.sumRL_add,SComplex.sumRL_neg]
  unfold omegaMarkedStarEdges
  rw [SComplex.sumRL_mapL]
  have he : SComplex.sumRL cs (fun _ => C X (v,c)) = TreeR.ofQ (natCast (countL cs)) * C X (v,c) := by
    rw [SComplex.sumRL_congr (g := fun _ => C X (v,c) * 𝟙) cs (fun _ _ => (mul_one _).symm),
      SComplex.sumRL_mul_left,r164RealSumOnes,mul_comm]
  rw [he,add_add_add_comm,add_neg_cancel,add_zero,add_comm]

inductive P3bzMarkSpan (q : TreeN) (allowed : OmegaNode TreeN.zero → List TreeN → Prop) : H → Prop where
  | zero : P3bzMarkSpan q allowed (omegaHaarCompletion_zero p)
  | normal (v : OmegaNode TreeN.zero) (cs : List TreeN) (hn : NodupL cs) (hc : countL cs = q)
      (ha : allowed v cs) : P3bzMarkSpan q allowed (N v cs)
  | add {A B : H} : P3bzMarkSpan q allowed A → P3bzMarkSpan q allowed B → P3bzMarkSpan q allowed (ad A B)
  | scale (s : TreeR QStar) {A : H} : P3bzMarkSpan q allowed A → P3bzMarkSpan q allowed (sc s A)
  | difference {A B : H} : P3bzMarkSpan q allowed A → P3bzMarkSpan q allowed B → P3bzMarkSpan q allowed (df A B)

theorem p3bz_mark_span_sum {ι : Type} (q : TreeN) (allowed : OmegaNode TreeN.zero → List TreeN → Prop)
    (L : List ι) (W : ι → H) (a : ι → TreeR QStar)
    (h : ∀ i, InL i L → P3bzMarkSpan p q allowed (W i)) : P3bzMarkSpan p q allowed (p3bFiniteLinearSum p L W a) := by
  induction L with
  | nil => exact P3bzMarkSpan.zero
  | cons i L ih =>
    exact P3bzMarkSpan.add (P3bzMarkSpan.scale (a i) (h i (Or.inl rfl))) (ih (fun j hj => h j (Or.inr hj)))

theorem p3bz_local_fit_span (q : TreeN) (allowed : OmegaNode TreeN.zero → List TreeN → Prop)
    (v : OmegaNode TreeN.zero) (c : TreeN) (cs : List TreeN) (hn : NodupL cs) (hc : ¬ InL c cs) (hq : countL cs = q)
    (ha : ∀ D, NodupL D → countL D = q → (∀ d, InL d D → InL d (c::cs)) → allowed v D) :
    P3bzMarkSpan p q allowed (p3bzLocalFit p v c cs) := by
  unfold p3bzLocalFit
  apply P3bzMarkSpan.add
  · exact P3bzMarkSpan.normal v cs hn hq (ha cs hn hq (fun d hd => Or.inr hd))
  · apply p3bz_mark_span_sum
    intro d hd
    have hD := omit_reinsert d cs hn hd
    have hqD := (p3bz_omit_count d cs hn hd).trans hq
    have hcD : NodupL (c::p3bzOmit d cs) := ⟨fun h => hc ((p3bz_omit_mem d c cs).mp h).1,hD.1.2⟩
    have hcount : countL (c::p3bzOmit d cs) = q := hqD
    apply P3bzMarkSpan.difference
    · refine P3bzMarkSpan.normal v _ hcD hcount (ha _ hcD hcount ?_)
      intro x hx
      cases hx with
      | inl he => exact Or.inl he
      | inr ht => exact Or.inr ((p3bz_omit_mem d x cs).mp ht).1
    · exact P3bzMarkSpan.normal v _ hD.1 hqD (ha _ hD.1 hqD (fun x hx => Or.inr ((hD.2 x).mp hx)))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bzOmit
#print axioms LocalStar.Rootless.p3bz_omit_mem
#print axioms LocalStar.Rootless.p3bz_omit_count
#print axioms LocalStar.Rootless.p3bzLocalFit
#print axioms LocalStar.Rootless.p3bz_local_fit_vector
#print axioms LocalStar.Rootless.P3bzMarkSpan
#print axioms LocalStar.Rootless.p3bz_mark_span_sum
#print axioms LocalStar.Rootless.p3bz_local_fit_span
