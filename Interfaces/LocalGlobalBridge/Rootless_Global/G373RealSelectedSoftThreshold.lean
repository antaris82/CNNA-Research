import Rootless_Global.G371SelectedSoftThreshold
import Rootless_Global.G0j47StrongEnergyLimitUniqueness
import LocalStar.ScalarStrength

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaRealClip (δ : QStar) (hδ : 𝟘 ≤ δ) : TreeR QStar → TreeR QStar :=
  Scalar.clampR (omegaClipInterval δ hδ)

theorem omegaRationalClip_error_of_near (δ x e : QStar) (he : 𝟘 ≤ e)
    (hl : -δ ≤ x + e) (hu : x ≤ δ + e) :
    abs (omegaRationalClip δ x + -x) ≤ e := by
  unfold omegaRationalClip
  cases TOField.le_or_lt x (-δ) with
  | inl h =>
    rw [Scalar.clampQ_of_le h, abs_of_zero_le (sub_nonneg_of_le h)]
    exact sub_le_of_le_add (by rw [add_comm]; exact hl)
  | inr h =>
    cases TOField.le_or_lt δ x with
    | inl h' =>
      rw [Scalar.clampQ_of_ge h h', abs_sub_comm, abs_of_zero_le (sub_nonneg_of_le h')]
      exact sub_le_of_le_add (by rw [add_comm]; exact hu)
    | inr h' => rw [Scalar.clampQ_of_mid h h', add_neg_cancel, abs_zero]; exact he

theorem omegaRealClip_eq (δ : QStar) (hδ : 𝟘 ≤ δ) (x : TreeR QStar)
    (hl : TreeR.ofQ (-δ) ≤ x) (hu : x ≤ TreeR.ofQ δ) : omegaRealClip δ hδ x = x := by
  revert hl hu
  induction x using TreeR.ind_mkR with
  | h c =>
    intro hl hu
    have hlow := TreeR.seqNonneg_of_rnonneg (c := addSeq c (negSeq (constSeq (-δ)))) hl
    have hhigh := TreeR.seqNonneg_of_rnonneg (c := addSeq (constSeq δ) (negSeq c)) hu
    unfold omegaRealClip
    rw [Scalar.clampR_mk]
    apply TreeR.mkR_sound
    intro k
    obtain ⟨N, hN⟩ := hlow k
    obtain ⟨M, hM⟩ := hhigh k
    refine ⟨TreeN.maxN N M, ?_⟩
    intro n hn
    have h1 := hN n (TreeN.le_trans (TreeN.le_maxN_left N M) hn)
    have h2 := hM n (TreeN.le_trans (TreeN.le_maxN_right N M) hn)
    change -eps (K := QStar) k ≤ c.seq n + -(-δ) at h1
    change -eps (K := QStar) k ≤ δ + -c.seq n at h2
    exact omegaRationalClip_error_of_near δ (c.seq n) (eps k) (eps_nonneg k)
      (le_add_eps_of_neg_le _ h1) (le_add_eps_of_neg_le _ h2)

def omegaRealSoftThreshold (δ : QStar) (hδ : 𝟘 ≤ δ) (x : TreeR QStar) : TreeR QStar :=
  x + -omegaRealClip δ hδ x

theorem omegaRealSoftThreshold_zero (δ : QStar) (hδ : 𝟘 ≤ δ) (x : TreeR QStar)
    (hl : TreeR.ofQ (-δ) ≤ x) (hu : x ≤ TreeR.ofQ δ) : omegaRealSoftThreshold δ hδ x = 𝟘 := by
  unfold omegaRealSoftThreshold
  rw [omegaRealClip_eq δ hδ x hl hu, add_neg_cancel]

theorem omegaRealSoftThreshold_residual (δ : QStar) (hδ : 𝟘 ≤ δ) (x : TreeR QStar) :
    x + -omegaRealSoftThreshold δ hδ x = omegaRealClip δ hδ x := by
  unfold omegaRealSoftThreshold
  rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]

theorem omegaRealClip_square_le (δ : QStar) (hδ : 𝟘 ≤ δ) (x y : TreeR QStar) :
    (omegaRealClip δ hδ x + -omegaRealClip δ hδ y) *
      (omegaRealClip δ hδ x + -omegaRealClip δ hδ y) ≤ (x + -y) * (x + -y) := by
  induction x using TreeR.ind_mkR with
  | h a =>
    induction y using TreeR.ind_mkR with
    | h b =>
      let p := omegaClipInterval δ hδ
      let ca := Scalar.clampSeq p a
      let cb := Scalar.clampSeq p b
      let d := addSeq a (negSeq b)
      let cd := addSeq ca (negSeq cb)
      change TreeR.RNonneg (TreeR.mkR (addSeq (mulSeq d d) (negSeq (mulSeq cd cd))))
      apply TreeR.rnonneg_mk
      apply seqNonneg_of_eventually_nonneg TreeN.zero
      intro n _
      change (𝟘 : QStar) ≤ (a.seq n + -b.seq n) * (a.seq n + -b.seq n) +
        -((omegaRationalClip δ (a.seq n) + -omegaRationalClip δ (b.seq n)) *
          (omegaRationalClip δ (a.seq n) + -omegaRationalClip δ (b.seq n)))
      exact sub_nonneg_of_le (omegaRationalSquare_le_of_abs_le _ _
        (omegaRationalClip_lipschitz δ _ _ hδ))

theorem omegaRealClip_square_small (δ : QStar) (hδ : 𝟘 ≤ δ) (x y : TreeR QStar) :
    (omegaRealClip δ hδ x + -omegaRealClip δ hδ y) *
      (omegaRealClip δ hδ x + -omegaRealClip δ hδ y) ≤ TreeR.ofQ ((δ + δ) * (δ + δ)) := by
  induction x using TreeR.ind_mkR with
  | h a =>
    induction y using TreeR.ind_mkR with
    | h b =>
      let p := omegaClipInterval δ hδ
      let cd := addSeq (Scalar.clampSeq p a) (negSeq (Scalar.clampSeq p b))
      change TreeR.RNonneg (TreeR.mkR (addSeq (constSeq ((δ + δ) * (δ + δ))) (negSeq (mulSeq cd cd))))
      apply TreeR.rnonneg_mk
      apply seqNonneg_of_eventually_nonneg TreeN.zero
      intro n _
      change (𝟘 : QStar) ≤ ((δ + δ) * (δ + δ)) +
        -((omegaRationalClip δ (a.seq n) + -omegaRationalClip δ (b.seq n)) *
          (omegaRationalClip δ (a.seq n) + -omegaRationalClip δ (b.seq n)))
      apply sub_nonneg_of_le
      apply omegaRationalSquare_le_of_abs_le
      have hh := TOField.add_le_add hδ hδ
      rw [add_zero] at hh
      rw [abs_of_zero_le hh]
      exact omegaRationalClip_difference_bound δ _ _ hδ

def OmegaRealSelectedSideConstant (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∀ v, OmegaSelectedDescendant root cs v → ∀ c, ¬ InL c cs →
    ∀ x, OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) x → U x = U v

def OmegaRealSelectedFiniteSupport (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  (∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘) ∧
  OmegaRealSelectedSideConstant root cs U ∧
  ∃ S : List (OmegaNode TreeN.zero),
    (∀ v, InL v S → OmegaSelectedDescendant root cs v) ∧
    ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S → U v = 𝟘

theorem omegaRealSoftThreshold_finiteSupport (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) (δ : QStar) (hδ : 𝟘 ≤ δ)
    (hout : ∀ x, ¬ OmegaInCone TreeN.zero root x → U x = 𝟘)
    (hside : OmegaRealSelectedSideConstant root cs U)
    (S : List (OmegaNode TreeN.zero)) (hS : ∀ v, InL v S → OmegaSelectedDescendant root cs v)
    (hsmall : ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S → TreeR.RClose (U v) 𝟘 δ) :
    OmegaRealSelectedFiniteSupport root cs (fun v => omegaRealSoftThreshold δ hδ (U v)) := by
  refine ⟨?_, ?_, S, hS, ?_⟩
  · intro x hx
    change omegaRealSoftThreshold δ hδ (U x) = 𝟘
    rw [hout x hx]
    apply omegaRealSoftThreshold_zero
    · change TreeR.ofQ (-δ) ≤ TreeR.ofQ (𝟘 : QStar)
      apply TreeR.ofQ_le_ofQ
      have h := TOField.neg_le_neg hδ
      rw [neg_zero] at h
      exact h
    · exact TreeR.ofQ_le_ofQ hδ
  · intro v hv c hc x hx
    change omegaRealSoftThreshold δ hδ (U x) = omegaRealSoftThreshold δ hδ (U v)
    rw [hside v hv c hc x hx]
  · intro v hv hm
    change omegaRealSoftThreshold δ hδ (U v) = 𝟘
    have h := hsmall v hv hm
    apply omegaRealSoftThreshold_zero
    · have h1 := TreeR.add_le_add_right (-TreeR.ofQ δ) h.2
      rw [add_assoc, add_neg_cancel, add_zero, zero_add, ← TreeR.ofQ_neg] at h1
      exact h1
    · have h1 := h.1
      rw [zero_add] at h1
      exact h1

def omegaRealPrimitiveExteriorCost (U : OmegaNode TreeN.zero → TreeR QStar)
    (A : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) : TreeR QStar :=
  if memB e A then 𝟘 else omegaRealEdgeCost U e

def OmegaRealPrimitiveExteriorBound (U : OmegaNode TreeN.zero → TreeR QStar)
    (A : List (OmegaOrientedEdge TreeN.zero)) (r : QStar) : Prop :=
  ∀ F, NodupL F → SComplex.sumRL F (omegaRealPrimitiveExteriorCost U A) ≤ TreeR.ofQ r

theorem omegaRealSoftThreshold_error_bound (U : OmegaNode TreeN.zero → TreeR QStar)
    (δ : QStar) (hδ : 𝟘 ≤ δ) (A : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A)
    (r : QStar) (htail : OmegaRealPrimitiveExteriorBound U A r)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => U v + -omegaRealSoftThreshold δ hδ (U v)) F ≤
      TreeR.ofQ (natCast (countL A) * ((δ + δ) * (δ + δ)) + r) := by
  let t := (δ + δ) * (δ + δ)
  have hh : omegaRealEnergyOn (fun v => U v + -omegaRealSoftThreshold δ hδ (U v)) F ≤
      SComplex.sumRL F (fun e => TreeR.ofQ (ind (memB e A) * t) + omegaRealPrimitiveExteriorCost U A e) := by
    apply SComplex.sumRL_le
    intro e _
    unfold omegaRealEdgeCost omegaRealEdgeDrop omegaRealPrimitiveExteriorCost
    dsimp only
    rw [omegaRealSoftThreshold_residual δ hδ (U e.1),
      omegaRealSoftThreshold_residual δ hδ (U (omegaStep TreeN.zero e.1 e.2))]
    cases he : memB e A with
    | true =>
      rw [ind_true, one_mul]
      change _ ≤ TreeR.ofQ t + 𝟘
      rw [add_zero]
      exact omegaRealClip_square_small δ hδ _ _
    | false =>
      rw [ind_false, zero_mul, TreeR.ofQ_zero]
      change _ ≤ 𝟘 + _
      rw [zero_add]
      exact omegaRealClip_square_le δ hδ _ _
  rw [SComplex.sumRL_add, SComplex.sumRL_ofQ] at hh
  rw [TreeR.ofQ_add]
  exact TreeR.le_trans hh (TreeR.add_le_add
    (TreeR.ofQ_le_ofQ (omegaSoftThreshold_probe_count A F hA hF t (mul_self_nonneg _))) (htail F hF))

theorem omegaFiniteRealValues_rationalApprox (S : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → TreeR QStar) (k : TreeN) :
    ∃ f : OmegaNode TreeN.zero → QStar,
      ∀ v, InL v S → TreeR.RClose (U v) (TreeR.ofQ (f v)) (eps k) := by
  induction S with
  | nil => exact ⟨fun _ => 𝟘, fun _ h => False.elim h⟩
  | cons x S ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨a, ha⟩ := TreeR.exists_rat_close (U x) k
    refine ⟨fun v => if v = x then a else f v, ?_⟩
    intro v hv
    show TreeR.RClose (U v) (TreeR.ofQ (if v = x then a else f v)) (eps k)
    by_cases he : v = x
    · rw [ite_eq_left he, he]
      exact ha
    · rw [ite_eq_right he]
      exact hf v (hv.resolve_left he)

theorem omegaRealSelectedFiniteSupport_rational_pointwise (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealSelectedFiniteSupport root cs U) (k : TreeN) :
    ∃ V : OmegaNode TreeN.zero → QStar, OmegaFiniteSelectedVariation root cs V ∧
      ∀ v, TreeR.RClose (U v) (TreeR.ofQ (V v)) (eps k) := by
  obtain ⟨hout, hside, S, hS, hz⟩ := hU
  let T := FTree.dedupL S
  have hT : ∀ v, InL v T → OmegaSelectedDescendant root cs v :=
    fun v hv => hS v ((FTree.mem_dedupL S v).mp hv)
  obtain ⟨f, hf⟩ := omegaFiniteRealValues_rationalApprox T U k
  let moves := omegaSelectedPointMoves cs hcs T f
  let V := omegaFiniteCoMovingPotential moves
  have hm := omegaSelectedPointMoves_valid root cs hcs T f hT
  have hselected : ∀ v, OmegaSelectedDescendant root cs v →
      TreeR.RClose (U v) (TreeR.ofQ (V v)) (eps k) := by
    intro v hv
    cases he : memB v T with
    | true =>
      have ht := (memB_iff v T).mp he
      change TreeR.RClose (U v) (TreeR.ofQ (omegaFiniteCoMovingPotential moves v)) (eps k)
      rw [omegaSelectedPointMoves_at root cs hcs T (FTree.nodup_dedupL S) f hT v hv ht]
      exact hf v ht
    | false =>
      have hn : ¬ InL v T := by
        intro hh
        rw [(memB_iff v T).mpr hh] at he
        cases he
      change TreeR.RClose (U v) (TreeR.ofQ (omegaFiniteCoMovingPotential moves v)) (eps k)
      rw [omegaSelectedPointMoves_off root cs hcs T f hT v hv hn,
        hz v hv (fun hs => hn ((FTree.mem_dedupL S v).mpr hs)), TreeR.ofQ_zero]
      exact TreeR.rclose_self _ _ (eps_nonneg k)
  refine ⟨V, ⟨moves, hm, rfl⟩, ?_⟩
  intro x
  letI : Decidable (OmegaInCone TreeN.zero root x) := omegaConeDecidable root x
  by_cases hx : OmegaInCone TreeN.zero root x
  · cases omegaSelectedDescendant_or_sideCone root cs x hx with
    | inl hs => exact hselected x hs
    | inr hs =>
      obtain ⟨v, hv, c, hc, hcone⟩ := hs
      change TreeR.RClose (U x) (TreeR.ofQ (omegaFiniteCoMovingPotential moves x)) (eps k)
      rw [hside v hv c hc x hcone, omegaFiniteCoMoving_sideConstant root cs moves hm v hv c hc x hcone]
      exact hselected v hv
  · change TreeR.RClose (U x) (TreeR.ofQ (omegaFiniteCoMovingPotential moves x)) (eps k)
    rw [hout x hx, omegaSelectedPointMoves_outside_root root cs hcs T f hT x hx, TreeR.ofQ_zero]
    exact TreeR.rclose_self _ _ (eps_nonneg k)

end Rootless
end LocalStar
