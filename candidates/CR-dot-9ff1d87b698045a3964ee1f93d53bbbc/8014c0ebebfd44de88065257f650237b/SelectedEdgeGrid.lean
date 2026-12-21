import FiniteWordGrid

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.SelectedEdgeGrid
open ActualRegisterProjection SectorProjectedBoundary ActualAnchorRegister ActualRegisterWord
open FiniteSuccessorFloor SuccessorRationalReduction SuccessorDenominatorFloor
open ProjectedCoefficientGrid RegisterCoefficientGrid MaskedRateGrid FiniteWordGrid

local notation "N" => OmegaNode TreeN.zero
local notation "C" => r164EdgeCoord
local notation "E" => omegaHaarCompletion_energy
local notation "Diff" => omegaHaarCompletion_difference
local notation "s" => TreeN.succ
local notation "z" => TreeN.zero

private theorem mem_to_inL {A : Type} {a : A} {L : List A} (h : a ∈ L) : InL a L := by
  induction L with
  | nil => exact nomatch h
  | cons b L ih =>
    rcases List.mem_cons.mp h with e | e
    · exact Or.inl e
    · exact Or.inr (ih e)

private theorem width_ne (a : OmegaHaarAnchorIndex) : (natCast (width a) : QStar) ≠ 𝟘 :=
  natCast_succ_ne_zero (s a.b)

theorem selected_edge_word_grid (p : N) (b : TreeN) (c : Child (r248Arity b))
    (L : List OmegaHaarAnchorIndex) (W : TreeN) :
    ∃ K : TreeZ, NonzeroScale K ∧ ∀ w, Fits L W w →
      ∃ q : QStar, OnGrid (TreeQ.ofZ K) q ∧
        C p (p3psWord p w (rawDetail p b c)) (SuccessorSupport.selectedEdge p b c) = ofQ q := by
  let k := r248Arity (s b)
  let t : OmegaHaarAnchorIndex := ⟨omegaStep z p c.idx,k⟩
  let a := r249Base p b
  let g := r249Deep p b (s b) [c]
  obtain ⟨d,ht,hd⟩ := common_anchor t (a::g::L)
  obtain ⟨v,hv⟩ := locate ht
  let j : Child (width t) := ⟨k,TreeN.lt_trans (TreeN.lt_succ_self k) (TreeN.lt_succ_self (s k))⟩
  let i := childIncl t d ht j
  let B := Word.depth (i::v)
  let S : TreeN → Prop := fun m => (natCast m : QStar) ≠ 𝟘
  obtain ⟨K,hK,hw⟩ := actual_short_raw_detail_grid p b c d L W B
    (S := S) (hd a (Or.inl rfl)) (hd g (Or.inr (Or.inl rfl))) (width_ne a) (width_ne g)
    (fun u hu => ⟨hd u (Or.inr (Or.inr (mem_to_inL hu))),width_ne u⟩) (fun _ h => h)
  refine ⟨K,hK,?_⟩
  intro w h
  obtain ⟨q,hq,hq'⟩ := hw w h v i (TreeN.le_refl B)
  have he : (node d v,i.idx) = SuccessorSupport.selectedEdge p b c :=
    anchor_edge_image t d ht v hv [] j
  rw [he] at hq'
  exact ⟨q,hq,hq'⟩

theorem residual_grid (b : TreeN) (q : QStar) (K A : TreeZ)
    (hq : OnGrid (TreeQ.ofZ K) q)
    (ha : OnGrid (TreeQ.ofZ A) (defect (s b)))
    (hb : OnGrid (TreeQ.ofZ A)
      (-((ffExtraScale (s b) (s (s b))*ffExtraScale (s b) (s (s b)))*defect b))) :
    OnGrid (TreeQ.ofZ (A*(K*K))) (residual b q) := by
  have hc := grid_mul (grid_mul hq hq) ha
  have hd := grid_enlarge hb (K*K)
  rw [← TreeQ.ofZ_mul, ← TreeQ.ofZ_mul, mul_comm (K*K) A] at hc
  rw [← TreeQ.ofZ_mul,mul_comm (K*K) A] at hd
  exact grid_add hc hd

theorem selected_word_weighted_floor (p : N) (b : TreeN) (c : Child (r248Arity b))
    (L : List OmegaHaarAnchorIndex) (W : TreeN) (A : TreeZ) (hA : NonzeroScale A)
    (ha : OnGrid (TreeQ.ofZ A) (defect (s b)))
    (hb : OnGrid (TreeQ.ofZ A)
      (-((ffExtraScale (s b) (s (s b))*ffExtraScale (s b) (s (s b)))*defect b))) :
    ∃ D : TreeZ, NonzeroScale D ∧ ∀ w, Fits L W w →
      let x := p3psWord p w (start p b c)
      let y := target p b c
      let e := SuccessorSupport.selectedEdge p b c
      let k := ofQ (TreeQ.ofZ D) * (weight b * (C p x e + C p y e))
      𝟙 ≤ (k*k) * E p (Diff p x y) := by
  obtain ⟨K,hK,h⟩ := selected_edge_word_grid p b c L W
  let D := A*(K*K)
  have hD : NonzeroScale D := scale_mul hA (scale_mul hK hK)
  refine ⟨D,hD,?_⟩
  intro w hw
  obtain ⟨q,hq,hr⟩ := h w hw
  obtain ⟨m,hm⟩ := residual_grid b q K A hq ha hb
  exact actual_cleared_weighted_floor p b c w q (TreeQ.ofZ D) m hD hr hm

private theorem rational_grid (a : QStar) :
    ∃ K : TreeZ, NonzeroScale K ∧ OnGrid (TreeQ.ofZ K) a := by
  obtain ⟨f,hf⟩ := TreeQ.exists_ofF a
  refine ⟨f.dz,?_,f.num,?_⟩
  · intro h
    change (TreeQ.ofZ f.dz : QStar) = 𝟘 at h
    rw [← TreeQ.ofZ_zero] at h
    exact f.dz_ne (TreeQ.ofZ_injective h)
  · rw [hf]
    unfold TreeQ.ofZ
    rw [TreeQ.mul_ofF]
    apply TreeQ.ofF_sound
    change (f.dz*f.num)*TreeZ.ofN TreeN.one =
      f.num*TreeZ.ofN (TreeN.one*f.den)
    rw [TreeN.one_mul,TreeZ.ofN_one,mul_one]
    exact mul_comm _ _

theorem finite_actual_word_weighted_floor (p : N) (b : TreeN) (c : Child (r248Arity b))
    (L : List OmegaHaarAnchorIndex) (W : TreeN) :
    ∃ D : TreeZ, NonzeroScale D ∧ ∀ w, Fits L W w →
      let x := p3psWord p w (start p b c)
      let y := target p b c
      let e := SuccessorSupport.selectedEdge p b c
      let k := ofQ (TreeQ.ofZ D) * (weight b * (C p x e + C p y e))
      𝟙 ≤ (k*k) * E p (Diff p x y) := by
  obtain ⟨A,hA,h₁⟩ := rational_grid (defect (s b))
  obtain ⟨B,hB,h₂⟩ := rational_grid
    (-((ffExtraScale (s b) (s (s b))*ffExtraScale (s b) (s (s b)))*defect b))
  have h₃ := grid_pad_left h₁ B
  rw [mul_comm B A] at h₃
  exact selected_word_weighted_floor p b c L W (A*B) (scale_mul hA hB) h₃ (grid_pad_left h₂ A)

end LocalStar.Rootless.SelectedEdgeGrid
