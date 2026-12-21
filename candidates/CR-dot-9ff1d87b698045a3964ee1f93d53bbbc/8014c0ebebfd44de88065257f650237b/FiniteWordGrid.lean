import ActualWordGrid

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.FiniteWordGrid
open ActualRegisterProjection SectorProjectedBoundary SuccessorDenominatorFloor PrimitiveTailGrid
open RegisterCoefficientGrid ProjectedCoefficientGrid ActualWordGrid MaskedRateGrid FiniteSuccessorFloor
open SuccessorRationalReduction

theorem word_factor_depth {A : Type} (m n : TreeZ) (w : Word A) :
    wordFactor m n w = n*gridPower m (Word.depth w) := by
  induction w with
  | nil =>
    change n = n * 𝟙
    exact (mul_one _).symm
  | cons a w ih =>
    change wordFactor m n w*m = n*(gridPower m (Word.depth w)*m)
    rw [ih,mul_assoc]

theorem scale_depth_pad (m : TreeZ) (n N : TreeN) (hn : TreeN.PathLE n N)
    (D q : QStar) (h : OnGrid (TreeQ.ofZ (gridPower m n)*D) q) :
    OnGrid (TreeQ.ofZ (gridPower m N)*D) q := by
  induction N generalizing n with
  | nil =>
    have he := TreeN.le_antisymm hn (TreeN.zero_le n)
    rw [he] at h
    exact h
  | cons c N ih =>
    cases c
    by_cases he : n = TreeN.succ N
    · rw [he] at h
      exact h
    · have hp : TreeN.PathLE n N := by
        rcases TreeN.le_or_lt n N with h | h
        · exact h
        · exact (he (TreeN.le_antisymm hn (TreeN.succ_le_of_lt h))).elim
      have H := grid_enlarge (ih n hp h) m
      change OnGrid (TreeQ.ofZ (gridPower m N*m)*D) q
      rw [TreeQ.ofZ_mul,mul_comm (TreeQ.ofZ (gridPower m N)),mul_assoc]
      exact H

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r164EdgeCoord

def DepthGrid (p : N) (d : OmegaHaarAnchorIndex) (x : H p)
    (B : TreeN) (m : TreeZ) : Prop :=
  ∀ (v : SectorWord d) (j : Child (width d)),
    TreeN.PathLE (Word.depth (j::v)) B →
    ∃ r : QStar, OnGrid (TreeQ.ofZ m) r ∧ C p x (node d v,j.idx) = ofQ r

theorem depth_grid_pad_left {p : N} {d : OmegaHaarAnchorIndex} {x : H p}
    {B : TreeN} {m : TreeZ} (h : DepthGrid p d x B m) (t : TreeZ) :
    DepthGrid p d x B (t*m) := by
  intro v j hv
  obtain ⟨r,hr,he⟩ := h v j hv
  exact ⟨r,grid_pad_left hr t,he⟩

theorem gridded_depth {p : N} {d : OmegaHaarAnchorIndex} {S : TreeN → Prop} {x : H p}
    (hx : HasGridProfile S p d x) (B : TreeN) :
    ∃ K : TreeZ, NonzeroScale K ∧ DepthGrid p d x B K := by
  obtain ⟨m,D,hm,hD,h⟩ := grid_read_common_depth hx
  refine ⟨m*(gridPower m B*D),scale_mul hm (scale_mul (grid_power_ne hm B) hD),?_⟩
  intro v j hv
  obtain ⟨r,hr,he⟩ := h v j
  rw [word_factor_depth,TreeQ.ofZ_mul,TreeQ.ofZ_mul,mul_comm (TreeQ.ofZ m),mul_assoc] at hr
  have hr' := scale_depth_pad m _ B hv (TreeQ.ofZ m*TreeQ.ofZ D) r hr
  refine ⟨r,?_,he⟩
  rw [TreeQ.ofZ_mul,TreeQ.ofZ_mul,← mul_assoc,mul_comm (TreeQ.ofZ m),mul_assoc]
  exact hr'

theorem uniform_depth_for_list {A : Type} (L : List A) (p : N) (d : OmegaHaarAnchorIndex)
    (f : A → H p) (B : TreeN)
    (h : ∀ a ∈ L, ∃ m : TreeZ, NonzeroScale m ∧ DepthGrid p d (f a) B m) :
    ∃ m : TreeZ, NonzeroScale m ∧ ∀ a ∈ L, DepthGrid p d (f a) B m := by
  induction L with
  | nil => exact ⟨𝟙,scale_one,(fun _ ha => nomatch ha)⟩
  | cons a L ih =>
    obtain ⟨m,hm,hM⟩ := h a (List.Mem.head _)
    obtain ⟨n,hn,hN⟩ := ih (fun c hc => h c (List.Mem.tail _ hc))
    refine ⟨n*m,scale_mul hn hm,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with hc | hc
    · rw [hc]
      exact depth_grid_pad_left hM n
    · rw [mul_comm]
      exact depth_grid_pad_left (hN c hc) m

theorem fits_letters {L : List OmegaHaarAnchorIndex} {B : TreeN} {w : List OmegaHaarAnchorIndex}
    (hw : Fits L B w) : ∀ a ∈ w, a ∈ L := by
  induction hw with
  | nil => exact fun _ h => nomatch h
  | @cons n a w ha hv ih =>
    intro q hq
    rcases List.mem_cons.mp hq with hq | hq
    · rw [hq]
      exact ha
    · exact ih q hq

theorem inL_to_mem {A : Type} {a : A} {L : List A} (h : InL a L) : a ∈ L := by
  induction L with
  | nil => exact h.elim
  | cons b L ih =>
    rcases h with h | h
    · rw [h]
      exact List.Mem.head _
    · exact List.Mem.tail _ (ih h)

theorem uniform_short_actual_words {p : N} {d : OmegaHaarAnchorIndex} {S : TreeN → Prop}
    (L : List OmegaHaarAnchorIndex) (W B : TreeN) {x : H p}
    (hx : HasGridProfile S p d x)
    (hL : ∀ a ∈ L, OmegaHaarAnchorLE a d ∧ S (width a))
    (hS : ∀ m, S m → (natCast m : QStar) ≠ 𝟘) :
    ∃ m : TreeZ, NonzeroScale m ∧ ∀ (w : List OmegaHaarAnchorIndex),
      Fits L W w → DepthGrid p d (p3psWord p w x) B m := by
  obtain ⟨m,hm,hu⟩ := uniform_depth_for_list (words L W) p d (fun w => p3psWord p w x) B
    (fun w hw => gridded_depth (gridded_word w
      (fun a ha => hL a (fits_letters (words_fit W hw) a (inL_to_mem ha))) hS hx) B)
  exact ⟨m,hm,fun w hw => hu w (words_cover hw)⟩

theorem actual_short_raw_detail_grid (p : N) (b : TreeN) (c : Child (r248Arity b))
    (d : OmegaHaarAnchorIndex) (L : List OmegaHaarAnchorIndex) (W B : TreeN) {S : TreeN → Prop}
    (hp : OmegaHaarAnchorLE (r249Base p b) d) (hq : OmegaHaarAnchorLE (r249Deep p b (TreeN.succ b) [c]) d)
    (hb : S (width (r249Base p b))) (hd : S (width (r249Deep p b (TreeN.succ b) [c])))
    (hL : ∀ a ∈ L, OmegaHaarAnchorLE a d ∧ S (width a))
    (hS : ∀ m, S m → (natCast m : QStar) ≠ 𝟘) :
    ∃ K : TreeZ, NonzeroScale K ∧ ∀ w, Fits L W w →
      DepthGrid p d (p3psWord p w (rawDetail p b c)) B K := by
  have hx : HasGridProfile S p d (rawDetail p b c) :=
    actual_primitive_word_grid p b c d [] hp hq hb hd (fun _ h => h.elim) hS
  exact uniform_short_actual_words L W B hx hL hS

end LocalStar.Rootless.FiniteWordGrid
