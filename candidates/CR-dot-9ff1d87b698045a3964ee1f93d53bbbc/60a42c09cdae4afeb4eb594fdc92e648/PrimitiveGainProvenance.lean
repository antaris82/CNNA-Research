import ActualRegisterSeed
import PrimitiveTailGrid

open CSR CRing TField TreeR
namespace LocalStar.Rootless.PrimitiveGainProvenance
open ActualRegisterProjection ActualRegisterSeed ActualAnchorRegister RegisterCutUpdate
open RegisterPrefixMask RegisterWordTransport RegisterDirectSum SectorProjectedBoundary
open WordRegisterTail PrimitiveTailGrid SuccessorDenominatorFloor

def Masked {A : Type} (S : TreeN → Prop) (r : A → QStar) : Prop :=
  (∀ c, r c = 𝟘) ∨ ∃ m, S m ∧ ∃ f : A → Bool, ∀ c, r c = if f c then inv (natCast m) else 𝟘

def Gains {A I : Type} (S : TreeN → Prop) (d : Bank A I) : Prop :=
  ∀ i, Masked S (d.gain i)

theorem masked_full {A : Type} {S : TreeN → Prop} {m : TreeN} (h : S m) :
    Masked (A := A) S (fun _ => inv (natCast m)) :=
  Or.inr ⟨m,h,fun _ => true,fun _ => rfl⟩

theorem masked_select {A B : Type} {S : TreeN → Prop} (f : A → Option B) (r : B → QStar)
    (h : Masked S r) : Masked S (selectedGain f r) := by
  rcases h with h | ⟨m,hm,g,hg⟩
  · left
    intro c
    unfold selectedGain
    split
    · rfl
    · exact h _
  · right
    refine ⟨m,hm,fun a => (f a).elim false g,?_⟩
    intro c
    unfold selectedGain
    change (match f c with | none => 𝟘 | some j => r j) =
      (if (f c).elim false g then inv (natCast m) else 𝟘)
    cases f c with
    | none => rfl
    | some b => exact hg b

theorem gains_select {A B I : Type} {S : TreeN → Prop} (d : Bank B I)
    (h : Gains S d) (f : A → Option B) (v : Word B) : Gains S (select d f v) :=
  fun i => masked_select f _ (h i)

theorem gains_block {A I J : Type} {S : TreeN → Prop} (d : Bank A I) (e : Bank A J)
    (h : Gains S d) (g : Gains S e) : Gains S (block d e) := by
  intro i
  cases i with
  | inl j => exact h j
  | inr j => exact g j

theorem gains_delay {A I : Type} [DecidableEq A] {S : TreeN → Prop} (d : Bank A I)
    (h : Gains S d) (a : A) : Gains S (delay d a) := by
  intro i
  cases i with
  | inl j => exact h j
  | inr _ => exact Or.inl (fun _ => rfl)

theorem gains_prepend {A : Type} [DecidableEq A] {S : TreeN → Prop}
    (v : Word A) (e : NamedProfile A) (h : Gains S e.bank) :
    Gains S (prependPath v e).bank := by
  induction v generalizing e with
  | nil => exact h
  | cons c v ih => exact ih _ (gains_delay _ h c)

theorem gains_cut {a : OmegaHaarAnchorIndex} {I : Type} {S : TreeN → Prop}
    (d : Description a I) (k : I → QStar) (h : Gains S d) (ha : S (width a)) :
    Gains S (cutExtension d k) := by
  intro i
  cases i with
  | inl _ => exact masked_full ha
  | inr j => exact h j

theorem gains_placed (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (v : SectorWord d)
    (e : NamedProfile (Child (width d))) {S : TreeN → Prop}
    (he : Gains S e.bank) (ha : S (width a)) :
    Gains S (placedProjection a d h v e).bank := by
  unfold placedProjection
  apply gains_prepend
  apply gains_select
  apply gains_cut _ _ _ ha
  exact gains_select e.bank he (fun c => some (childIncl a d h c)) v

theorem gains_reflected (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (v : SectorWord d)
    (e : NamedProfile (Child (width d))) {S : TreeN → Prop}
    (he : Gains S e.bank) (ha : S (width a)) :
    Gains S (reflectedProfile a d h v e).bank :=
  gains_block _ _ (gains_placed a d h v e he ha) he

def maskCount {A : Type} (f : A → Bool) : List A → TreeZ
  | [] => 𝟘
  | c::cs => (if f c then 𝟙 else 𝟘) + maskCount f cs

theorem mask_sum {A : Type} (f : A → Bool) (L : List A) (r : QStar) :
    LocalStar.sumL L (fun c => if f c then r else 𝟘) = TreeQ.ofZ (maskCount f L)*r := by
  induction L with
  | nil => exact (zero_mul r).symm
  | cons c L ih =>
    change (if f c then r else 𝟘) + LocalStar.sumL L _ =
      TreeQ.ofZ ((if f c then 𝟙 else 𝟘) + maskCount f L)*r
    rw [ih,TreeQ.ofZ_add,right_distrib]
    cases h : f c
    · rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),TreeQ.ofZ_zero,zero_mul]
    · rw [ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel),TreeQ.ofZ_one,one_mul]

theorem masked_average {q : TreeN} {S : TreeN → Prop} (r : Child q → QStar)
    (h : Masked S r) (hq : (natCast q : QStar) ≠ 𝟘)
    (hm : ∀ m, S m → (natCast m : QStar) ≠ 𝟘) :
    average q r = 𝟘 ∨ ∃ m, S m ∧ ∃ v : TreeZ,
      average q r = TreeQ.ofZ v*inv (TreeQ.ofZ (TreeZ.ofN m*TreeZ.ofN q)) := by
  rcases h with hz | ⟨m,hS,f,hf⟩
  · left
    unfold average
    rw [LocalStar.sumL_congr (fun c _ => hz c),LocalStar.sumL_eq_zero (fun _ _ => rfl),mul_zero]
  · right
    refine ⟨m,hS,maskCount f (Child.enum q),?_⟩
    unfold average
    rw [LocalStar.sumL_congr (fun c _ => hf c),mask_sum,TreeQ.ofZ_mul,
      ← TreeQ.natCast_eq_ofZ,← TreeQ.natCast_eq_ofZ,TOField.inv_mul_distrib (hm m hS) hq]
    rw [← mul_assoc, mul_comm (inv (natCast q)), mul_assoc, mul_comm (inv (natCast q)) (inv (natCast m))]


open ActualRegisterWord ListOps

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion

def HasMaskedProfile (S : TreeN → Prop) (p : N) (d : OmegaHaarAnchorIndex) (x : H p) : Prop :=
  ∃ e : NamedProfile (Child (width d)), Binds p d x e ∧ Gains S e.bank

theorem has_masked_reflection {p : N} {d a : OmegaHaarAnchorIndex} {S : TreeN → Prop}
    (h : OmegaHaarAnchorLE a d) (ha : S (width a)) {x : H p}
    (hx : HasMaskedProfile S p d x) :
    HasMaskedProfile S p d (omegaHaarCompletion_reflection p a x) := by
  obtain ⟨v,hv⟩ := locate h
  obtain ⟨e,he,hg⟩ := hx
  exact ⟨_,reflected_profile_binds p a d h v hv x e he,gains_reflected a d h v e hg ha⟩

theorem has_masked_word {p : N} {d : OmegaHaarAnchorIndex} {S : TreeN → Prop}
    (cuts : List OmegaHaarAnchorIndex)
    (hc : ∀ a, InL a cuts → OmegaHaarAnchorLE a d ∧ S (width a)) {x : H p}
    (hx : HasMaskedProfile S p d x) : HasMaskedProfile S p d (p3psWord p cuts x) := by
  induction cuts generalizing x with
  | nil => exact hx
  | cons a cuts ih =>
    change HasMaskedProfile S p d (p3psWord p cuts (omegaHaarCompletion_reflection p a x))
    obtain ⟨hparent,hwidth⟩ := hc a (Or.inl rfl)
    exact ih (fun q hq => hc q (Or.inr hq)) (has_masked_reflection hparent hwidth hx)

theorem has_masked_projection {p : N} {d a : OmegaHaarAnchorIndex} {S : TreeN → Prop}
    (h : OmegaHaarAnchorLE a d) (ha : S (width a)) {x : H p}
    (hx : HasMaskedProfile S p d x) :
    HasMaskedProfile S p d (omegaHaarCompletion_reminimize p a x) := by
  obtain ⟨v,hv⟩ := locate h
  obtain ⟨e,he,hg⟩ := hx
  exact ⟨_,placed_projection_binds p a d h v hv x e he,gains_placed a d h v e hg ha⟩

theorem has_masked_difference {p : N} {d : OmegaHaarAnchorIndex} {S : TreeN → Prop} {x y : H p}
    (hx : HasMaskedProfile S p d x) (hy : HasMaskedProfile S p d y) :
    HasMaskedProfile S p d (omegaHaarCompletion_difference p x y) := by
  obtain ⟨e,he,hE⟩ := hx
  obtain ⟨f,hf,hF⟩ := hy
  refine ⟨linComb e f 𝟙 (-𝟙),?_,gains_block _ _ hE hF⟩
  intro w c
  rw [linComb_read,one_mul,neg_mul,one_mul,ofQ_add,ofQ_neg,← he w c,← hf w c]
  exact omegaHaarCompletion_pair_difference_left p x y _


local notation "C" => r164EdgeCoord

theorem transfer_supported_masked {p : N} {a d : OmegaHaarAnchorIndex} {S : TreeN → Prop} (h : OmegaHaarAnchorLE a d)
    {x : H p} (e : NamedProfile (Child (width a))) (he : Binds p a x e) (hroot : e.read [] = 𝟘)
    (hfix : omegaHaarCompletion_reminimize p a x = x) (hg : Gains S e.bank) : HasMaskedProfile S p d x := by
  obtain ⟨v,hv⟩ := locate h
  refine ⟨placeSupported a d v e,?_,gains_prepend v _ (gains_select e.bank hg _ [])⟩
  intro w c
  rw [place_supported_formula]
  let recovered := (stripSuffix v (c::w)).bind (RegisterWordTransport.translate (childMask a d))
  change C p x (node d w,c.idx) =
    ofQ (match recovered with | none => 𝟘 | some u => e.read u)
  have omitted (hn : ∀ u : SectorWord a, ∀ j : Child (width a), recovered ≠ some (j::u)) :
      C p x (node d w,c.idx) = 𝟘 := by
    rw [← hfix,r164EdgeCoord_drop]
    apply omegaHaarCompletion_reminimize_omittedEdge_zero
    intro n ha
    obtain ⟨u,j,_,hh⟩ := admitted_word_image a d h v hv w c n ha
    exact hn u j hh
  cases ht : recovered with
  | none =>
    rw [ofQ_zero]
    exact omitted (fun _ _ hbad => by rw [ht] at hbad; cases hbad)
  | some u =>
    cases u with
    | nil =>
      change _ = ofQ (e.read [])
      rw [hroot,ofQ_zero]
      exact omitted (fun _ _ hbad => by rw [ht] at hbad; cases hbad)
    | cons j u =>
      rw [word_image_edge a d h v hv w c u j ht]
      exact he u j

theorem gains_geometricRoot (b : TreeN) (A : TreeN → QStar) {S : TreeN → Prop}
    (hb : S (r248Arity b)) : Gains S (geometricRoot b A).bank := by
  intro i
  cases i with
  | inl _ => exact masked_full hb
  | inr _ => exact Or.inl (fun _ => rfl)

private def sourceAmplitude (b : TreeN) (c : Child (r248Arity b)) : TreeN → QStar :=
  omegaFiniteSectorAmplitudeExtend b (fun j => r249Amplitude b c j.idx)

theorem masked_seed_profile (p : N) (b : TreeN) (c : Child (r248Arity b)) (d : OmegaHaarAnchorIndex)
    {S : TreeN → Prop} (hd : OmegaHaarAnchorLE (r249Base p b) d) (hb : S (width (r249Base p b))) :
    HasMaskedProfile S p d (r249Eta p b [c]) := by
  let A := sourceAmplitude b c
  apply transfer_supported_masked hd (geometricRoot b A) (seed_binds_at_base p b c)
  · exact geometric_root_read b A []
  · exact r249_eta_fixed p b [c]
  · exact gains_geometricRoot b A hb

open SuccessorRationalReduction

theorem masked_raw_detail (p : N) (b : TreeN) (c : Child (r248Arity b)) (d : OmegaHaarAnchorIndex)
    {S : TreeN → Prop}
    (hp : OmegaHaarAnchorLE (r249Base p b) d) (hq : OmegaHaarAnchorLE (r249Deep p b (TreeN.succ b) [c]) d)
    (hb : S (width (r249Base p b))) (hd : S (width (r249Deep p b (TreeN.succ b) [c]))) :
    HasMaskedProfile S p d (rawDetail p b c) := by
  have hs := masked_seed_profile p b c d hp hb
  exact has_masked_difference
    (has_masked_projection hp hb (has_masked_projection hq hd hs))
    (has_masked_projection hq hd (has_masked_projection hp hb hs))


theorem actual_primitive_word_masked (p : N) (b : TreeN) (c : Child (r248Arity b))
    (d : OmegaHaarAnchorIndex) (xs : List OmegaHaarAnchorIndex) {S : TreeN → Prop}
    (hp : OmegaHaarAnchorLE (r249Base p b) d) (hq : OmegaHaarAnchorLE (r249Deep p b (TreeN.succ b) [c]) d)
    (hb : S (width (r249Base p b))) (hd : S (width (r249Deep p b (TreeN.succ b) [c])))
    (hc : ∀ a, InL a xs → OmegaHaarAnchorLE a d ∧ S (width a)) :
    HasMaskedProfile S p d (p3psWord p xs (rawDetail p b c)) :=
  has_masked_word xs hc (masked_raw_detail p b c d hp hq hb hd)

end LocalStar.Rootless.PrimitiveGainProvenance
