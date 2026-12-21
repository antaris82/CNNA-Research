import MaskedRateGrid

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.ActualWordGrid
open ActualRegisterProjection WordRegisterTail RegisterWordTransport RegisterPrefixMask RegisterDirectSum
open RegisterCutUpdate SectorProjectedBoundary ActualAnchorRegister ActualRegisterWord ActualRegisterSeed
open SuccessorDenominatorFloor PrimitiveTailGrid RegisterCoefficientGrid ProjectedCoefficientGrid
open SeedPlacementGrid PrimitiveGainProvenance MaskedRateGrid

def Gridded {A : Type} (e : NamedProfile A) : Prop :=
  ∃ m D : TreeZ, NonzeroScale m ∧ NonzeroScale D ∧
    PullGrid m e.bank ∧ EmptyGrid m e.bank ∧ VectorGrid (TreeQ.ofZ D) e.out

def wordFactor {A : Type} (m n : TreeZ) : Word A → TreeZ
  | [] => n
  | _::w => wordFactor m n w*m

theorem word_factor {A : Type} (m n : TreeZ) (w : Word A) (D : QStar) :
    readScale m (TreeQ.ofZ n) w D = TreeQ.ofZ (wordFactor m n w)*D := by
  induction w generalizing D with
  | nil => rfl
  | cons a w ih =>
    change readScale m (TreeQ.ofZ n) w (TreeQ.ofZ m*D) =
      TreeQ.ofZ (wordFactor m n w*m)*D
    rw [ih,TreeQ.ofZ_mul,mul_assoc]

theorem word_factor_ne {A : Type} (m n : TreeZ) (w : Word A)
    (hm : NonzeroScale m) (hn : NonzeroScale n) : NonzeroScale (wordFactor m n w) := by
  induction w with
  | nil => exact hn
  | cons a w ih => exact scale_mul ih hm

theorem empty_pad_left {A I : Type} {d : Bank A I} {m : TreeZ}
    (h : EmptyGrid m d) (t : TreeZ) : EmptyGrid (t*m) d := by
  intro D k hk
  rw [TreeQ.ofZ_mul,mul_assoc]
  exact grid_enlarge (h D k hk) t

theorem empty_pad_right {A I : Type} {d : Bank A I} {m : TreeZ}
    (h : EmptyGrid m d) (t : TreeZ) : EmptyGrid (m*t) d := by
  rw [mul_comm]
  exact empty_pad_left h t

theorem gridded_select {A B : Type} (e : NamedProfile B) (f : A → Option B)
    (v : Word B) (h : Gridded e) : Gridded ⟨e.Id,select e.bank f v,e.out⟩ := by
  obtain ⟨m,D,hm,hD,hp,he,hk⟩ := h
  let n := wordFactor m m v
  refine ⟨m*n,D,scale_mul hm (word_factor_ne m m v hm hm),hD,?_,?_,hk⟩
  · exact pull_pad_right (selected_pull_grid e.bank f v m hp) n
  · exact empty_pad_left (selected_empty_grid e.bank f v m m n hp he (word_factor m m v)) m

theorem gridded_prepend {A : Type} [DecidableEq A] (e : NamedProfile A) (v : Word A)
    (h : Gridded e) : Gridded (prependPath v e) := by
  obtain ⟨m,D,hm,hD,hp,he,hk⟩ := h
  obtain ⟨P,E,K⟩ := prepend_grid v e m hp he _ hk
  exact ⟨m,D,hm,hD,P,E,K⟩

theorem integer_one_grid (D : TreeZ) : OnGrid (TreeQ.ofZ D) (𝟙 : QStar) :=
  ⟨D,mul_one _⟩

theorem gridded_linComb {A : Type} (e f : NamedProfile A) (u v : QStar)
    (hu : OnGrid (TreeQ.ofZ (𝟙 : TreeZ)) u) (hv : OnGrid (TreeQ.ofZ (𝟙 : TreeZ)) v)
    (he : Gridded e) (hf : Gridded f) : Gridded (linComb e f u v) := by
  obtain ⟨m,D,hm,hD,hp,hr,hk⟩ := he
  obtain ⟨n,E,hn,hE,hq,hs,hl⟩ := hf
  refine ⟨m*n,D*E,scale_mul hm hn,scale_mul hD hE,?_,?_,?_⟩
  · exact block_pull_grid _ _ _ (pull_pad_right hp n) (pull_pad_left hq m)
  · exact block_empty_grid _ _ _ (empty_pad_right hr n) (empty_pad_left hs m)
  · intro i
    cases i with
    | inl j =>
      have h := grid_mul hu (grid_pad_right (hk j) E)
      rw [TreeQ.ofZ_one,one_mul] at h
      exact h
    | inr j =>
      have h := grid_mul hv (grid_pad_left (hl j) D)
      rw [TreeQ.ofZ_one,one_mul] at h
      exact h

theorem grid_power_ne {m : TreeZ} (hm : NonzeroScale m) (n : TreeN) :
    NonzeroScale (gridPower m n) := by
  induction n with
  | nil => exact scale_one
  | cons c n ih =>
    cases c
    exact scale_mul ih hm

theorem filter_scale_ne {m : TreeZ} (hm : NonzeroScale m) (l : List QStar) :
    NonzeroScale (filterScale m l) := by
  induction l with
  | nil => exact scale_one
  | cons a l ih => exact scale_mul hm (scale_mul ih hm)

theorem actual_cut_factor_ne {a : OmegaHaarAnchorIndex} {I : Type} (d : Description a I)
    {u g D : TreeZ} (hu : NonzeroScale u) (hg : NonzeroScale g) (hD : NonzeroScale D) :
    NonzeroScale (actualCutFactor u g D d) := by
  let w := TreeZ.ofN (width a)
  have hw : NonzeroScale w := width_scale a
  have hm := scale_mul (scale_mul hw hu) hg
  have ht : NonzeroScale (tailFactor ((w*u)*g) d) :=
    scale_mul (filter_scale_ne hm _) (grid_power_ne hm _)
  exact scale_mul (scale_mul hw hu) (scale_mul (scale_mul hw (scale_mul hu ht)) hD)

theorem gridded_cut {a : OmegaHaarAnchorIndex} {S : TreeN → Prop}
    (e : NamedProfile (Child (width a))) (he : Gridded e) (hG : Gains S e.bank)
    (hS : ∀ m, S m → (natCast m : QStar) ≠ 𝟘) :
    Gridded (⟨_,cutExtension e.bank e.out,Sum.elim (fun _ : Unit => 𝟙) (fun _ => 𝟘)⟩ :
      NamedProfile (Child (width a))) := by
  obtain ⟨u,D,hu,hD,hp,hr,hk⟩ := he
  obtain ⟨g,hg,hq,hi⟩ := masked_common_rates (a := a) e.bank hG hS
  obtain ⟨P,E⟩ := actual_cut_grid_from_rates (a := a) e.bank u g D u hp hr hq hi e.out hk
  let K := actualCutFactor (a := a) u g D e.bank
  have hK : NonzeroScale K := actual_cut_factor_ne (a := a) e.bank hu hg hD
  refine ⟨u*K,𝟙,scale_mul hu hK,scale_one,pull_pad_left P u,empty_pad_right E K,?_⟩
  intro i
  cases i with
  | inl j => exact integer_one_grid _
  | inr j => exact grid_zero _

theorem gridded_placed {S : TreeN → Prop} (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) (v : SectorWord d) (e : NamedProfile (Child (width d)))
    (he : Gridded e) (hg : Gains S e.bank)
    (hS : ∀ m, S m → (natCast m : QStar) ≠ 𝟘) :
    Gridded (placedProjection a d h v e) := by
  have H : Gridded (subchartProfile a d h v e) :=
    gridded_select e (fun c => some (childIncl a d h c)) v he
  have G : Gains S (subchartProfile a d h v e).bank :=
    gains_select e.bank hg _ v
  unfold placedProjection
  exact gridded_prepend _ _ (gridded_select _ _ [] (gridded_cut _ H G hS))

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r164EdgeCoord

def HasGridProfile (S : TreeN → Prop) (p : N) (d : OmegaHaarAnchorIndex) (x : H p) : Prop :=
  ∃ e : NamedProfile (Child (width d)), Binds p d x e ∧ Gains S e.bank ∧ Gridded e

theorem gridded_reflection {p : N} {d a : OmegaHaarAnchorIndex} {S : TreeN → Prop}
    (h : OmegaHaarAnchorLE a d) (ha : S (width a))
    (hS : ∀ m, S m → (natCast m : QStar) ≠ 𝟘) {x : H p}
    (hx : HasGridProfile S p d x) :
    HasGridProfile S p d (omegaHaarCompletion_reflection p a x) := by
  obtain ⟨v,hv⟩ := locate h
  obtain ⟨e,he,hg,hD⟩ := hx
  refine ⟨_,reflected_profile_binds p a d h v hv x e he,gains_reflected a d h v e hg ha,?_⟩
  unfold reflectedProfile
  exact gridded_linComb _ e _ _ (grid_add (integer_one_grid _) (integer_one_grid _))
    (grid_neg (integer_one_grid _)) (gridded_placed a d h v e hD hg hS) hD

theorem gridded_word {p : N} {d : OmegaHaarAnchorIndex} {S : TreeN → Prop}
    (xs : List OmegaHaarAnchorIndex) (hc : ∀ a, InL a xs → OmegaHaarAnchorLE a d ∧ S (width a))
    (hS : ∀ m, S m → (natCast m : QStar) ≠ 𝟘) {x : H p}
    (hx : HasGridProfile S p d x) : HasGridProfile S p d (p3psWord p xs x) := by
  induction xs generalizing x with
  | nil => exact hx
  | cons a xs ih =>
    change HasGridProfile S p d (p3psWord p xs (omegaHaarCompletion_reflection p a x))
    obtain ⟨hp,hw⟩ := hc a (Or.inl rfl)
    exact ih (fun q hq => hc q (Or.inr hq)) (gridded_reflection hp hw hS hx)

theorem gridded_projection {p : N} {d a : OmegaHaarAnchorIndex} {S : TreeN → Prop}
    (h : OmegaHaarAnchorLE a d) (ha : S (width a))
    (hS : ∀ m, S m → (natCast m : QStar) ≠ 𝟘) {x : H p}
    (hx : HasGridProfile S p d x) :
    HasGridProfile S p d (omegaHaarCompletion_reminimize p a x) := by
  obtain ⟨v,hv⟩ := locate h
  obtain ⟨e,he,hg,hD⟩ := hx
  exact ⟨_,placed_projection_binds p a d h v hv x e he,gains_placed a d h v e hg ha,
    gridded_placed a d h v e hD hg hS⟩

theorem gridded_difference {p : N} {d : OmegaHaarAnchorIndex} {S : TreeN → Prop} {x y : H p}
    (hx : HasGridProfile S p d x) (hy : HasGridProfile S p d y) :
    HasGridProfile S p d (omegaHaarCompletion_difference p x y) := by
  obtain ⟨e,he,hE,hD⟩ := hx
  obtain ⟨f,hf,hF,hK⟩ := hy
  refine ⟨linComb e f 𝟙 (-𝟙),?_,gains_block _ _ hE hF,
    gridded_linComb e f _ _ (integer_one_grid _) (grid_neg (integer_one_grid _)) hD hK⟩
  intro w c
  rw [linComb_read,one_mul,neg_mul,one_mul,ofQ_add,ofQ_neg,← he w c,← hf w c]
  exact omegaHaarCompletion_pair_difference_left p x y _

theorem gridded_transfer {p : N} {a d : OmegaHaarAnchorIndex} {S : TreeN → Prop}
    (h : OmegaHaarAnchorLE a d) {x : H p} (e : NamedProfile (Child (width a)))
    (he : Binds p a x e) (hroot : e.read [] = 𝟘)
    (hfix : omegaHaarCompletion_reminimize p a x = x)
    (hg : Gains S e.bank) (hD : Gridded e) : HasGridProfile S p d x := by
  obtain ⟨v,hv⟩ := locate h
  refine ⟨placeSupported a d v e,?_,gains_prepend v _ (gains_select e.bank hg _ []),
    gridded_prepend _ v (gridded_select e _ [] hD)⟩
  intro w c
  rw [place_supported_formula]
  let recovered := (stripSuffix v (c::w)).bind (RegisterWordTransport.translate (childMask a d))
  change C p x (node d w,c.idx) = ofQ (match recovered with | none => 𝟘 | some u => e.read u)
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

open SuccessorRationalReduction

theorem seed_scale_ne (b : TreeN) : NonzeroScale (seedScale b) := by
  apply scale_mul
  · unfold NonzeroScale
    rw [← TreeQ.natCast_eq_ofZ]
    exact natCast_succ_ne_zero _
  · unfold NonzeroScale
    rw [← TreeQ.natCast_eq_ofZ]
    exact natCast_succ_ne_zero _

theorem gridded_seed (p : N) (b : TreeN) (c : Child (r248Arity b)) (d : OmegaHaarAnchorIndex)
    {S : TreeN → Prop} (hd : OmegaHaarAnchorLE (r249Base p b) d) (hb : S (width (r249Base p b))) :
    HasGridProfile S p d (r249Eta p b [c]) := by
  let A := closedSeedAmplitude b c
  obtain ⟨hp,he,hk⟩ := geometric_seed_grids b c
  apply gridded_transfer hd (geometricRoot b A) (seed_binds_at_base p b c)
  · exact geometric_root_read b A []
  · exact r249_eta_fixed p b [c]
  · exact gains_geometricRoot b A hb
  · exact ⟨seedScale b,𝟙,seed_scale_ne b,scale_one,hp,he,hk⟩

theorem actual_primitive_word_grid (p : N) (b : TreeN) (c : Child (r248Arity b))
    (d : OmegaHaarAnchorIndex) (xs : List OmegaHaarAnchorIndex) {S : TreeN → Prop}
    (hp : OmegaHaarAnchorLE (r249Base p b) d) (hq : OmegaHaarAnchorLE (r249Deep p b (TreeN.succ b) [c]) d)
    (hb : S (width (r249Base p b))) (hd : S (width (r249Deep p b (TreeN.succ b) [c])))
    (hc : ∀ a, InL a xs → OmegaHaarAnchorLE a d ∧ S (width a))
    (hS : ∀ m, S m → (natCast m : QStar) ≠ 𝟘) :
    HasGridProfile S p d (p3psWord p xs (rawDetail p b c)) := by
  have h := gridded_seed p b c d hp hb
  exact gridded_word xs hc hS (gridded_difference
    (gridded_projection hp hb hS (gridded_projection hq hd hS h))
    (gridded_projection hq hd hS (gridded_projection hp hb hS h)))

theorem grid_read_common_depth {p : N} {d : OmegaHaarAnchorIndex} {S : TreeN → Prop} {x : H p}
    (hx : HasGridProfile S p d x) :
    ∃ m D : TreeZ, NonzeroScale m ∧ NonzeroScale D ∧
      ∀ (v : SectorWord d) (j : Child (width d)), ∃ r : QStar,
        OnGrid (TreeQ.ofZ (wordFactor m m (j::v)*D)) r ∧ C p x (node d v,j.idx) = ofQ r := by
  obtain ⟨e,he,_,m,D,hm,hD,hp,hr,hk⟩ := hx
  refine ⟨m,D,hm,hD,?_⟩
  intro v j
  refine ⟨e.read (j::v),?_,he v j⟩
  have h := read_grid e.bank m m hp hr (j::v) _ e.out hk
  rw [word_factor,← TreeQ.ofZ_mul] at h
  exact h

end LocalStar.Rootless.ActualWordGrid
