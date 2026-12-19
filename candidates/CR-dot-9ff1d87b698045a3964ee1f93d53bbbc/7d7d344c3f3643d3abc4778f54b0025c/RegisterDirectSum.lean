import RegisterPrefixMask

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RegisterDirectSum
open ActualRegisterProjection WordRegisterTail RegisterCutUpdate RegisterPrefixMask

local notation "S" => LocalStar.sumL

theorem block_eval {A I J : Type} (L : List I) (M : List J)
    (r : I → Word A → QStar) (t : J → Word A → QStar) (k : I ⊕ J → QStar) (w : Word A) :
    WordRead (appL (mapL Sum.inl L) (mapL Sum.inr M)) (Sum.elim r t) k w =
      WordRead L r (fun i => k (Sum.inl i)) w + WordRead M t (fun i => k (Sum.inr i)) w := by
  unfold WordRead
  rw [sumL_appL,sectorSumMap,sectorSumMap]
  rfl

theorem right_eval {A I J : Type} (M : List J)
    (r : I → Word A → QStar) (t : J → Word A → QStar) (k : I ⊕ J → QStar) (w : Word A) :
    WordRead (mapL Sum.inr M) (Sum.elim r t) k w = WordRead M t (fun i => k (Sum.inr i)) w :=
  sectorSumMap _ _ _

private theorem right_tri {A I J : Type}
    (r : I → Word A → QStar) (t : J → Word A → QStar)
    (g : I → A → QStar) (h : J → A → QStar)
    (M : List J) (ht : WordTriangular h t M) :
    WordTriangular (Sum.elim g h) (Sum.elim r t) (mapL Sum.inr M) := by
  induction M with
  | nil => exact trivial
  | cons i M ih =>
    obtain ⟨hl,b,hb⟩ := ht
    refine ⟨ih hl,⟨fun c => Sum.elim (fun _ => 𝟘) (b c),?_⟩⟩
    intro c w
    change t i (c::w) = h i c*t i w +
      WordRead (mapL Sum.inr M) (Sum.elim r t) (Sum.elim (fun _ => 𝟘) (b c)) w
    rw [right_eval]
    exact hb c w

theorem block_tri {A I J : Type}
    (r : I → Word A → QStar) (t : J → Word A → QStar)
    (g : I → A → QStar) (h : J → A → QStar)
    (L : List I) (M : List J) (hl : WordTriangular g r L) (hm : WordTriangular h t M) :
    WordTriangular (Sum.elim g h) (Sum.elim r t) (appL (mapL Sum.inl L) (mapL Sum.inr M)) := by
  induction L with
  | nil => exact right_tri r t g h M hm
  | cons i L ih =>
    obtain ⟨hl,b,hb⟩ := hl
    refine ⟨ih hl,⟨fun c => Sum.elim (b c) (fun _ => 𝟘),?_⟩⟩
    intro c w
    change r i (c::w) = g i c*r i w +
      WordRead (appL (mapL Sum.inl L) (mapL Sum.inr M)) (Sum.elim r t) (Sum.elim (b c) (fun _ => 𝟘)) w
    rw [block_eval]
    have hz : WordRead M t (fun _ => 𝟘) w = 𝟘 :=
      sumL_eq_zero (fun i _ => zero_mul (t i w))
    change _ = _ + (WordRead L r (b c) w + WordRead M t (fun _ => 𝟘) w)
    rw [hz,add_zero]
    exact hb c w

def block {A I J : Type} (d : Bank A I) (e : Bank A J) : Bank A (I ⊕ J) where
  ids := appL (mapL Sum.inl d.ids) (mapL Sum.inr e.ids)
  r := Sum.elim d.r e.r
  gain := Sum.elim d.gain e.gain
  pull c k := Sum.elim (d.pull c (fun i => k (Sum.inl i))) (e.pull c (fun i => k (Sum.inr i)))
  tri := block_tri d.r e.r d.gain e.gain d.ids e.ids d.tri e.tri
  step := by
    intro c k w
    rw [block_eval,block_eval]
    change d.read (fun i => k (Sum.inl i)) (c::w)+e.read (fun i => k (Sum.inr i)) (c::w) =
      d.read (d.pull c (fun i => k (Sum.inl i))) w+e.read (e.pull c (fun i => k (Sum.inr i))) w
    unfold Bank.read
    rw [d.step,e.step]
  stable := by
    intro i hi c
    cases LocalStar.inL_appL_cases _ _ hi with
    | inl h =>
      obtain ⟨j,hj,he⟩ := inL_mapL_inv h
      rw [he]
      exact d.stable j hj c
    | inr h =>
      obtain ⟨j,hj,he⟩ := inL_mapL_inv h
      rw [he]
      exact e.stable j hj c

theorem block_read {A I J : Type} (d : Bank A I) (e : Bank A J)
    (u : I → QStar) (v : J → QStar) (w : Word A) :
    (block d e).read (Sum.elim u v) w = d.read u w + e.read v w :=
  block_eval d.ids e.ids d.r e.r _ w

def linComb {A : Type} (d e : NamedProfile A) (u v : QStar) : NamedProfile A :=
  ⟨_,block d.bank e.bank,Sum.elim (fun i => u*d.out i) (fun i => v*e.out i)⟩

theorem linComb_read {A : Type} (d e : NamedProfile A) (u v : QStar) (w : Word A) :
    (linComb d e u v).read w = u*d.read w + v*e.read w := by
  change (block d.bank e.bank).read (Sum.elim (fun i => u*d.out i) (fun i => v*e.out i)) w = _
  rw [block_read,read_scale,read_scale]
  rfl

end LocalStar.Rootless.RegisterDirectSum
