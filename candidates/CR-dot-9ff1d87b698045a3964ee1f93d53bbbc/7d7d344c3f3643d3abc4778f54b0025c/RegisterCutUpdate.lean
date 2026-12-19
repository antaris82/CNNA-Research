import ActualRegisterProjection

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless.RegisterCutUpdate
open WordRegisterTail ActualRegisterProjection SectorProjectedBoundary

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r164EdgeCoord
local notation "S" => LocalStar.sumL
local notation "U" => Sum.inl ()
local notation "V" => Sum.inr

theorem read_add {A ι : Type} (d : Bank A ι) (k l : ι → QStar) (w : Word A) :
    d.read (fun i => k i+l i) w = d.read k w + d.read l w := by
  unfold Bank.read WordRead
  rw [sumL_congr (fun i _ => right_distrib (k i) (l i) (d.r i w)),sumL_add]

theorem read_scale {A ι : Type} (d : Bank A ι) (t : QStar) (k : ι → QStar) (w : Word A) :
    d.read (fun i => t*k i) w = t*d.read k w := by
  unfold Bank.read WordRead
  rw [← sumL_mul_left]
  exact sumL_congr (fun i _ => mul_assoc _ _ _)

theorem read_zero {A ι : Type} (d : Bank A ι) (w : Word A) :
    d.read (fun _ => 𝟘) w = 𝟘 := by
  exact sumL_eq_zero (fun i _ => zero_mul (d.r i w))

theorem read_neg {A ι : Type} (d : Bank A ι) (k : ι → QStar) (w : Word A) :
    d.read (fun i => -k i) w = -(d.read k w) := by
  unfold Bank.read WordRead
  rw [← sumL_neg]
  exact sumL_congr (fun i _ => neg_mul _ _)

def extendedRead {A ι : Type} (d : Bank A ι) (e : Word A → QStar) : Unit ⊕ ι → Word A → QStar :=
  Sum.elim (fun _ => e) d.r

def extendedGain {A ι : Type} (d : Bank A ι) (γ : A → QStar) : Unit ⊕ ι → A → QStar :=
  Sum.elim (fun _ => γ) d.gain

theorem extended_read_tail {A ι : Type} (d : Bank A ι) (e : Word A → QStar)
    (L : List ι) (k : Unit ⊕ ι → QStar) (w : Word A) :
    WordRead (mapL V L) (extendedRead d e) k w = WordRead L d.r (fun i => k (V i)) w :=
  sectorSumMap _ _ _

private theorem extended_tail_tri {A ι : Type} (d : Bank A ι) (e : Word A → QStar) (γ : A → QStar)
    (L : List ι) (ht : WordTriangular d.gain d.r L) :
    WordTriangular (extendedGain d γ) (extendedRead d e) (mapL V L) := by
  induction L with
  | nil => exact trivial
  | cons i L ih =>
    obtain ⟨hl,b,hb⟩ := ht
    refine ⟨ih hl,⟨fun c => Sum.elim (fun _ => 𝟘) (b c),?_⟩⟩
    intro c w
    change d.r i (c::w) = d.gain i c*d.r i w +
      WordRead (mapL V L) (extendedRead d e) (Sum.elim (fun _ => 𝟘) (b c)) w
    rw [extended_read_tail]
    exact hb c w

def extendFront {A ι : Type} (d : Bank A ι) (e : Word A → QStar) (γ : A → QStar)
    (b : A → ι → QStar)
    (he : ∀ c w, e (c::w) = γ c*e w+d.read (b c) w)
    (hg : ∀ c, γ c < 𝟙) : Bank A (Unit ⊕ ι) where
  ids := U :: mapL V d.ids
  r := extendedRead d e
  gain := extendedGain d γ
  pull c k := Sum.elim (fun _ => k U*γ c) (fun i => k U*b c i + d.pull c (fun j => k (V j)) i)
  tri := by
    refine ⟨extended_tail_tri d e γ d.ids d.tri,⟨fun c => Sum.elim (fun _ => 𝟘) (b c),?_⟩⟩
    intro c w
    change e (c::w) = γ c*e w+WordRead (mapL V d.ids) (extendedRead d e) (Sum.elim (fun _ => 𝟘) (b c)) w
    rw [extended_read_tail]
    exact he c w
  step := by
    intro c k w
    change k U*e (c::w) + WordRead (mapL V d.ids) (extendedRead d e) k (c::w) =
      (k U*γ c)*e w + WordRead (mapL V d.ids) (extendedRead d e)
        (Sum.elim (fun _ => k U*γ c) (fun i => k U*b c i+d.pull c (fun j => k (V j)) i)) w
    rw [extended_read_tail,extended_read_tail,he]
    change k U*(γ c*e w+d.read (b c) w) + d.read (fun i => k (V i)) (c::w) =
      (k U*γ c)*e w + d.read (fun i => k U*b c i+d.pull c (fun j => k (V j)) i) w
    have hh : d.read (fun i => k (V i)) (c::w) = d.read (d.pull c (fun j => k (V j))) w := d.step c _ w
    rw [read_add,read_scale,hh,left_distrib,mul_assoc,add_assoc]
  stable := by
    intro i hi c
    cases hi with
    | inl he =>
      rw [he]
      exact hg c
    | inr ht =>
      obtain ⟨j,hj,h⟩ := inL_mapL_inv ht
      rw [h]
      exact d.stable j hj c

theorem extendFront_eval {A ι : Type} (d : Bank A ι) (e : Word A → QStar) (γ : A → QStar)
    (b : A → ι → QStar) (he : ∀ c w, e (c::w) = γ c*e w+d.read (b c) w)
    (hg : ∀ c, γ c < 𝟙) (u : QStar) (k : ι → QStar) (w : Word A) :
    (extendFront d e γ b he hg).read (Sum.elim (fun _ => u) k) w = u*e w+d.read k w := by
  change u*e w + WordRead (mapL V d.ids) (extendedRead d e) (Sum.elim (fun _ => u) k) w = _
  rw [extended_read_tail]
  rfl

def projectedFeed {a : OmegaHaarAnchorIndex} {ι : Type} (d : Description a ι) (k : ι → QStar)
    (c : Child (width a)) (i : ι) : QStar :=
  (inv (natCast (width a))*(natCast (width a)+ -𝟙)) *
    (d.pull c k i + d.pull c (d.tail k) i + -d.tail k i)

theorem reciprocal_width_lt_one (a : OmegaHaarAnchorIndex) :
    (inv (natCast (width a)) : QStar) < 𝟙 := by
  have hp := omegaHaarBranching_sub_one_pos a.b
  change (𝟘 : QStar) < natCast (width a) + -𝟙 at hp
  have ht := TOField.add_lt_add_left (𝟙 : QStar) hp
  rw [add_zero,add_comm (𝟙 : QStar),add_assoc,neg_add_cancel,add_zero] at ht
  have hh := inv_lt_inv (zero_lt_one (K := QStar)) ht
  rw [inv_one] at hh
  exact hh

theorem projected_step {a : OmegaHaarAnchorIndex} {ι : Type} (d : Description a ι) (k : ι → QStar)
    (c : Child (width a)) (w : SectorWord a) :
    rationalIncoming a (d.meanName k) (c::w) = inv (natCast (width a))*rationalIncoming a (d.meanName k) w +
      d.read (projectedFeed d k c) w := by
  change inv (natCast (width a))*(rationalIncoming a (d.meanName k) w+
    (natCast (width a)+ -𝟙)*(d.meanName k w + -d.meanName k (c::w))) = _
  have hk : d.read k (c::w) = d.read (d.pull c k) w := d.step c k w
  have ht : d.read (d.tail k) (c::w) = d.read (d.pull c (d.tail k)) w := d.step c (d.tail k) w
  unfold projectedFeed
  rw [d.mean_difference,read_scale,read_add,read_add,read_neg,hk,ht,left_distrib,mul_assoc]

def cutExtension {a : OmegaHaarAnchorIndex} {ι : Type} (d : Description a ι) (k : ι → QStar) :
    Description a (Unit ⊕ ι) :=
  extendFront d (rationalIncoming a (d.meanName k)) (fun _ => inv (natCast (width a))) (projectedFeed d k)
    (projected_step d k) (fun _ => reciprocal_width_lt_one a)

theorem actual_projected_has_registers {a : OmegaHaarAnchorIndex} {ι : Type} (d : Description a ι)
    (p : N) (x : H p) (k : ι → QStar)
    (hx : ∀ w c, C p x (node a w,c.idx) = ofQ (d.read k (c::w))) (w : SectorWord a) (c : Child (width a)) :
    C p (omegaHaarCompletion_reminimize p a x) (node a w,c.idx) =
      ofQ ((cutExtension d k).read (Sum.elim (fun _ => 𝟙) (fun _ => 𝟘)) (c::w)) := by
  rw [actual_rational_edge p a x (d.meanName k) (d.mean_limit p x k hx)]
  apply congrArg ofQ
  unfold cutExtension
  rw [extendFront_eval,read_zero,one_mul,add_zero]

theorem actual_reflected_has_registers {a : OmegaHaarAnchorIndex} {ι : Type} (d : Description a ι)
    (p : N) (x : H p) (k : ι → QStar)
    (hx : ∀ w c, C p x (node a w,c.idx) = ofQ (d.read k (c::w))) (w : SectorWord a) (c : Child (width a)) :
    C p (omegaHaarCompletion_reflection p a x) (node a w,c.idx) =
      ofQ ((cutExtension d k).read (Sum.elim (fun _ => 𝟙+𝟙) (fun i => -k i)) (c::w)) := by
  have hh := actual_rational_edge p a x (d.meanName k) (d.mean_limit p x k hx) w c
  have hr := hx w c
  unfold r164EdgeCoord at hh hr ⊢
  rw [omegaHaarCompletion_reflection,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_left,hh,hr,cutExtension,extendFront_eval,read_neg,
    ofQ_add,ofQ_mul,ofQ_neg]
  rfl

end LocalStar.Rootless.RegisterCutUpdate
