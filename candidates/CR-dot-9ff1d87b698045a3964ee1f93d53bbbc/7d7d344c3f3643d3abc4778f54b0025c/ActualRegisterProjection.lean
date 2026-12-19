import WordRegisterTail

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless.ActualRegisterProjection
open WordRegisterTail RationalRecurrenceSummation SectorProjectedBoundary SectorRationalShellBinding

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "s" => TreeN.succ
local notation "z" => TreeN.zero
local notation "WQ" => omegaSectorCylinderWeight
local notation "S" => LocalStar.sumL
local notation "I" => omegaRealIncomingDrop
local notation "C" => r164EdgeCoord

theorem level_eq_cylinder (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) (w : Word (Child q)) :
    level q n f w = WQ q n * S (omegaSectorWords q n) (fun u => f (appL u w)) := by
  induction n generalizing f with
  | nil =>
    change f w = inv (𝟙 : QStar)*(f w+𝟘)
    rw [inv_one,one_mul,add_zero]
  | cons t n ih =>
    cases t
    change level q n (extend q f) w =
      WQ q (s n) * S (bindL (fun c => mapL (fun u => c::u) (omegaSectorWords q n)) (Child.enum q))
        (fun u => f (appL u w))
    rw [ih,sumL_bindL]
    have hsum : S (Child.enum q) (fun c => S (mapL (fun u => c::u) (omegaSectorWords q n))
        (fun u => f (appL u w))) =
      S (omegaSectorWords q n) (fun u => S (Child.enum q) (fun c => f (c::appL u w))) := by
      rw [sumL_congr (fun c _ => sectorSumMap (fun u => c::u) (omegaSectorWords q n)
        (fun u => f (appL u w)))]
      exact sumL_swap _ _ _
    rw [hsum]
    unfold extend average
    rw [sumL_mul_left,← mul_assoc]
    have hq' := ne_zero_of_pos hq
    have hh := omegaSectorCylinderWeight_step_right q hq n
    rw [← hh,mul_assoc (WQ q (s n)) (natCast q) (inv (natCast q)),mul_inv_cancel' hq',mul_one]

abbrev SectorWord (a : OmegaHaarAnchorIndex) := Word (Child (width a))

theorem input_incoming (p : N) (a : OmegaHaarAnchorIndex) (x : H p) (w : SectorWord a) (c : Child (width a)) :
    I (inputPotential p a x) (node a (c::w)) = C p x (node a w,c.idx) := by
  change I (inputPotential p a x) (omegaStep z (node a w) c.idx) = _
  rw [omegaRealIncomingDrop_step,r164EdgeCoord_drop,inputPotential,omegaPinnedRealRebase_edgeDrop]

theorem actual_shell_of_word_read (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (f : SectorWord a → QStar) (hf : ∀ w c, C p x (node a w,c.idx) = ofQ (f (c::w)))
    (w : SectorWord a) (n : TreeN) :
    shellDensity (width a) (node a w) (inputPotential p a x) n = ofQ (level (width a) (s n) f w) := by
  let q := width a
  let U := inputPotential p a x
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  rw [level_eq_cylinder q (s n) hq,ofQ_mul,← SComplex.sumRL_ofQ]
  unfold shellDensity SectorBoundaryCurrent.incomingShell
  apply congrArg (fun x => ofQ (WQ q (s n))*x)
  have he (v : SectorWord a) (c : Child q) :
      I U (omegaSelectedWordNode z (node a w) (c::v)) = ofQ (f (appL (c::v) w)) := by
    change I U (omegaSelectedWordNode z (node a w) (c::v)) = ofQ (f (c::appL v w))
    unfold node
    rw [← omegaSelectedWordNode_appL z a.root (c::v) w]
    exact (input_incoming p a x (appL v w) c).trans (hf (appL v w) c)
  rw [omegaRealSectorWords_succ_sum,omegaRealSectorWords_succ_sum]
  exact SComplex.sumRL_congr _ (fun v _ => SComplex.sumRL_congr _ (fun c _ => he v c))

def potentialName {a : OmegaHaarAnchorIndex} (f : SectorWord a → QStar) : SectorWord a → QStar
  | [] => 𝟘
  | c::w => potentialName f w + -f (c::w)

theorem input_potential_of_word_read (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (f : SectorWord a → QStar) (hf : ∀ w c, C p x (node a w,c.idx) = ofQ (f (c::w)))
    (w : SectorWord a) :
    inputPotential p a x (node a w) = ofQ (potentialName f w) := by
  induction w with
  | nil =>
    change (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p x) a.root).potential a.root = ofQ (𝟘 : QStar)
    rw [ofQ_zero,omegaPinnedRealRebase_gauge]
  | cons c w ih =>
    let U := inputPotential p a x
    have hh := (input_incoming p a x w c).trans (hf w c)
    have hstep := omegaRealIncomingDrop_step U (node a w) c.idx
    change I U (node a (c::w)) = U (node a w) + -U (node a (c::w)) at hstep
    rw [hh] at hstep
    change U (node a (c::w)) = ofQ (potentialName f w + -f (c::w))
    rw [ofQ_add,ofQ_neg,← ih,hstep,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem input_shell_decay (p : N) (a : OmegaHaarAnchorIndex) (x : H p) (w : SectorWord a) :
    TreeR.ConvergesTo (shellDensity (width a) (node a w) (inputPotential p a x)) 𝟘 := by
  apply finite_energy_shell_decay a.b (node a w) (inputPotential p a x) (omegaHaarCompletion_energy p x)
  intro n
  unfold inputPotential
  rw [omegaPinnedRealRebase_energyOn]
  exact (omegaHaarCompletion_energy_exact p x).1 _ ⟨_,omegaSectorLevelEdges_nodup _ _ _ _,rfl⟩

theorem child_constant (y : QStar) : (q : TreeN) → S (Child.enum q) (fun _ => y) = natCast q*y
  | [] => by change 𝟘 = 𝟘*y; rw [zero_mul]
  | c::q => by
    change S (appL (mapL (Child.incl c) (Child.enum q)) [Child.last c q]) (fun _ => y) =
      (𝟙 + natCast q)*y
    rw [sumL_appL,sectorSumMap,child_constant y q,right_distrib,one_mul]
    change natCast q*y+(y+𝟘) = y+natCast q*y
    rw [add_zero,add_comm]

theorem average_constant (q : TreeN) (hq : (natCast q : QStar) ≠ 𝟘) (y : QStar) :
    average q (fun _ => y) = y := by
  unfold average
  rw [child_constant,← mul_assoc,inv_mul_cancel' hq,one_mul]

theorem average_gain_lt_one (b : TreeN) (g : Child (s b) → QStar) (hg : ∀ c, g c < 𝟙) :
    average (s b) g < 𝟙 := by
  let q := s b
  have hp : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ b)
  have he (c : Child q) : 𝟘 < 𝟙 + -g c := by
    have hh := TOField.add_lt_add_left (𝟙 : QStar) (TOField.neg_lt_neg (hg c))
    rw [add_neg_cancel] at hh
    exact hh
  have hs : (𝟘 : QStar) < S (Child.enum q) (fun c => 𝟙 + -g c) :=
    sumL_pos (fun c _ => le_of_lt (he c)) (Child.mem_enum q (Child.last UnitChild.only b)) (ne_zero_of_pos (he (Child.last UnitChild.only b)))
  have ht := mul_pos (inv_pos hp) hs
  rw [sumL_add,child_constant,mul_one,sumL_neg,left_distrib,inv_mul_cancel' (ne_zero_of_pos hp),mul_neg] at ht
  change (𝟘 : QStar) < 𝟙 + -average q g at ht
  have hh := TOField.add_lt_add_left (average q g) ht
  rw [add_zero,add_comm (𝟙 : QStar),← add_assoc,add_neg_cancel,zero_add] at hh
  exact hh

structure Bank (A ι : Type) where
  ids : List ι
  r : ι → Word A → QStar
  gain : ι → A → QStar
  pull : A → (ι → QStar) → ι → QStar
  tri : WordTriangular gain r ids
  step : ∀ c k w, WordRead ids r k (c::w) = WordRead ids r (pull c k) w
  stable : ∀ i, InL i ids → ∀ c, gain i c < 𝟙

def Bank.read {A ι : Type} (d : Bank A ι) := WordRead d.ids d.r

abbrev Description (a : OmegaHaarAnchorIndex) (ι : Type) := Bank (Child (width a)) ι

def Description.meanPull {a : OmegaHaarAnchorIndex} {ι : Type} (d : Description a ι)
    (k : ι → QStar) (i : ι) : QStar :=
  average (width a) (fun c => d.pull c k i)

def Description.tail {a : OmegaHaarAnchorIndex} {ι : Type} (d : Description a ι) : (ι → QStar) → ι → QStar :=
  tailWeights (d.ids.map (fun i => average (width a) (d.gain i))) d.meanPull

theorem Description.tail_exact {a : OmegaHaarAnchorIndex} {ι : Type} (d : Description a ι)
    (k : ι → QStar) (w : SectorWord a) :
    rationalSum (d.ids.map (fun i => average (width a) (d.gain i)))
      (fun n => level (width a) (s n) (d.read k) w) = d.read (d.tail k) w := by
  apply tail_uses_same_registers
  exact extend_read_of_update (width a) d.ids d.r d.pull d.step

def Description.meanName {a : OmegaHaarAnchorIndex} {ι : Type} (d : Description a ι)
    (k : ι → QStar) (w : SectorWord a) : QStar :=
  potentialName (d.read k) w + -d.read (d.tail k) w

private theorem in_map_inv {α β : Type} {L : List α} {f : α → β} {t : β} (ht : InL t (L.map f)) :
    ∃ i, InL i L ∧ t = f i := by
  induction L with
  | nil => exact ht.elim
  | cons i L ih =>
    cases ht with
    | inl he => exact ⟨i,Or.inl rfl,he⟩
    | inr ht =>
      obtain ⟨j,hj,h⟩ := ih ht
      exact ⟨j,Or.inr hj,h⟩

theorem Description.mean_limit {a : OmegaHaarAnchorIndex} {ι : Type} (d : Description a ι)
    (p : N) (x : H p) (k : ι → QStar)
    (hx : ∀ w c, C p x (node a w,c.idx) = ofQ (d.read k (c::w))) (w : SectorWord a) :
    TreeR.ConvergesTo (inputMean p a x w) (ofQ (d.meanName k w)) := by
  let q := width a
  let U := inputPotential p a x
  let f := d.read k
  let e := fun n => level q (s n) f w
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  have hz := input_shell_decay p a x w
  have hs : ∀ n, shellDensity q (node a w) U n = ofQ (e n) :=
    actual_shell_of_word_read p a x f hx w
  rw [funext hs] at hz
  have hsum := exact_tail_converges q d.ids d.gain d.r d.tri
    (fun t ht => by
      obtain ⟨i,hi,he⟩ := in_map_inv ht
      rw [he]
      intro hzero
      exact TOField.ne_of_lt (average_gain_lt_one (s a.b) (d.gain i) (d.stable i hi))
        (eq_of_add_neg_eq_zero hzero).symm) k w hz
  change TreeR.ConvergesTo (fun n => ofQ (partialSum e n))
    (ofQ (rationalSum (d.ids.map (fun i => average (width a) (d.gain i))) (fun j => level (width a) (s j) (d.read k) w))) at hsum
  rw [d.tail_exact k w] at hsum
  have he : inputMean p a x w = fun n => ofQ (potentialName f w) + -ofQ (partialSum e n) := by
    funext n
    change SectorBoundaryCurrent.cylinderMean q (node a w) U n = _
    rw [exact_mean_from_shell q hq (node a w) U e hs n]
    exact congrArg (fun t => t + -ofQ (partialSum e n)) (input_potential_of_word_read p a x f hx w)
  rw [he,Description.meanName,ofQ_add,ofQ_neg]
  exact TreeR.converges_add (omegaRealConverges_constant _) (TreeR.converges_neg hsum)

theorem Description.mean_difference {a : OmegaHaarAnchorIndex} {ι : Type} (d : Description a ι)
    (k : ι → QStar) (c : Child (width a)) (w : SectorWord a) :
    d.meanName k w + -d.meanName k (c::w) =
      d.read k (c::w) + d.read (d.tail k) (c::w) + -d.read (d.tail k) w := by
  let A := PE.var z
  let B := PE.var TreeN.one
  let T := PE.var TreeN.two
  let D := PE.var (s TreeN.two)
  exact polyCheck_sound (lookup [potentialName (d.read k) w,d.read k (c::w),d.read (d.tail k) (c::w),
    d.read (d.tail k) w]) (show polyCheck ((A+ -D)+ -(A+ -B+ -T)) (B+T+ -D) = true from by decide +kernel)

end LocalStar.Rootless.ActualRegisterProjection
