import Phase3_0148.IntrinsicActualAdapter

open CSR CRing TField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground



local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "L" => p3csStep
local notation "r" => p3csEmitted
local notation "s" => p3iwAux
local notation "hld" => (fun z => p3daBinaryMode (oZ z) [p3daBinaryChild])
local notation "n2" => TreeN.succ TreeN.one
local notation "n3" => TreeN.succ n2
local notation "n4" => TreeN.succ n3
local notation "n5" => TreeN.succ n4
local notation "c" => TreeR.ofQ ((natCast n4 : QStar)*inv (natCast n5))
local notation "d" => TreeR.ofQ ((natCast n3 : QStar)*inv (natCast n5))
local notation "rt" => TreeR QStar
local notation "half" => IntrinsicLaneRead.exactHalf
local notation "del" => IntrinsicAuxHistory.delay

theorem p3ih_iter_commute (z : TreeZ) (m : TreeN) (x : H (oZ z)) :
    p3icIter z m (L z x) = L z (p3icIter z m x) := by
  induction m with
  | nil => rfl
  | cons u m ih =>
    change L z (p3icIter z m (L z x)) = L z (L z (p3icIter z m x))
    rw [ih]

theorem p3ih_iter_inlet_cross (z : TreeZ) (j m k : TreeN) :
    ip (oZ z) (r z j) (p3icIter z m (p3icInlet z (p3slSeed z) k)) = 𝟘 := by
  induction m generalizing k with
  | nil => exact p3iw_inlet_dark z _ (p3aw_primary_sector z j) k
  | cons u m ih =>
    cases k with
    | nil =>
      change ip (oZ z) (r z j) (L z (p3icIter z m (p3caBack z (p3slSeed z)))) = _
      rw [← p3ih_iter_commute,p3ca_step_back]
      exact p3iw_cross_orth z j m
    | cons v k =>
      change ip (oZ z) (r z j) (L z (p3icIter z m (p3caBack z (p3icInlet z (p3slSeed z) k)))) = _
      rw [← p3ih_iter_commute,p3ca_step_back]
      exact ih k

theorem p3ih_iter_emit (z : TreeZ) (m : TreeN) :
    p3icIter z m (r z TreeN.zero) = r z m := by
  induction m with
  | nil => rfl
  | cons u m ih =>
    change L z (p3icIter z m (r z TreeN.zero)) = r z (u::m)
    rw [ih,p3cs_actual_shift]
    cases u
    rfl

theorem p3ih_hold_orbit (z : TreeZ) (m : TreeN) :
    p3icIter z (TreeN.succ m) (hld z) =
      r169Frame (oZ z) (p3icIter z m (hld z)) (r z m) c d := by
  have hp (x y : H (oZ z)) : p3icIter z m (r169Frame (oZ z) x y c d) =
      r169Frame (oZ z) (p3icIter z m x) (p3icIter z m y) c d := by
    induction m with
    | nil => rfl
    | cons u m ih =>
      change L z (p3icIter z m (r169Frame (oZ z) x y c d)) =
        r169Frame (oZ z) (L z (p3icIter z m x)) (L z (p3icIter z m y)) c d
      rw [ih]
      exact p3tb_linear_frame (oZ z) (L z) _ _ _ _ (p3ca_step_add z) (p3ca_step_scale z)
  change L z (p3icIter z m (hld z)) = _
  rw [← p3ih_iter_commute,p3ca_actual_h,hp,p3ih_iter_emit]

theorem p3ih_held_aux_dark (z : TreeZ) (j m : TreeN) :
    ip (oZ z) (s z j) (p3icIter z m (hld z)) = 𝟘 := by
  induction m with
  | nil =>
    change ip (oZ z) (s z j) (hld z) = 𝟘
    rw [omegaHaarCompletion_pair_comm]
    exact p3aw_sector_held_orth z _ (p3iw_aux_sector z j)
  | cons u m ih =>
    cases u
    change ip (oZ z) (s z j) (p3icIter z (TreeN.succ m) (hld z)) = _
    rw [p3ih_hold_orbit,r169Frame_pair_right,ih,omegaHaarCompletion_pair_comm _ (s z j),
      p3iw_cross_orth,mul_zero,mul_zero,add_zero]

theorem p3ih_held_head (z : TreeZ) (m : TreeN) :
    ip (oZ z) (r z TreeN.zero) (p3icIter z (TreeN.succ m) (hld z)) = d * p3icPow c m := by
  induction m with
  | nil =>
    rw [p3ih_hold_orbit,r169Frame_pair_right]
    change c * ip (oZ z) (r z TreeN.zero) (hld z) +
      d * ip (oZ z) (r z TreeN.zero) (r z TreeN.zero) = d*𝟙
    rw [p3ra_r_h,p3cs_emitted_unit,mul_zero,zero_add]
  | cons u m ih =>
    cases u
    change ip (oZ z) (r z TreeN.zero) (p3icIter z (TreeN.succ (TreeN.succ m)) (hld z)) =
      d * (c*p3icPow c m)
    rw [p3ih_hold_orbit,r169Frame_pair_right,ih,omegaHaarCompletion_pair_comm _ (r z TreeN.zero),
      p3cs_emitted_orthogonal z _ _ (by intro h; cases h),mul_zero,add_zero,
      ← mul_assoc, mul_comm c d,mul_assoc]

theorem p3ih_completed_spoof (z : TreeZ) (lag : TreeN) :
    ∃ V : H (oZ z), ip (oZ z) V V = 𝟙 ∧
      (∀ w : H (oZ z), p3slSector z w → ip (oZ z) w V = 𝟘) ∧
      (∀ j m : TreeN, ip (oZ z) (r z j) (p3icIter z m V) = 𝟘) ∧
      ∀ m : TreeN, ip (oZ z) (p3slSeed z) (p3icIter z (TreeN.succ m) V) =
        IntrinsicAuxHistory.auxInput lag (fun j => d * p3icPow c j) m := by
  let sgn := IntrinsicAuxHistory.phase lag
  have hu := p3iw_unit z
  have ho := p3iw_orth z
  obtain ⟨V,hV,he⟩ := p3ic_complete_actual_inlet z (p3slSeed z) sgn hu ho
  refine ⟨V,p3ic_energy_one _ _ _ hu ho V hV, ?_, ?_, ?_⟩
  · intro w hw
    apply p3ic_outside_orth _ _ _ _ _ hV
    exact p3iw_inlet_dark z w hw
  · intro j m
    cases m with
    | nil =>
      apply p3ic_outside_orth _ _ _ _ _ hV
      exact p3ih_iter_inlet_cross z j TreeN.zero
    | cons u m =>
      cases u
      change ip (oZ z) (r z j) (p3icIter z (TreeN.succ m) V) = _
      rw [p3ic_pair_left_inlet]
      apply p3ic_outside_orth _ _ _ _ _ hV
      intro k
      rw [← p3ic_pair_left_inlet]
      exact p3ih_iter_inlet_cross z j (TreeN.succ m) k
  · intro m
    rw [p3ic_pair_left_inlet,he]
    rfl

theorem p3ih_cell_delay (z : TreeZ) (v : TreeN → H (oZ z))
    (hv : ∀ j, L z (v j) = v (TreeN.succ j)) (x : H (oZ z))
    (hx : ∀ j, ip (oZ z) (v j) x = 𝟘) (stream : TreeN → rt)
    (hs : ∀ m, ip (oZ z) (v TreeN.zero) (p3icIter z (TreeN.succ m) x) = stream m) (m j : TreeN) :
    ip (oZ z) (v j) (p3icIter z (TreeN.succ m) x) = del stream j m := by
  induction j generalizing m with
  | nil => exact hs m
  | cons u j ih =>
    cases u
    cases m with
    | nil =>
      change ip (oZ z) (v (TreeN.succ j)) (L z x) = 𝟘
      rw [← hv,p3cs_step_pair]
      exact hx j
    | cons u m =>
      cases u
      change ip (oZ z) (v (TreeN.succ j)) (L z (p3icIter z (TreeN.succ m) x)) = del stream j m
      rw [← hv,p3cs_step_pair]
      exact ih m

theorem p3ih_delay_shift {A : Type} [CRing A] (e : TreeN → A)
    (j K t : TreeN) : del e (j+K) (j+t) = del e K t := by
  induction j with
  | nil => rfl
  | cons u j ih => exact ih

theorem p3ih_delay_shift_head {A : Type} [CRing A] (e : TreeN → A)
    (j t : TreeN) :
    del e j (j+t) = e t := by
  rw [TreeN.add_comm j t,IntrinsicAuxHistory.delay_after]

def p3ihPair (z : TreeZ) (K j : TreeN) (x : H (oZ z)) : rt × rt :=
  (ip (oZ z) (IntrinsicLaneRead.mixed (p3iwBank z) half K false j) x,
   ip (oZ z) (IntrinsicLaneRead.mixed (p3iwBank z) half K true j) x)

theorem p3ih_pair_formula (z : TreeZ) (K j : TreeN) (x : H (oZ z)) :
    p3ihPair z K j x =
      IntrinsicAuxHistory.mainPair half
        (ip (oZ z) (r z j) x + ip (oZ z) (s z j) x)
        (ip (oZ z) (r z (j+K)) x + -ip (oZ z) (s z (j+K)) x) := by
  unfold p3ihPair IntrinsicAuxHistory.mainPair
  rw [IntrinsicLaneRead.mixed_coefficient,IntrinsicLaneRead.mixed_coefficient]
  simp only [p3iwBank,Bool.false_eq_true,ite_false,ite_true]

theorem p3ih_all_cells (z : TreeZ) (lag : TreeN) :
    ∃ V : H (oZ z), ip (oZ z) V V = 𝟙 ∧
      (∀ w : H (oZ z), p3slSector z w → ip (oZ z) w V = 𝟘) ∧
      ∀ m j : TreeN,
        IntrinsicAuxHistory.read (p3ihPair z (TreeN.succ lag) j (p3icIter z (TreeN.succ m) V)) =
        IntrinsicAuxHistory.read (p3ihPair z (TreeN.succ lag) j (p3icIter z (TreeN.succ m) (hld z))) := by
  obtain ⟨V,hV,hDark,hMain,hEnt⟩ := p3ih_completed_spoof z lag
  refine ⟨V,hV,hDark,?_⟩
  let e := fun j : TreeN => d * p3icPow c j
  let f := IntrinsicAuxHistory.auxInput lag e
  have hh (m j : TreeN) : ip (oZ z) (r z j) (p3icIter z (TreeN.succ m) (hld z)) = del e j m := by
    exact p3ih_cell_delay z (r z) (p3cs_actual_shift z) (hld z)
      (fun k => (omegaHaarCompletion_pair_comm _ _ _).trans (p3ra_emitted_held_orth z k))
      e (p3ih_held_head z) m j
  have haux (m j : TreeN) : ip (oZ z) (s z j) (p3icIter z (TreeN.succ m) V) = del f j m := by
    exact p3ih_cell_delay z (s z) (p3iw_aux_shift z) V
      (fun k => hDark _ (p3iw_aux_sector z k)) f hEnt m j
  intro m j
  rw [p3ih_pair_formula,p3ih_pair_formula,hMain,hMain,p3ih_held_aux_dark,p3ih_held_aux_dark,
    haux,haux,hh,hh]
  simp only [zero_add,add_zero,neg_zero]
  rcases TreeN.le_or_lt j m with h | h
  · obtain ⟨t,ht⟩ := TreeN.exists_of_le h
    rw [ht,p3ih_delay_shift_head,p3ih_delay_shift_head,p3ih_delay_shift,p3ih_delay_shift]
    have he (a b : rt) : IntrinsicAuxHistory.mainPair half a (-b) =
        IntrinsicAuxHistory.auxPair half a b := by
      unfold IntrinsicAuxHistory.mainPair IntrinsicAuxHistory.auxPair
      rw [neg_neg]
    rw [he]
    exact IntrinsicAuxHistory.entry_read half lag e t
  · have hb : TreeN.PathLT m (j+TreeN.succ lag) := TreeN.lt_of_lt_of_le h (TreeN.le_add j _)
    rw [IntrinsicAuxHistory.delay_before _ _ _ h,IntrinsicAuxHistory.delay_before _ _ _ h,
      IntrinsicAuxHistory.delay_before _ _ _ hb,IntrinsicAuxHistory.delay_before _ _ _ hb,
      neg_zero]

theorem p3ih_all_finite_effects (z : TreeZ) (lag : TreeN) :
    ∃ V : H (oZ z), ip (oZ z) V V = 𝟙 ∧
      (∀ w : H (oZ z), p3slSector z w → ip (oZ z) w V = 𝟘) ∧
      ∀ (m n : TreeN) (label : Bool),
        ip (oZ z) (p3icIter z (TreeN.succ m) V)
          (p3iwRead z (TreeN.succ lag) label n (p3icIter z (TreeN.succ m) V)) =
        ip (oZ z) (p3icIter z (TreeN.succ m) (hld z))
          (p3iwRead z (TreeN.succ lag) label n (p3icIter z (TreeN.succ m) (hld z))) := by
  obtain ⟨V,hV,hDark,hCell⟩ := p3ih_all_cells z lag
  refine ⟨V,hV,hDark,?_⟩
  intro m n label
  unfold p3iwRead
  rw [IntrinsicLaneRead.effect_read,IntrinsicLaneRead.effect_read]
  induction n with
  | nil => simp only [IntrinsicLaneRead.squareSum]
  | cons u n ih =>
    simp only [IntrinsicLaneRead.squareSum,ih]
    cases label
    · have h := congrArg Prod.fst (hCell m n)
      simp only [IntrinsicAuxHistory.read,p3ihPair] at h
      rw [h]
    · have h := congrArg Prod.snd (hCell m n)
      simp only [IntrinsicAuxHistory.read,p3ihPair] at h
      rw [h]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3ih_iter_inlet_cross
#print axioms LocalStar.Rootless.p3ih_held_head
#print axioms LocalStar.Rootless.p3ih_completed_spoof
#print axioms LocalStar.Rootless.p3ih_cell_delay

#print axioms LocalStar.Rootless.p3ih_all_cells
#print axioms LocalStar.Rootless.p3ih_all_finite_effects
