import NativeCollectiveCompetitionDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless C102
open CNNA.PaperFCutCompetition CNNA.PaperFCollectiveCompetition
namespace CNNA.PaperFBlindAccess

local notation "Q" => QStar
local notation "Ch" k => Child (r248Arity k)
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero

abbrev ChoiceAt (k : TreeN) := (Ch k) × TreeN
abbrev History (k : TreeN) := List (ChoiceAt k × Q)
abbrev Policy (k : TreeN) := History k → ChoiceAt k

def advance (k : TreeN) (choose : Policy k) (v : Coeff × History k) : Coeff × History k :=
  let c := choose v.2
  (damp k c.1 v.1 c.2,(c,v.1 c.1.idx)::v.2)

def run (k : TreeN) (choose : Policy k) (A : Coeff) : TreeN → Coeff × History k
  | [] => (A,[])
  | _::n => advance k choose (run k choose A n)

def blind (k : TreeN) (D : Coeff) (h : History k) : Prop :=
  ∀ r ∈ h, D r.1.1.idx = 𝟘

theorem shift (k : TreeN) (j : Ch k) (A D : Coeff) (n : TreeN) (h : D j.idx = 𝟘) :
    damp k j (aadd A D) n = aadd (damp k j A n) D := by
  funext i
  unfold damp remove aadd ascale
  dsimp only
  rw [h,add_zero,add_assoc (A i) (D i),add_comm (D i),← add_assoc,add_assoc,
    add_comm (D i),← add_assoc]

theorem forward (k : TreeN) (choose : Policy k) (A D : Coeff) (n : TreeN)
    (h : blind k D (run k choose A n).2) :
    run k choose (aadd A D) n = (aadd (run k choose A n).1 D,(run k choose A n).2) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    let v := run k choose A n
    let c := choose v.2
    change blind k D ((c,v.1 c.1.idx)::v.2) at h
    have hz : D c.1.idx = 𝟘 := h (c,v.1 c.1.idx) (List.Mem.head _)
    have ht : blind k D v.2 := fun r hr => h r (List.Mem.tail _ hr)
    rw [run,run,ih ht]
    change (damp k c.1 (aadd v.1 D) c.2,(c,v.1 c.1.idx + D c.1.idx)::v.2) =
      (aadd (damp k c.1 v.1 c.2) D,(c,v.1 c.1.idx)::v.2)
    rw [shift k _ _ _ _ hz,hz,add_zero]

theorem reverse (k : TreeN) (choose : Policy k) (A D : Coeff) (n : TreeN)
    (h : (run k choose (aadd A D) n).2 = (run k choose A n).2) :
    blind k D (run k choose A n).2 := by
  induction n with
  | nil =>
    intro r hr
    cases hr
  | cons u n ih =>
    let v := run k choose A n
    let c := choose v.2
    simp only [run,advance] at h
    have ht := ih (List.cons.inj h).2
    rw [forward k choose A D n ht] at h
    have he := congrArg Prod.snd (List.cons.inj h).1
    change v.1 c.1.idx + D c.1.idx = v.1 c.1.idx at he
    have hz : D c.1.idx = 𝟘 := CRing.add_left_cancel (he.trans (add_zero _).symm)
    change blind k D ((c,v.1 c.1.idx)::v.2)
    intro r hr
    cases hr with
    | head => exact hz
    | tail _ hr => exact ht _ hr

theorem history_iff (k : TreeN) (choose : Policy k) (A D : Coeff) (n : TreeN) :
    (run k choose (aadd A D) n).2 = (run k choose A n).2 ↔ blind k D (run k choose A n).2 :=
  ⟨reverse k choose A D n,fun h => by rw [forward k choose A D n h]⟩

theorem combined_balanced (k : TreeN) (A D : Coeff)
    (hA : balanced k A) (hD : balanced k D) : balanced k (aadd A D) := by
  unfold balanced aadd at *
  rw [FinSum.sumC_add,hA,hD,add_zero]

theorem run_balanced (k : TreeN) (choose : Policy k) (A : Coeff)
    (hA : balanced k A) (n : TreeN) : balanced k (run k choose A n).1 := by
  induction n with
  | nil => exact hA
  | cons u n ih => exact damp_balanced k _ _ ih _

def outgoing (p : N) (k : TreeN) (e : ChoiceAt k × Q) : H p :=
  omegaHaarCompletion_scale p (ofQ e.2)
    (cl104Tail p cl104WitnessSite cl104WitnessChild k e.1.2)

theorem latest (p : N) (k : TreeN) (choose : Policy k) (A : Coeff)
    (hA : balanced k A) (n : TreeN) :
    let v := run k choose A n
    let j := (choose v.2).1
    let m := (choose v.2).2
    ofQ (v.1 j.idx) = sample p k v.1 j ∧
    (run k choose A (s n)).2.map (outgoing p k) =
      radiation p k j v.1 m :: v.2.map (outgoing p k) ∧
    omegaHaarCompletion_energy p (r249Block p k [] (run k choose A (s n)).1) +
      omegaHaarCompletion_energy p (radiation p k j v.1 m) =
        omegaHaarCompletion_energy p (r249Block p k [] v.1) := by
  have hb := run_balanced k choose A hA n
  exact ⟨(sample_eq p k _ hb _).symm,rfl,actual_balance p k _ _ hb _⟩

theorem same_radiation (p : N) (k : TreeN) (choose : Policy k) (A D : Coeff)
    (n : TreeN) (h : blind k D (run k choose A n).2) :
    (run k choose (aadd A D) n).2.map (outgoing p k) =
    (run k choose A n).2.map (outgoing p k) :=
  congrArg (List.map (outgoing p k)) ((history_iff k choose A D n).2 h)

theorem residual_read (p : N) (k : TreeN) (choose : Policy k) (A D : Coeff)
    (hA : balanced k A) (hD : balanced k D) (n : TreeN)
    (h : blind k D (run k choose A n).2) (j : Ch k) :
    sample p k (run k choose (aadd A D) n).1 j =
      sample p k (run k choose A n).1 j + ofQ (D j.idx) := by
  rw [sample_eq p k _ (run_balanced k choose _ (combined_balanced k A D hA hD) n),
    sample_eq p k _ (run_balanced k choose A hA n),forward k choose A D n h,← ofQ_add]
  rfl

abbrev visited (k : TreeN) (h : History k) (j : Ch k) : Prop :=
  j ∈ h.map (fun r => r.1.1)

theorem visit_zero (k : TreeN) (h : History k) (D : Coeff) (hz : blind k D h)
    (j : Ch k) (hj : visited k h j) : D j.idx = 𝟘 := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hj
  rw [← he]
  exact hz r hr

theorem full_recovery (k : TreeN) (h : History k) (D : Coeff) (hD : balanced k D)
    (hz : blind k D h)
    (hc : ∀ i j : Ch k, i ≠ j → visited k h i ∨ visited k h j) :
    ∀ j : Ch k, D j.idx = 𝟘 := by
  intro j
  by_cases hv : visited k h j
  · exact visit_zero k h D hz j hv
  have he : FinSum.sumC (r248Arity k) (fun i => D i.idx) =
      FinSum.sumC (r248Arity k) (FinSum.delta j (D j.idx)) := by
    apply FinSum.sumC_congr
    intro i
    by_cases hi : i = j
    · rw [hi,FinSum.delta_self]
    rw [FinSum.delta_ne _ hi]
    exact visit_zero k h D hz i ((hc i j hi).resolve_right hv)
  rw [FinSum.sumC_delta] at he
  exact he.symm.trans hD

def pair (k : TreeN) (i j : Ch k) (q : Q) : Coeff :=
  omegaFiniteSectorAmplitudeExtend k (fun t => FinSum.delta i q t + FinSum.delta j (-q) t)

theorem pair_at (k : TreeN) (i j t : Ch k) (q : Q) :
    pair k i j q t.idx = FinSum.delta i q t + FinSum.delta j (-q) t :=
  congrFun (omegaFiniteSectorAmplitudeTable_extend k
    (fun r => FinSum.delta i q r + FinSum.delta j (-q) r)) t

theorem pair_balanced (k : TreeN) (i j : Ch k) (q : Q) : balanced k (pair k i j q) := by
  unfold balanced
  rw [FinSum.sumC_congr (fun t => pair_at k i j t q),
    FinSum.sumC_add,FinSum.sumC_delta,FinSum.sumC_delta,add_neg_cancel]

theorem pair_blind (k : TreeN) (i j : Ch k) (q : Q) (h : History k)
    (hi : ¬ visited k h i) (hj : ¬ visited k h j) : blind k (pair k i j q) h := by
  intro r hr
  have ha : r.1.1 ≠ i := fun e => hi (List.mem_map.mpr ⟨r,hr,e⟩)
  have hb : r.1.1 ≠ j := fun e => hj (List.mem_map.mpr ⟨r,hr,e⟩)
  rw [pair_at,FinSum.delta_ne _ ha,FinSum.delta_ne _ hb,add_zero]

theorem access_iff (k : TreeN) (choose : Policy k) (A : Coeff) (n : TreeN) :
    (∀ D : Coeff, balanced k D →
      (run k choose (aadd A D) n).2 = (run k choose A n).2 →
        ∀ j : Ch k, D j.idx = 𝟘) ↔
    (∀ i j : Ch k, i ≠ j →
      visited k (run k choose A n).2 i ∨ visited k (run k choose A n).2 j) := by
  constructor
  · intro test i j hij
    by_cases hi : visited k (run k choose A n).2 i
    · exact Or.inl hi
    by_cases hj : visited k (run k choose A n).2 j
    · exact Or.inr hj
    have hz := test _ (pair_balanced k i j 𝟙)
      ((history_iff k choose A _ n).2 (pair_blind k i j 𝟙 _ hi hj)) i
    rw [pair_at,FinSum.delta_self,FinSum.delta_ne _ hij,add_zero] at hz
    exact False.elim (TOField.ne_of_lt TOField.zero_lt_one hz.symm)
  · intro hc D hD ht
    exact full_recovery k _ D hD ((history_iff k choose A D n).1 ht) hc

theorem neighbors_agree (k : TreeN) (choose : Policy k) (A : Coeff) (n : TreeN)
    (i j : Ch k) (he : A i.idx = A j.idx)
    (hi : ¬ visited k (run k choose A n).2 i)
    (hj : ¬ visited k (run k choose A n).2 j) :
    (run k choose A n).1 i.idx = (run k choose A n).1 j.idx := by
  induction n with
  | nil => exact he
  | cons u n ih =>
    let v := run k choose A n
    let c := choose v.2
    change ¬ i ∈ c.1 :: v.2.map (fun r => r.1.1) at hi
    change ¬ j ∈ c.1 :: v.2.map (fun r => r.1.1) at hj
    have vi : i ≠ c.1 := fun e => hi (List.mem_cons.mpr (.inl e))
    have vj : j ≠ c.1 := fun e => hj (List.mem_cons.mpr (.inl e))
    have h := ih (fun h => hi (List.Mem.tail _ h)) (fun h => hj (List.Mem.tail _ h))
    change v.1 i.idx = v.1 j.idx at h
    change damp k c.1 v.1 c.2 i.idx = damp k c.1 v.1 c.2 j.idx
    rw [damp_neighbor _ _ _ vi,damp_neighbor _ _ _ vj,h]

theorem pair_left (k : TreeN) (i j : Ch k) (hij : i ≠ j) (q : Q) :
    pair k i j q i.idx = q := by
  rw [pair_at,FinSum.delta_self,FinSum.delta_ne _ hij,add_zero]

theorem pair_right (k : TreeN) (i j : Ch k) (hij : i ≠ j) (q : Q) :
    pair k i j q j.idx = -q := by
  rw [pair_at,FinSum.delta_self,FinSum.delta_ne _ (Ne.symm hij),zero_add]

theorem exchange_budget (p : N) (k : TreeN) (i j : Ch k) (hij : i ≠ j)
    (A : Coeff) (hA : balanced k A) (he : A i.idx = A j.idx) (q : Q) :
    omegaHaarCompletion_energy p (r249Block p k [] (aadd A (pair k i j q))) =
    omegaHaarCompletion_energy p (r249Block p k [] (aadd A (pair k j i q))) := by
  have ha := combined_balanced k A _ hA (pair_balanced k i j q)
  have hb := combined_balanced k A _ hA (pair_balanced k j i q)
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
    actual_qpair p k _ _ ha ha,actual_qpair p k _ _ hb hb]
  let e := (A j.idx + q)*(A j.idx + q) + -((A j.idx + -q)*(A j.idx + -q))
  let L := aadd A (pair k i j q)
  let R := aadd A (pair k j i q)
  have aux (t : Ch k) : L t.idx * L t.idx =
      R t.idx * R t.idx + pair k i j e t.idx := by
    unfold L R aadd
    by_cases h : t = i
    · rw [h,pair_left k i j hij,pair_right k j i (Ne.symm hij),pair_left k i j hij,he]
      unfold e
      rw [add_comm ((A j.idx + q)*(A j.idx + q)) (-_),← add_assoc,add_neg_cancel,zero_add]
    by_cases g : t = j
    · rw [g,pair_right k i j hij,pair_left k j i (Ne.symm hij),pair_right k i j hij]
      unfold e
      rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    rw [pair_at,pair_at,pair_at,FinSum.delta_ne _ h,FinSum.delta_ne _ g,
      FinSum.delta_ne _ g,FinSum.delta_ne _ h,FinSum.delta_ne _ h,FinSum.delta_ne _ g,
      add_zero,add_zero,add_zero]
  unfold qpair
  rw [FinSum.sumC_congr aux,FinSum.sumC_add,show
    FinSum.sumC (r248Arity k) (fun t => pair k i j e t.idx) = 𝟘 from pair_balanced k i j e,add_zero]

theorem late_swap (p : N) (k : TreeN) (choose : Policy k) (A : Coeff)
    (hA : balanced k A) (n : TreeN) (i j : Ch k) (hij : i ≠ j)
    (he : A i.idx = A j.idx)
    (hi : ¬ visited k (run k choose A n).2 i)
    (hj : ¬ visited k (run k choose A n).2 j) :
    let x := (run k choose A n).1 j.idx
    let L := aadd A (pair k i j x)
    let R := aadd A (pair k j i x)
    omegaHaarCompletion_energy p (r249Block p k [] L) =
      omegaHaarCompletion_energy p (r249Block p k [] R) ∧
    (run k choose L n).2 = (run k choose R n).2 ∧
    sample p k (run k choose L n).1 i = ofQ (x+x) ∧
    sample p k (run k choose L n).1 j = 𝟘 ∧
    sample p k (run k choose R n).1 i = 𝟘 ∧
    sample p k (run k choose R n).1 j = ofQ (x+x) := by
  let x := (run k choose A n).1 j.idx
  have hl := pair_blind k i j x _ hi hj
  have hr := pair_blind k j i x _ hj hi
  refine ⟨exchange_budget p k i j hij A hA he x,
    ((history_iff k choose A _ n).2 hl).trans ((history_iff k choose A _ n).2 hr).symm,?_⟩
  have hL := residual_read p k choose A _ hA (pair_balanced k i j x) n hl
  have hR := residual_read p k choose A _ hA (pair_balanced k j i x) n hr
  have hb := run_balanced k choose A hA n
  rw [hL i,hL j,hR i,hR j,sample_eq p k _ hb,sample_eq p k _ hb,
    neighbors_agree k choose A n i j he hi hj,pair_left k i j hij,pair_right k i j hij,
    pair_left k j i (Ne.symm hij),pair_right k j i (Ne.symm hij),ofQ_neg,add_neg_cancel,ofQ_add]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem negative_neighbor (k : TreeN) (c j : Ch k) (hj : j ≠ c) (n : TreeN) :
    damp k c (r249Amplitude k c) n j.idx < 𝟘 := by
  have hp := TOField.mul_pos (decay_interval k n).1
    (TOField.inv_pos (show (𝟘 : Q) < r249M k from natCast_pos (TreeN.zero_lt_succ _)))
  have ht := TOField.neg_lt_neg hp
  rw [neg_zero] at ht
  change r249Amplitude k c j.idx + -(r249Amplitude k c c.idx * r249Amplitude k c j.idx) +
    decay k n * r249Amplitude k c c.idx * r249Amplitude k c j.idx < 𝟘
  rw [r249_amp_selected,one_mul,add_neg_cancel,zero_add,mul_one,r249_amp_other k c j hj,mul_neg]
  exact ht

theorem first_swap (p : N) (k : TreeN) (choose : Policy k) (i j : Ch k) (hij : i ≠ j)
    (hi : i ≠ (choose []).1) (hj : j ≠ (choose []).1)
    (m : TreeN) (hm : (choose []).2 = s m) :
    let c := (choose []).1
    let V := r249Amplitude k c
    let x := (run k choose V (s o)).1 j.idx
    let L := aadd V (pair k i j x)
    let R := aadd V (pair k j i x)
    ofQ (x+x) < (𝟘 : TreeR Q) ∧
    𝟘 < omegaHaarCompletion_energy p (radiation p k c L (choose []).2) ∧
    radiation p k c L (choose []).2 = radiation p k c R (choose []).2 ∧
    omegaHaarCompletion_energy p (r249Block p k [] L) =
      omegaHaarCompletion_energy p (r249Block p k [] R) ∧
    (run k choose L (s o)).2 = (run k choose R (s o)).2 ∧
    sample p k (run k choose L (s o)).1 i = ofQ (x+x) ∧
    sample p k (run k choose L (s o)).1 j = 𝟘 ∧
    sample p k (run k choose R (s o)).1 i = 𝟘 ∧
    sample p k (run k choose R (s o)).1 j = ofQ (x+x) := by
  let c := (choose []).1
  let V := r249Amplitude k c
  let x := (run k choose V (s o)).1 j.idx
  let L := aadd V (pair k i j x)
  let R := aadd V (pair k j i x)
  have he : V i.idx = V j.idx :=
    (r249_amp_other k c i hi).trans (r249_amp_other k c j hj).symm
  have hvi : ¬ visited k (run k choose V (s o)).2 i := by
    change i ∉ [c]
    exact fun h => hi (List.mem_singleton.mp h)
  have hvj : ¬ visited k (run k choose V (s o)).2 j := by
    change j ∉ [c]
    exact fun h => hj (List.mem_singleton.mp h)
  have hx : x < 𝟘 := negative_neighbor k c j hj (choose []).2
  have hz : L c.idx = 𝟙 := by
    unfold L aadd V
    rw [pair_at,r249_amp_selected,FinSum.delta_ne _ (Ne.symm hi),
      FinSum.delta_ne _ (Ne.symm hj),add_zero,add_zero]
  have hw : R c.idx = 𝟙 := by
    unfold R aadd V
    rw [pair_at,r249_amp_selected,FinSum.delta_ne _ (Ne.symm hj),
      FinSum.delta_ne _ (Ne.symm hi),add_zero,add_zero]
  refine ⟨?_,?_,?_,late_swap p k choose V (r249_amp_balanced k c) (s o) i j hij he hvi hvj⟩
  · have hs := TOField.add_lt_add_of_lt_of_le hx (TOField.le_of_lt hx)
    rw [add_zero] at hs
    exact (ofQ_lt_ofQ hs)
  · rw [hm]
    change 𝟘 < omegaHaarCompletion_energy p (radiation p k c L (s m))
    have hn : L c.idx ≠ 𝟘 := by
      rw [hz]
      exact Ne.symm (TOField.ne_of_lt TOField.zero_lt_one)
    rw [outlet_loss,← ofQ_zero]
    exact ofQ_lt_ofQ (lost_positive k c L hn m)
  · rw [hm]
    change radiation p k c L (s m) = radiation p k c R (s m)
    rw [radiation,radiation,hz,hw]

def nextOut (p : N) (k : TreeN) (choose : Policy k) (A : Coeff) (n : TreeN) :=
  let v := run k choose A n
  let c := choose v.2
  omegaHaarCompletion_energy p (radiation p k c.1 v.1 c.2)

theorem next_reveals (p : N) (k : TreeN) (choose : Policy k) (L R : Coeff)
    (hL : balanced k L) (hR : balanced k R) (n : TreeN) (i : Ch k) (m : TreeN)
    (hs : (run k choose L n).2 = (run k choose R n).2)
    (hc : choose (run k choose L n).2 = (i,s m))
    (hl : sample p k (run k choose L n).1 i ≠ 𝟘)
    (hr : sample p k (run k choose R n).1 i = 𝟘) :
    𝟘 < nextOut p k choose L n ∧ nextOut p k choose R n = 𝟘 := by
  rw [sample_eq p k _ (run_balanced k choose L hL n),← ofQ_zero] at hl
  rw [sample_eq p k _ (run_balanced k choose R hR n),← ofQ_zero] at hr
  have hn : (run k choose L n).1 i.idx ≠ 𝟘 := fun h => hl (congrArg ofQ h)
  have hz := ofQ_injective hr
  simp only [nextOut,← hs,hc]
  constructor
  · rw [outlet_loss,← ofQ_zero]
    exact ofQ_lt_ofQ (lost_positive k i _ hn m)
  · rw [outlet_loss,lost,hz,zero_mul,zero_mul,ofQ_zero]

end CNNA.PaperFBlindAccess
