import Phase3_0153.DirectedWordSupport
import Phase3_0154.ExteriorCrossTransfer
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods

set_option maxHeartbeats 6000000

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "Cut" => OmegaHaarAnchorIndex

def ffPrimitiveHistory (p : N) (q : Cut) : List Cut → H p → List (H p)
    | [], x => [P p q x]
    | a :: w, x => P p q x :: ffPrimitiveHistory p q w (R p a x)

def ffPrimitiveProbeData (p : N) (tests : List (H p)) (x : H p) : List (TreeR QStar) :=
    tests.map (B p x)

private theorem ff_primitive_reflect_difference (p : N) (a : Cut) (x y : H p) :
    R p a (D p x y) = D p (R p a x) (R p a y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← omegaHaarCompletion_reflection_selfAdjoint p a z (D p x y),
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_reflection_selfAdjoint p a z x,
        omegaHaarCompletion_reflection_selfAdjoint p a z y]

private theorem ff_primitive_probe_equal (p : N) (tests : List (H p)) (x y : H p)
    (h : ffPrimitiveProbeData p tests x = ffPrimitiveProbeData p tests y) :
    p3psSilent p tests (D p x y) := by
    intro v hv
    rw [omegaHaarCompletion_pair_difference_left]
    have he : B p x v = B p y v := by
        induction tests with
        | nil => cases hv
        | cons a t ih =>
            change B p x a :: ffPrimitiveProbeData p t x =
                B p y a :: ffPrimitiveProbeData p t y at h
            rcases List.mem_cons.mp hv with hva | hvt
            · subst v
              exact (List.cons.inj h).1
            · exact ih (List.cons.inj h).2 hvt
    rw [he,add_neg_cancel]

theorem ff_primitive_history_one_probe_budget (p : N) (q : Cut) (cuts : List (Cut × Bool))
    (ok : p3psCrossingMarks q cuts) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) (p3psMarkedCount cuts) ∧
        ∀ x y, P p q x = P p q y → p3psSilent p tests (D p x y) →
            ffPrimitiveHistory p q (cuts.map Prod.fst) x = ffPrimitiveHistory p q (cuts.map Prod.fst) y := by
    induction cuts with
    | nil =>
        exact ⟨[],TreeN.le_refl _,fun _ _ h _ => congrArg (fun z => [z]) h⟩
    | cons ab cuts ih =>
        rcases ab with ⟨a,flag⟩
        obtain ⟨s,hs,hh,hn⟩ := p3dp_cut p q a
        obtain ⟨t,ht,hte⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
        have hb : TreeN.PathLE (LocalStar.countL s) (if flag then TreeN.one else TreeN.zero) := by
            cases flag with
            | false =>
                obtain ⟨hl,hr⟩ := ok a (List.mem_cons_self ..)
                rw [hn hl hr]
                exact TreeN.le_refl _
            | true => exact hs
        refine ⟨s ++ t.map (R p a),?_,?_⟩
        · rw [p3ps_count_append,p3ps_count_map,p3psMarkedCount]
          exact TreeN.le_trans (TreeN.add_le_add_right _ hb) (TreeN.add_le_add_left _ ht)
        · intro x y he hst
          have hd : P p q (D p x y) = Z p := by
              rw [omegaHaarCompletion_reminimize_difference,he]
              exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
          have hs' : p3psSilent p s (D p x y) := fun v hv => hst v (List.mem_append_left _ hv)
          have ht' : p3psSilent p (t.map (R p a)) (D p x y) :=
              fun v hv => hst v (List.mem_append_right _ hv)
          have hz := hh _ hd hs'
          rw [ff_primitive_reflect_difference,omegaHaarCompletion_reminimize_difference] at hz
          have hre := (omegaHaarCompletion_difference_zero_iff p _ _).mp hz
          have htail := p3ps_silent_pull_reflection p a t (D p x y) ht'
          rw [ff_primitive_reflect_difference] at htail
          change P p q x :: ffPrimitiveHistory p q (cuts.map Prod.fst) (R p a x) =
              P p q y :: ffPrimitiveHistory p q (cuts.map Prod.fst) (R p a y)
          rw [he,hte _ _ hre htail]

theorem ff_primitive_history_scalar_factor (p : N) (q : Cut) (cuts : List (Cut × Bool))
    (ok : p3psCrossingMarks q cuts) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) (p3psMarkedCount cuts) ∧
        ∀ x y, P p q x = P p q y →
            ffPrimitiveProbeData p tests x = ffPrimitiveProbeData p tests y →
            ffPrimitiveHistory p q (cuts.map Prod.fst) x = ffPrimitiveHistory p q (cuts.map Prod.fst) y := by
    obtain ⟨tests,hs,hh⟩ := ff_primitive_history_one_probe_budget p q cuts ok
    exact ⟨tests,hs,fun x y he h => hh x y he (ff_primitive_probe_equal p tests x y h)⟩

theorem ff_primitive_disjoint_reflect_read (p : N) (q a : Cut) (h : R251EdgeDisjoint q a) (x : H p) :
    P p q (R p a x) = omegaHaarCompletion_neg p (P p q x) := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_disjoint_zero p q a x h,omegaHaarCompletion_scale_zeroVector]
    apply omegaHaarCompletion_pair_ext p
    intro v
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
        zero_add,omegaHaarCompletion_pair_neg_right]

theorem ff_primitive_disjoint_earlier (p : N) (q : Cut) (cuts : List Cut) (x : H p)
    (hh : ∀ a, a ∈ cuts → R251EdgeDisjoint q a) :
    P p q (p3psWord p cuts x) =
        p3psWord p cuts (P p q x) := by
    induction cuts generalizing x with
    | nil => rfl
    | cons a w ih =>
        change P p q (p3psWord p w (R p a x)) = p3psWord p w (R p a (P p q x))
        rw [ih _ (fun b hb => hh b (List.mem_cons_of_mem _ hb))]
        rw [p3ps_commutes_reflection p q a x ?_]
        rw [omegaHaarCompletion_reminimize_disjoint_zero p q a x (hh a (List.mem_cons_self ..)),
            omegaHaarCompletion_reminimize_disjoint_zero p a q x
                (fun e => ((hh a (List.mem_cons_self ..)) e).symm)]

theorem ff_primitive_base_increment (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (w : R248Word b) (x : H o) :
    let a := r249Base o b
    let q := r249Deep o b d w
    A o (P o a (R o q x)) (P o a x) =
        S o omegaRealTwo (A o (P o (r249Deep o b b w) x)
          (S o (B o x (r249Profile o b d hd w)) (r249Eta o b w))) := by
    intro a q
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale]
    change A o (D o (S o omegaRealTwo (P o (r249Base o b) (P o (r249Deep o b d w) x))) (P o a x)) (P o a x) = _
    rw [ff_cross_adjoint o b d hd w x]
    apply omegaHaarCompletion_pair_ext o
    intro z
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        add_assoc,neg_add_cancel,add_zero]

theorem ff_primitive_actual_marks (p : N) (q : Cut) (w : List Cut) :
    ∃ marks : List (Cut × Bool), marks.map Prod.fst = w ∧ p3psCrossingMarks q marks ∧
        ∀ a, (a,true) ∈ marks → R251Cross q a ∨ R251Cross a q := by
    have hc : ∀ a, (R251Cross q a ∨ R251Cross a q) ∨
        (¬ R251Cross q a ∧ ¬ R251Cross a q) := by
      intro a
      rcases r251_sector_cases q a with h | h | h | h | h
      · have hn := (r251_square_iff_not_cross p q a).mp (r251_square_of_nested p q a h)
        exact Or.inr ⟨fun x => hn (Or.inl x),fun x => hn (Or.inr x)⟩
      · have hn := (r251_square_iff_not_cross p q a).mp
          ((r251_period_swap_iff p a q _).mp (r251_square_of_nested p a q h))
        exact Or.inr ⟨fun x => hn (Or.inl x),fun x => hn (Or.inr x)⟩
      · have hn := (r251_square_iff_not_cross p q a).mp (r251_square_of_disjoint p q a h)
        exact Or.inr ⟨fun x => hn (Or.inl x),fun x => hn (Or.inr x)⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    induction w with
    | nil => exact ⟨[],rfl,fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons a w ih =>
        obtain ⟨marks,hm,ho,ht⟩ := ih
        rcases hc a with h | h
        · refine ⟨(a,true)::marks,by rw [List.map_cons,hm],?_,?_⟩
          · intro b hb
            rcases List.mem_cons.mp hb with he | hb
            · cases congrArg Prod.snd he
            · exact ho b hb
          · intro b hb
            rcases List.mem_cons.mp hb with he | hb
            · rw [(Prod.mk.inj he).1]
              exact h
            · exact ht b hb
        · refine ⟨(a,false)::marks,by rw [List.map_cons,hm],?_,?_⟩
          · intro b hb
            rcases List.mem_cons.mp hb with he | hb
            · rw [(Prod.mk.inj he).1]
              exact h
            · exact ho b hb
          · intro b hb
            rcases List.mem_cons.mp hb with he | hb
            · cases congrArg Prod.snd he
            · exact ht b hb

def ffPrimitiveAlternating (p : N) : List Cut → H p → H p
    | [], x => x
    | _ :: w, x => ffPrimitiveAlternating p w (omegaHaarCompletion_neg p x)

theorem ff_primitive_disjoint_alternating (p : N) (q : Cut) (w : List Cut) (x : H p)
    (hh : ∀ a, a ∈ w → R251EdgeDisjoint q a) :
    P p q (p3psWord p w x) = ffPrimitiveAlternating p w (P p q x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
        change P p q (p3psWord p w (R p a x)) = ffPrimitiveAlternating p w (omegaHaarCompletion_neg p (P p q x))
        rw [ih _ (fun b hb => hh b (List.mem_cons_of_mem _ hb)),
            ff_primitive_disjoint_reflect_read p q a (hh a (List.mem_cons_self ..))]

theorem ff_primitive_disjoint_innovation (p : N) (a q : Cut) (w : List Cut) (x : H p)
    (hh : ∀ c, c ∈ w → R251EdgeDisjoint q c) :
    let y := p3psWord p w x
    A p (P p a (R p q y)) (P p a y) =
        S p omegaRealTwo (P p a (ffPrimitiveAlternating p w (P p q x))) := by
    intro y
    have hp : P p q y = ffPrimitiveAlternating p w (P p q x) :=
        ff_primitive_disjoint_alternating p q w x hh
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hp]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        add_assoc,neg_add_cancel,add_zero]

theorem ff_primitive_one_cross_line (o : N) (b d : TreeN) (hd : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) (t : TreeR QStar) :
    let a := r249Base o b
    let q := r249Deep o b d (c::w)
    let e := r249Eta o b (c::w)
    let l := r249CL b d (c::w)
    let h := omegaHaarAngleTransverse o q l e
    P o a (S o t h) = Z o ∧
    P o a (R o q (S o t h)) = S o (omegaRealTwo*(t*((𝟙 + -l)*l))) e := by
    intro a q e l h
    have he : OmegaHaarAngleMode o a q l e := r249_eta_angleMode o b d (TreeN.le_of_lt hd) _
    have hz : P o a h = Z o := omegaHaarAngleTransverse_projector_zero o a q l e he
    have hp : P o a (P o q h) = S o ((𝟙 + -l)*l) e := by
      rw [omegaHaarAngleTransverse_projector o q l e,omegaHaarCompletion_reminimize_scale,
        omegaHaarAngleMode_product o a q l e he,omegaHaarCompletion_scale_mul]
    have hzt : P o a (S o t h) = Z o := by
      rw [omegaHaarCompletion_reminimize_scale,hz,omegaHaarCompletion_scale_zeroVector]
    constructor
    · exact hzt
    · unfold omegaHaarCompletion_reflection
      rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,hp,hzt,
        omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]
      rw [mul_assoc]
      apply omegaHaarCompletion_pair_ext o
      intro z
      rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem ff_primitive_residual_gram (p : N) (a : Cut) (x y : H p) :
    B p (omegaHaarCompletion_residual p a x) (omegaHaarCompletion_residual p a y) =
      B p x y + -(B p (P p a x) (P p a y)) := by
    change B p (D p x (P p a x)) (D p y (P p a y)) = _
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_reminimize_selfAdjoint p a x y,
      omegaHaarCompletion_reminimize_selfAdjoint p a x (P p a y),omegaHaarCompletion_reminimize_idem]
    rw [add_neg_cancel,neg_zero,add_zero]

theorem ff_primitive_profile_gram (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (c f : Child (r248Arity b)) (w v : R248Word b) :
    let a := r249Base o b
    let x := r249Profile o b d hd (c::w)
    let y := r249Profile o b d hd (f::v)
    let k := TreeR.ofQ (r248CEnergy b d)
    B o (omegaHaarCompletion_residual o a x) (omegaHaarCompletion_residual o a y) =
      B o x y + -(k*(k*B o (r249Eta o b (c::w)) (r249Eta o b (f::v)))) := by
    intro a x y k
    have hx : P o a x = S o k (r249Eta o b (c::w)) := r249_profile_projection o b d hd [] c w
    have hy : P o a y = S o k (r249Eta o b (f::v)) := r249_profile_projection o b d hd [] f v
    rw [ff_primitive_residual_gram,hx,hy,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_right]

theorem ff_primitive_profile_disjoint_pair (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (w v : R248Word b)
    (h : R251EdgeDisjoint (r249Deep o b d w) (r249Deep o b d v)) :
    B o (r249Profile o b d hd w) (r249Profile o b d hd v) = 𝟘 := by
    conv => lhs; lhs; rw [← r249_profile_fixed o b d hd w]
    rw [omegaHaarCompletion_reminimize_selfAdjoint]
    conv => lhs; rhs; arg 3; rw [← r249_profile_fixed o b d hd v]
    rw [omegaHaarCompletion_reminimize_disjoint_zero o _ _ _ h,omegaHaarCompletion_pair_zero_right]

theorem ff_primitive_alternating_project (p : N) (a : Cut) (w : List Cut) (x : H p) :
    P p a (ffPrimitiveAlternating p w x) = ffPrimitiveAlternating p w (P p a x) := by
    induction w generalizing x with
    | nil => rfl
    | cons c w ih =>
        change P p a (ffPrimitiveAlternating p w (omegaHaarCompletion_neg p x)) =
          ffPrimitiveAlternating p w (omegaHaarCompletion_neg p (P p a x))
        rw [ih,omegaHaarCompletion_reminimize_neg]

theorem ff_primitive_disjoint_cross_signal (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (v : R248Word b) (w : List Cut) (x : H o)
    (hq : ∀ c, c ∈ w → R251EdgeDisjoint (r249Deep o b d v) c)
    (hx : P o (r249Base o b) x = Z o) :
    let a := r249Base o b
    let q := r249Deep o b d v
    let y := p3psWord o w x
    A o (P o a (R o q y)) (P o a y) =
      S o omegaRealTwo (ffPrimitiveAlternating o w
        (S o (B o x (r249Profile o b d hd v)) (r249Eta o b v))) := by
    intro a q y
    have hm : P o (r249Deep o b b v) x = Z o := by
        have h := omegaHaarCompletion_reminimize_nested_down o _ _
            (ff_cross_same_arity_subanchor o b v) x
        rw [hx,omegaHaarCompletion_reminimize_zero] at h
        exact h.symm
    rw [ff_primitive_disjoint_innovation o a q w x hq,ff_primitive_alternating_project]
    change S o omegaRealTwo (ffPrimitiveAlternating o w (P o (r249Base o b)
      (P o (r249Deep o b d v) x))) = _
    rw [ff_cross_adjoint o b d hd v x,hm,omegaHaarCompletion_zero_add]

theorem ff_primitive_binary_ternary_profile_energy (o : N) (w : R248Word TreeN.zero) :
    B o (r249Profile o TreeN.zero TreeN.one (TreeN.zero_le _) w)
      (r249Profile o TreeN.zero TreeN.one (TreeN.zero_le _) w) =
        TreeR.ofQ (inv (((𝟙 : QStar)+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))) := by
    rw [r249_profile_self]
    apply congrArg TreeR.ofQ
    exact of_decide_eq_true (inst := decEqK _ _) rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffPrimitiveHistory
#print axioms LocalStar.Rootless.ffPrimitiveProbeData
#print axioms LocalStar.Rootless.ff_primitive_history_one_probe_budget
#print axioms LocalStar.Rootless.ff_primitive_history_scalar_factor
#print axioms LocalStar.Rootless.ff_primitive_disjoint_reflect_read
#print axioms LocalStar.Rootless.ff_primitive_disjoint_earlier
#print axioms LocalStar.Rootless.ff_primitive_base_increment
#print axioms LocalStar.Rootless.ff_primitive_actual_marks
#print axioms LocalStar.Rootless.ffPrimitiveAlternating
#print axioms LocalStar.Rootless.ff_primitive_disjoint_alternating
#print axioms LocalStar.Rootless.ff_primitive_disjoint_innovation
#print axioms LocalStar.Rootless.ff_primitive_one_cross_line
#print axioms LocalStar.Rootless.ff_primitive_residual_gram
#print axioms LocalStar.Rootless.ff_primitive_profile_gram
#print axioms LocalStar.Rootless.ff_primitive_profile_disjoint_pair
#print axioms LocalStar.Rootless.ff_primitive_alternating_project
#print axioms LocalStar.Rootless.ff_primitive_disjoint_cross_signal
#print axioms LocalStar.Rootless.ff_primitive_binary_ternary_profile_energy
