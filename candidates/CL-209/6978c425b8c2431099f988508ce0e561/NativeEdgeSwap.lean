import NativeEdgeGraph

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeEdgeSwap
open PrimitiveStrongClosure NativeMixQuadrants NativeEdgeGraph
local notation "N" => OmegaNode TreeN.zero
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "U" => r163EdgeUnit
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "R" => r174AmbientRotation
local notation "flip" => FiniteMarkerPackets.edgeFlip
local notation "o" => TreeN.zero

def swap (a b x : Edge) : Edge := if x=a then b else if x=b then a else x

theorem swap_same (a x : Edge) : swap a a x = x := by
    unfold swap
    by_cases h : x=a
    · rw [ite_eq_left h,h]
    · rw [ite_eq_right h,ite_eq_right h]

theorem swap_left (a b : Edge) : swap a b a = b := by unfold swap; rw [ite_eq_left rfl]
theorem swap_right (a b : Edge) : swap a b b = a := by
    unfold swap
    by_cases h : b=a
    · rw [ite_eq_left h,h]
    · rw [ite_eq_right h,ite_eq_left rfl]
theorem swap_other (a b x : Edge) (ha : x≠a) (hb : x≠b) : swap a b x = x := by
    unfold swap; rw [ite_eq_right ha,ite_eq_right hb]

theorem swap_comm (a b x : Edge) : swap a b x = swap b a x := by
    by_cases ha : x=a
    · subst x; rw [swap_left,swap_right]
    · by_cases hb : x=b
      · subst x; rw [swap_right,swap_left]
      · rw [swap_other a b x ha hb,swap_other b a x hb ha]

theorem conjugate_swap (a b c x : Edge) (hab : a≠b) (hbc : b≠c) (hac : a≠c) :
    swap b c (swap a b (swap b c x)) = swap a c x := by
    by_cases ha : x=a
    · subst x
      rw [swap_other b c a hab hac,swap_left a b,swap_left b c,swap_left a c]
    · by_cases hb : x=b
      · subst x
        rw [swap_left b c,swap_other a b c (fun h => hac h.symm) (fun h => hbc h.symm),
          swap_right b c,swap_other a c b ha hbc]
      · by_cases hc : x=c
        · subst x
          rw [swap_right b c,swap_right a b,swap_other b c a hab hac,swap_right a c]
        · rw [swap_other b c x hb hc,swap_other a b x ha hb,swap_other b c x hb hc,swap_other a c x ha hc]

def Realized (p : N) (a b : Edge) : Prop :=
    ∃ T : H p → H p, Approx p T ∧ (∀ x y, B p (T x) (T y)=B p x y) ∧
      ∀ e : Edge, T (U p e) = U p (swap a b e)

theorem identity_realized (p : N) (a : Edge) : Realized p a a := by
    refine ⟨id,identity p,fun x y => rfl,fun e => ?_⟩
    rw [swap_same]
    rfl

theorem quarter_left (p : N) (a b : Edge) (h : a≠b) :
    R p (U p a) (U p b) (𝟘,𝟙) (U p a) = U p b := by
    calc
      _ = R p (U p a) (U p b) (𝟘,𝟙) (r169Frame p (U p a) (U p b) 𝟙 𝟘) := by rw [r169Frame_first]
      _ = _ := by
        rw [r174AmbientRotation_onFrame p _ _ (edge_frame p a b h),r173RotationAction_coordinates p _ _ _ (edge_frame p a b h)]
        change r169Frame p (U p a) (U p b) (𝟘*𝟙 + -(𝟙*𝟘)) (𝟙*𝟙+𝟘*𝟘) = _
        simp only [mul_one,mul_zero,neg_zero,add_zero,r169Frame_second]

theorem quarter_right (p : N) (a b : Edge) (h : a≠b) :
    R p (U p a) (U p b) (𝟘,𝟙) (U p b) = G p (U p a) := by
    calc
      _ = R p (U p a) (U p b) (𝟘,𝟙) (r169Frame p (U p a) (U p b) 𝟘 𝟙) := by rw [r169Frame_second]
      _ = _ := by
        rw [r174AmbientRotation_onFrame p _ _ (edge_frame p a b h),r173RotationAction_coordinates p _ _ _ (edge_frame p a b h)]
        change r169Frame p (U p a) (U p b) (𝟘*𝟘 + -(𝟙*𝟙)) (𝟙*𝟘+𝟘*𝟙) = _
        simp only [mul_zero,mul_one,zero_add,add_zero]
        unfold r169Frame
        rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,PrimitiveConjugateMark.scale_neg]

theorem adjacent (p : N) (a b : Edge) (h : a≠b) (hQ : FirstQuadrant p a b) :
    Realized p a b := by
    have hu : r173RotationUnit ((𝟘 : F),𝟙) := by unfold r173RotationUnit r173RotationNorm; rw [zero_mul,one_mul,zero_add]
    have hq := hQ (𝟘 : QStar) 𝟙 (TOField.le_refl _) (TOField.le_of_lt TOField.zero_lt_one)
      (TreeR.le_of_lt TreeR.zero_lt_one) (by rw [ofQ_zero,zero_mul,one_mul,zero_add])
    rw [ofQ_zero] at hq
    refine ⟨fun x => flip p a (R p (U p a) (U p b) (𝟘,𝟙) x),
      compose p _ _ hq (edge p a),fun x y => ?_,fun e => ?_⟩
    · rw [StrongMarker.flip_pair,r174AmbientRotation_pair p _ _ _ _ (edge_frame p a b h) _ hu]
    · dsimp only
      by_cases ha : e=a
      · subst e
        rw [quarter_left p a b h,FiniteMarkerPackets.edgeFlip_unit,decide_eq_false (fun h' => h h'.symm),
          swap_left]
        rfl
      · by_cases hb : e=b
        · subst e
          rw [quarter_right p a b h,← PrimitiveConjugateMark.scale_neg p (U p a),FiniteMarkerPackets.edgeFlip_scale,
            FiniteMarkerPackets.edgeFlip_unit,decide_eq_true rfl,swap_right]
          change omegaHaarCompletion_scale p (-𝟙) (G p (U p a)) = _
          rw [PrimitiveConjugateMark.scale_neg,PrimitiveConjugateMark.neg_twice]
        · rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ _ (r163EdgeUnit_pair_distinct p _ _ (fun h' => ha h'.symm))
            (r163EdgeUnit_pair_distinct p _ _ (fun h' => hb h'.symm)),
            FiniteMarkerPackets.edgeFlip_unit,decide_eq_false ha,swap_other a b e ha hb]
          rfl

theorem symm_realized (p : N) (a b : Edge) (h : Realized p a b) : Realized p b a := by
    obtain ⟨T,ht,hi,hx⟩ := h
    exact ⟨T,ht,hi,fun e => by rw [hx,swap_comm a b e]⟩

theorem trans_realized (p : N) (a b c : Edge) (ha : Realized p a b) (hb : Realized p b c) :
    Realized p a c := by
    by_cases hab : a=b
    · subst b; exact hb
    · by_cases hbc : b=c
      · subst c; exact ha
      · by_cases hac : a=c
        · subst c; exact identity_realized p a
        · obtain ⟨T,ht,hti,htx⟩ := ha
          obtain ⟨V,hv,hvi,hvx⟩ := hb
          refine ⟨fun x => V (T (V x)),compose p _ _ (compose p V T hv ht) hv,
            fun x y => by rw [hvi,hti,hvi],fun e => ?_⟩
          dsimp only
          rw [hvx,htx,hvx,conjugate_swap a b c e hab hbc hac]

theorem all_swaps (p : N) (a b : Edge) : Realized p a b := by
    have h := connected a b
    induction h with
    | row v i j =>
      by_cases h : i=j
      · subst j; exact identity_realized p (v,i)
      · exact adjacent p _ _ (fun h' => h (congrArg Prod.snd h')) (sibling_first p v j i (fun h' => h h'.symm))
    | child v j i =>
      exact adjacent p _ _ (fun h => omegaStep_ne_source_of_height v j (congrArg Prod.fst h).symm) (child_first p v j i)
    | refl e => exact identity_realized p e
    | symm _ ih => exact symm_realized p _ _ ih
    | trans _ _ ih ig => exact trans_realized p _ _ _ ih ig

end LocalStar.Rootless.NativeEdgeSwap
