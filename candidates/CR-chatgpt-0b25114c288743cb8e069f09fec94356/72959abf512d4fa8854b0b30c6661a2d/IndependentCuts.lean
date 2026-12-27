import UniformFoil

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.FoilObserver
open CNNA.ObserverCuts
open CNNA.PreferenceMargin

namespace CNNA.UniformFoil

local notation "o" => TreeN.zero
local notation "F" => TreeR QStar
local notation "δ" => (eps : TreeN → QStar)
local notation "Edge" => OmegaOrientedEdge o
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "D" => omegaHaarCompletion_difference p
local notation "N" => r85D_energyNorm p
local notation "C" => r164EdgeProjection p
local notation "L" => omegaEdgeExhaustion
local notation "abs" => SComplex.absR
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

def covers (l m : List Edge) := ∀ e, InL e l → InL e m

theorem nested (l m : List Edge) (hm : NodupL m) (h : covers l m) (x : H) :
    C l (C m x) = C l x := by
    apply r164EdgeSum_congr
    intro e he
    exact r164EdgeSum_coord_in p m hm _ e (h e he)

theorem contract (l : List Edge) (hl : NodupL l) (x : H) : N (C l x) ≤ N x := by
    apply r67C_le_of_sq_le _ _ (r85D_energyNorm_nonneg p x)
    have h := r85D_energyNorm_nonneg p (D x (C l x))
    have g := r84C_mul_nonneg h h
    rw [finite_defect p _ hl,← finite_read] at g
    have e := TreeR.add_le_add_right (B x (C l x)) g
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at e
    rw [r85D_energyNorm_square,r85D_energyNorm_square,← omegaHaarCompletion_pair_self,
        r164EdgeProjection_selfAdjoint,r164EdgeProjection_idem p _ hl]
    exact e

theorem defect_decreases (l m : List Edge) (hl : NodupL l) (hm : NodupL m)
    (h : covers l m) (x : H) : N (D x (C m x)) ≤ N (D x (C l x)) := by
    have hn := r85D_energyNorm_nonneg p (D (C m x) (C l (C m x)))
    have g := r84C_mul_nonneg hn hn
    rw [finite_defect p _ hl,← finite_read,← omegaHaarCompletion_pair_self,
        r164EdgeProjection_selfAdjoint,r164EdgeProjection_idem p _ hm,
        nested p l m hm h,← r164EdgeProjection_selfAdjoint p l,nested p l m hm h,
        omegaHaarCompletion_pair_comm p (C l x)] at g
    apply r67C_le_of_sq_le _ _ (r85D_energyNorm_nonneg p _)
    rw [finite_defect p _ hm,finite_defect p _ hl,← finite_read,← finite_read]
    apply TreeR.add_le_add_left
    have e := TreeR.add_le_add_right (-(B x (C m x))) g
    rw [zero_add,add_comm (B x (C m x)),add_assoc,add_neg_cancel,add_zero] at e
    exact e

theorem common_core (x : H) (k : TreeN) :
    ∃ l : List Edge, ∀ m : List Edge, NodupL m → covers l m → N (D x (C m x)) ≤ ofQ (δ k) := by
    obtain ⟨j,hj⟩ := exhaust p x k
    exact ⟨L j,fun m hm h => TreeR.le_trans
        (defect_decreases p _ m (omegaEdgeExhaustion_nodup j) hm h x) (hj j (TreeN.le_refl j))⟩

theorem common_chord (x : H) (k : TreeN) :
    ∃ l : List Edge, ∀ m : List Edge, NodupL m → covers l m →
        ∀ (b : TreeN) (c : Child (r248Arity b)) (n : TreeN),
        abs (increment p b c n x + -increment p b c n (C m x)) ≤
            chord p b c n * ofQ (δ k) := by
    obtain ⟨l,hl⟩ := common_core p x k
    refine ⟨l,?_⟩
    intro m hm h b c n
    exact TreeR.le_trans (coherent_bound p b c n x (C m x))
        (TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p _) (hl m hm h))

theorem small_product (u v : F) (hu : 𝟘 ≤ u) (hv : 𝟘 < v) :
    ∃ k : TreeN, u * ofQ (δ k) < v := by
    have g := TreeR.add_lt_add_right u TreeR.zero_lt_one
    rw [zero_add] at g
    obtain ⟨r,hur,_⟩ := TreeR.exists_rat_between g
    have hr : 𝟘 < r := by
        apply TreeR.lt_of_ofQ_lt
        rw [ofQ_zero]
        exact TreeR.lt_of_le_of_lt hu hur
    obtain ⟨z,hz,hzv⟩ := TreeR.exists_rat_between hv
    have hp : 𝟘 < z := by
        apply TreeR.lt_of_ofQ_lt
        rw [ofQ_zero]
        exact hz
    obtain ⟨k,hk⟩ := TOField.exists_eps_lt (TOField.mul_pos (TOField.inv_pos hr) hp)
    have e := TOField.mul_lt_mul_of_pos_left hr hk
    rw [← mul_assoc,mul_inv_cancel' (LocalStar.ne_zero_of_pos hr),one_mul] at e
    have h := TreeR.mul_lt_mul_of_pos_left (TreeR.ofQ_lt_ofQ (eps_pos k)) hur
    rw [mul_comm,mul_comm (ofQ (δ k)),← ofQ_mul] at h
    exact ⟨k,TreeR.lt_trans h (TreeR.lt_trans (TreeR.ofQ_lt_ofQ e) hzv)⟩

theorem common_margin (x : H) (t : F) (ht : 𝟘 < t) :
    ∃ l : List Edge, ∀ m : List Edge, NodupL m → covers l m → margin p x (C m x) < t := by
    have h := TreeR.add_le_add (r85D_energyNorm_nonneg p x) (r85D_energyNorm_nonneg p x)
    rw [zero_add] at h
    have g := TreeR.add_le_add h h
    rw [zero_add] at g
    obtain ⟨k,hk⟩ := small_product _ _ g ht
    obtain ⟨l,hl⟩ := common_core p x k
    refine ⟨l,?_⟩
    intro m hm hc
    have he := TreeR.add_le_add (TreeR.le_refl (N x)) (contract p m hm x)
    have e := TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p (D x (C m x)))
        (TreeR.add_le_add he he)
    rw [mul_comm,mul_comm (N (D x (C m x)))] at e
    rw [margin,bound,← right_distrib]
    exact TreeR.lt_of_le_of_lt (TreeR.le_trans e (TreeR.mul_le_mul_of_nonneg_left g (hl m hm hc))) hk

theorem both (l n m : List Edge) (h : covers (l ++ n) m) : covers l m ∧ covers n m := by
    induction l with
    | nil => exact ⟨fun _ he => False.elim he,h⟩
    | cons e l ih =>
        have h0 : covers (l ++ n) m := fun a ha => h a (Or.inr ha)
        refine ⟨?_,(ih h0).2⟩
        intro a ha
        rcases ha with r | r
        · exact h a (Or.inl r)
        · exact (ih h0).1 a r

variable (i : Child (r248Arity o))
local notation "run" => Alternate.execute p i
local notation "val" => value p i
local notation "ok" => valid p i

theorem common_cert (x : H) (w : List Bool) (hw : ok x 𝟘 w) :
    ∃ l : List Edge, ∀ m : List Edge, NodupL m → covers l m → ok x (margin p x (C m x)) w := by
    induction w with
    | nil => exact ⟨[],fun _ _ _ => True.intro⟩
    | cons h w ih =>
        cases h
        · rw [valid] at hw
          obtain ⟨n,hn⟩ := ih hw.1
          obtain ⟨l,hl⟩ := common_margin p x _ hw.2
          refine ⟨n ++ l,fun m hm h => ?_⟩
          rw [valid]
          exact ⟨hn m hm (both n l m h).1,hl m hm (both n l m h).2⟩
        · rw [valid,add_zero] at hw
          obtain ⟨n,hn⟩ := ih hw.1
          have hg := TreeR.add_lt_add_right (-(val (run x w))) hw.2
          rw [add_neg_cancel,zero_add] at hg
          obtain ⟨l,hl⟩ := common_margin p x _ hg
          refine ⟨n ++ l,fun m hm h => ?_⟩
          rw [valid]
          refine ⟨hn m hm (both n l m h).1,?_⟩
          have he := TreeR.add_lt_add_right (val (run x w)) (hl m hm (both n l m h).2)
          rwa [add_comm,neg_add_cancel] at he

theorem independent_lock (x : H) (w : List Bool) (hw : ok x 𝟘 w) :
    ∃ l : List Edge, ∀ m : List Edge, NodupL m → covers l m → ok (C m x) 𝟘 w ∧
        ∀ v, ok (C m x) 𝟘 v → v.length = w.length → v = w := by
    obtain ⟨l,hl⟩ := common_cert p i x w hw
    refine ⟨l,fun m hm h => ?_⟩
    have g := transport p i x _ w (hl m hm h)
    exact ⟨g,fun v hv hh => unique p i _ v w hv g hh⟩

theorem possible (l : List Edge) : ∃ t, ∀ j, t ≤ₚ j → covers l (L j) := by
    induction l with
    | nil => exact ⟨o,fun _ _ _ he => False.elim he⟩
    | cons e l ih =>
        obtain ⟨n,hn⟩ := ih
        obtain ⟨d,hd⟩ := omegaEdgeExhaustion_covers e
        refine ⟨TreeN.maxN n d,fun j hj a ha => ?_⟩
        rcases ha with h | h
        · subst a
          exact omegaEdgeExhaustion_nested _ _ (TreeN.le_of_maxN_le_right hj) e hd
        · exact hn j (TreeN.le_of_maxN_le_left hj) a h

theorem joint (x : H) (w : List Bool) (hw : ok x 𝟘 w) (k : TreeN) :
    ∃ l : List Edge, (∃ t, ∀ j, t ≤ₚ j → covers l (L j)) ∧
        ∀ m : List Edge, NodupL m → covers l m →
            ok (C m x) 𝟘 w ∧ (∀ v, ok (C m x) 𝟘 v → v.length = w.length → v = w) ∧
            ∀ (b : TreeN) (c : Child (r248Arity b)) (n : TreeN),
            abs (increment p b c n (run x w) + -increment p b c n (run (C m x) w)) ≤
                chord p b c n * ofQ (δ k) := by
    obtain ⟨l,hl⟩ := independent_lock p i x w hw
    obtain ⟨r,hr⟩ := common_core p x k
    refine ⟨l ++ r,possible _,?_⟩
    intro m hm h
    obtain ⟨hu,hv⟩ := both l r m h
    obtain ⟨ht,hg⟩ := hl m hm hu
    refine ⟨ht,hg,?_⟩
    intro b c n
    apply TreeR.le_trans (coherent_bound p b c n _ _)
    apply TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p _)
    rw [← Alternate.run_diff]
    have he := norm_iso p (fun y => run y w) (WordTransport.word_pair p i w) (D x (C m x))
    rw [he]
    exact hr m hm hv

end CNNA.UniformFoil
