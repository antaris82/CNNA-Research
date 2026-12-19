import ParallelClockEnergy
import FixedFrameReturn

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.WholeCarrierTransport
open Energy ParallelClockWord ParallelClockEnergy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_residual
local notation "Cut" => OmegaHaarAnchorIndex
local notation "Run" => r181ResponseEval

def remainder (p : N) : List Block → H p → H p
  | [], x => x
  | b::bs, x => remainder p bs (R p b.outer x)

private theorem projected_residual_self (p : N) (b : Block) (x : H p) :
    P p b.outer (R p b.outer x) = Z p := by
  change P p b.outer (D p x (P p b.outer x)) = _
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).2 rfl

private theorem projected_residual_off (p : N) (b c : Block) (h : apart b c) (x : H p) :
    P p b.outer (R p c.outer x) = P p b.outer x := by
  change P p b.outer (D p x (P p c.outer x)) = _
  rw [omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_disjoint_zero p _ _ x h]
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

private theorem bank_congr (p : N) (f g : Block → H p) (bs : List Block)
    (h : ∀ b ∈ bs, f b = g b) : bank p f bs = bank p g bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      rw [bank,bank,h b (List.mem_cons_self ..),ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

theorem remainder_off (p : N) (bs : List Block) (b : Block)
    (h : ∀ c ∈ bs, apart b c) (x : H p) :
    P p b.outer (remainder p bs x) = P p b.outer x := by
  induction bs generalizing x with
  | nil => rfl
  | cons c bs ih =>
      rw [remainder,ih (fun d hd => h d (List.mem_cons_of_mem _ hd)),
        projected_residual_off p b c (h c (List.mem_cons_self ..))]

theorem remainder_zero (p : N) (bs : List Block) (hs : separated bs)
    (b : Block) (hb : b ∈ bs) (x : H p) :
    P p b.outer (remainder p bs x) = Z p := by
  induction bs generalizing x with
  | nil => cases hb
  | cons c bs ih =>
      change (∀ d ∈ bs, apart c d) ∧ separated bs at hs
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [remainder,remainder_off p bs b hs.1,projected_residual_self]
      · exact ih hs.2 hb (R p c.outer x)

theorem carrier_split (p : N) (bs : List Block) (hs : separated bs) (x : H p) :
    A p (bank p (fun b => P p b.outer x) bs) (remainder p bs x) = x := by
  induction bs generalizing x with
  | nil => exact omegaHaarCompletion_zero_add p x
  | cons b bs ih =>
      change (∀ c ∈ bs, apart b c) ∧ separated bs at hs
      have hh := bank_congr p (fun c => P p c.outer (R p b.outer x)) (fun c => P p c.outer x) bs
        (fun c hc => projected_residual_off p c b (apart_symm (hs.1 c hc)) x)
      rw [bank,remainder,omegaHaarCompletion_add_assoc,← hh,ih hs.2,
        omegaHaarCompletion_residual_decompose]

private theorem weights_congr (p : N) (f g : Block → H p) (bs : List Block)
    (h : ∀ b ∈ bs, f b = g b) : weights p f bs = weights p g bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      rw [weights,weights,h b (List.mem_cons_self ..),ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

theorem carrier_energy (p : N) (bs : List Block) (hs : separated bs) (x : H p) :
    E p x = weights p (fun b => P p b.outer x) bs + E p (remainder p bs x) := by
  induction bs generalizing x with
  | nil => rw [weights,remainder,zero_add]
  | cons b bs ih =>
      change (∀ c ∈ bs, apart b c) ∧ separated bs at hs
      have hh := weights_congr p (fun c => P p c.outer (R p b.outer x)) (fun c => P p c.outer x) bs
        (fun c hc => projected_residual_off p c b (apart_symm (hs.1 c hc)) x)
      calc
        E p x = E p (P p b.outer x) + E p (R p b.outer x) :=
          omegaHaarCompletion_reminimize_pythagoras p b.outer x
        _ = _ := by rw [ih hs.2 (R p b.outer x),hh,weights,remainder,add_assoc]

abbrev LocalHistory := List (Cut × Cut)

def enclosed (b : Block) (w : LocalHistory) : Prop :=
  r186HistoryAllowed (fun a => OmegaHaarAnchorLE a b.outer) w

def assemble (w : Block → LocalHistory) : List Block → LocalHistory
  | [] => []
  | b::bs => appL (w b) (assemble w bs)

def runLocal (p : N) (w : LocalHistory) (x : H p) : H p :=
  Run p (r186HistoryExpr w) x

private theorem run_append (p : N) (w v : LocalHistory) (x : H p) :
    runLocal p (appL w v) x = runLocal p w (runLocal p v x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      change Run p (r186ReflectionExpr a.1) (Run p (r186ReflectionExpr a.2) (runLocal p (appL w v) x)) =
        Run p (r186ReflectionExpr a.1) (Run p (r186ReflectionExpr a.2) (runLocal p w (runLocal p v x)))
      rw [ih]

private theorem reflected_in (p : N) (a : Cut) (b : Block) (ha : OmegaHaarAnchorLE a b.outer) (x : H p)
    (hx : inBlock p b x) : inBlock p b (omegaHaarCompletion_reflection p a x) := by
  unfold inBlock at hx ⊢
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_nested_up p _ _ ha,hx]

theorem local_keeps (p : N) (b : Block) (w : LocalHistory) (hw : enclosed b w) (x : H p)
    (hx : inBlock p b x) : inBlock p b (runLocal p w x) := by
  induction w with
  | nil => exact hx
  | cons a w ih =>
      have ha := hw a (Or.inl rfl)
      change inBlock p b (Run p (r186ReflectionExpr a.1) (Run p (r186ReflectionExpr a.2) (runLocal p w x)))
      rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval]
      exact reflected_in p _ b ha.1 _ (reflected_in p _ b ha.2 _ (ih (fun c hc => hw c (Or.inr hc))))

private theorem local_zero (p : N) (b : Block) (w : LocalHistory) (hw : enclosed b w) (x : H p)
    (hx : P p b.outer x = Z p) : runLocal p w x = x := by
  apply r186History_commonKernel_fixed p (fun a => OmegaHaarAnchorLE a b.outer) w hw
  intro a ha
  have hn := omegaHaarCompletion_reminimize_nested_down p _ _ ha x
  rw [hx,omegaHaarCompletion_reminimize_zero] at hn
  exact hn.symm

private theorem local_off (p : N) (b c : Block) (h : apart b c)
    (w : LocalHistory) (hw : enclosed b w) (x : H p) (hx : inBlock p c x) :
    runLocal p w x = x := by
  apply local_zero p b w hw
  change P p c.outer x = x at hx
  rw [← hx]
  exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ x h

private theorem assembled_off (p : N) (bs : List Block) (w : Block → LocalHistory)
    (hw : ∀ b ∈ bs, enclosed b (w b)) (c : Block) (hd : ∀ b ∈ bs, apart b c)
    (x : H p) (hx : inBlock p c x) : runLocal p (assemble w bs) x = x := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      rw [assemble,run_append,ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))
        (fun d hh => hd d (List.mem_cons_of_mem _ hh))]
      exact local_off p b c (hd b (List.mem_cons_self ..)) (w b) (hw b (List.mem_cons_self ..)) x hx

theorem assembled_on_block (p : N) (bs : List Block) (hs : separated bs) (w : Block → LocalHistory)
    (hw : ∀ b ∈ bs, enclosed b (w b)) (c : Block) (hc : c ∈ bs)
    (x : H p) (hx : inBlock p c x) : runLocal p (assemble w bs) x = runLocal p (w c) x := by
  induction bs with
  | nil => cases hc
  | cons b bs ih =>
      change (∀ d ∈ bs, apart b d) ∧ separated bs at hs
      have hb := hw b (List.mem_cons_self ..)
      have ht (d : Block) (hd : d ∈ bs) := hw d (List.mem_cons_of_mem _ hd)
      rw [assemble,run_append]
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [assembled_off p bs w ht c (fun d hd => apart_symm (hs.1 d hd)) x hx]
      · rw [ih hs.2 ht hc]
        exact local_off p b c (hs.1 c hc) (w b) hb _
          (local_keeps p c (w c) (ht c hc) x hx)

private theorem assembled_zero (p : N) (bs : List Block) (w : Block → LocalHistory)
    (hw : ∀ b ∈ bs, enclosed b (w b)) (x : H p)
    (hx : ∀ b ∈ bs, P p b.outer x = Z p) :
    runLocal p (assemble w bs) x = x := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      rw [assemble,run_append,ih (fun c hc => hw c (List.mem_cons_of_mem _ hc))
        (fun c hc => hx c (List.mem_cons_of_mem _ hc))]
      exact local_zero p b (w b) (hw b (List.mem_cons_self ..)) x (hx b (List.mem_cons_self ..))

private theorem run_bank (p : N) (w : LocalHistory) (f : Block → H p) (bs : List Block) :
    runLocal p w (bank p f bs) = bank p (fun b => runLocal p w (f b)) bs := by
  induction bs with
  | nil =>
      change Run p (r186HistoryExpr w) (Z p) = Z p
      have hh := r181ResponseEval_scale p (r186HistoryExpr w) (𝟘 : F) (Z p)
      rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at hh
      exact hh
  | cons b bs ih =>
      rw [bank,bank]
      unfold runLocal at ih ⊢
      rw [r181ResponseEval_add,ih]

theorem whole_carrier_run (p : N) (bs : List Block) (hs : separated bs) (w : Block → LocalHistory)
    (hw : ∀ b ∈ bs, enclosed b (w b)) (x : H p) :
    runLocal p (assemble w bs) x =
      A p (bank p (fun b => runLocal p (w b) (P p b.outer x)) bs) (remainder p bs x) := by
  calc
    _ = runLocal p (assemble w bs) (A p (bank p (fun b => P p b.outer x) bs) (remainder p bs x)) :=
      congrArg (runLocal p (assemble w bs)) (carrier_split p bs hs x).symm
    _ = A p (runLocal p (assemble w bs) (bank p (fun b => P p b.outer x) bs))
        (runLocal p (assemble w bs) (remainder p bs x)) :=
      r181ResponseEval_add p _ _ _
    _ = _ := by
      rw [run_bank,assembled_zero p bs w hw _ (fun b hb => remainder_zero p bs hs b hb x)]
      exact congrArg (fun z => A p z (remainder p bs x)) (bank_congr p _ _ bs
        (fun b hb => assembled_on_block p bs hs w hw b hb _ (omegaHaarCompletion_reminimize_idem p _ _)))

private theorem diff_add (p : N) (x y a b : H p) :
    D p (A p x y) (A p a b) = A p (D p x a) (D p y b) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
  rw [neg_add,add_add_add_comm]

private theorem bank_difference (p : N) (f g : Block → H p) (bs : List Block) :
    D p (bank p f bs) (bank p g bs) = bank p (fun b => D p (f b) (g b)) bs := by
  induction bs with
  | nil => exact (omegaHaarCompletion_difference_zero_iff p _ _).2 rfl
  | cons b bs ih => rw [bank,bank,bank,diff_add,ih]

def comparison (p : N) (bs : List Block) (S : Block → H p → H p) (x : H p) : H p :=
  A p (bank p (fun b => S b (P p b.outer x)) bs) (remainder p bs x)

private theorem error_sum_le (p : N) (f g : Block → H p) (bs : List Block) (δ : F)
    (he : ∀ b ∈ bs, E p (f b) ≤ δ * E p (g b)) :
    weights p f bs ≤ δ * weights p g bs := by
  induction bs with
  | nil => rw [weights,weights,mul_zero]; exact TreeR.le_refl _
  | cons b bs ih =>
      rw [weights,weights,left_distrib]
      exact TreeR.add_le_add (he b (List.mem_cons_self ..))
        (ih (fun c hc => he c (List.mem_cons_of_mem _ hc)))

theorem full_transport_energy (p : N) (bs : List Block) (hs : separated bs) (w : Block → LocalHistory)
    (hw : ∀ b ∈ bs, enclosed b (w b)) (S : Block → H p → H p) (x : H p) (δ : F) (hd : 𝟘 ≤ δ)
    (hS : ∀ b ∈ bs, inBlock p b (S b (P p b.outer x)))
    (he : ∀ b ∈ bs, E p (D p (runLocal p (w b) (P p b.outer x)) (S b (P p b.outer x))) ≤
      δ * E p (P p b.outer x)) :
    E p (D p (runLocal p (assemble w bs) x) (comparison p bs S x)) ≤ δ * E p x := by
  rw [whole_carrier_run p bs hs w hw,comparison,diff_add,
    (omegaHaarCompletion_difference_zero_iff p _ _).2 rfl,omegaHaarCompletion_add_zero,bank_difference]
  have hb (b : Block) (h : b ∈ bs) :
      inBlock p b (D p (runLocal p (w b) (P p b.outer x)) (S b (P p b.outer x))) := by
    have hu := local_keeps p b (w b) (hw b h) (P p b.outer x) (omegaHaarCompletion_reminimize_idem p b.outer x)
    have hv := hS b h
    unfold inBlock at hu hv ⊢
    rw [omegaHaarCompletion_reminimize_difference,hu,hv]
  rw [bank_energy p _ bs hs hb]
  apply TreeR.le_trans (error_sum_le p _ _ bs δ he)
  apply TreeR.mul_le_mul_of_nonneg_left hd
  calc
    _ = weights p (fun b => P p b.outer x) bs + 𝟘 := (add_zero _).symm
    _ ≤ weights p (fun b => P p b.outer x) bs + E p (remainder p bs x) :=
      TreeR.add_le_add_left _ (omegaHaarCompletion_energy_nonneg p _)
    _ = E p x := (carrier_energy p bs hs x).symm

def primitiveLetters : LocalHistory → List Cut
  | [] => []
  | a::w => a.1::a.2::primitiveLetters w

theorem exact_primitive_word (p : N) (w : LocalHistory) (x : H p) :
    Run p (p3dkPrimitiveWordExpr (primitiveLetters w)) x = runLocal p w x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      change Run p (r186ReflectionExpr a.1)
          (Run p (r186ReflectionExpr a.2) (Run p (p3dkPrimitiveWordExpr (primitiveLetters w)) x)) =
        Run p (r186ReflectionExpr a.1) (Run p (r186ReflectionExpr a.2) (runLocal p w x))
      rw [ih]

theorem odd_letter_control (p : N) (b : Block) (a : Cut) (ha : OmegaHaarAnchorLE a b.outer)
    (x : H p) (hx : P p b.outer x = Z p) :
    Run p (p3dkPrimitiveWordExpr [a]) x = omegaHaarCompletion_neg p x := by
  change Run p (r186ReflectionExpr a) x = _
  rw [r186ReflectionExpr_eval]
  apply r186Reflection_omitted p a x
  have hn := omegaHaarCompletion_reminimize_nested_down p _ _ ha x
  rw [hx,omegaHaarCompletion_reminimize_zero] at hn
  exact hn.symm

private theorem bank_pair_remainder_zero (p : N) (bs xs : List Block)
    (hs : separated bs) (x : H p) (f : Block → H p)
    (hm : ∀ b ∈ xs, b ∈ bs) (hf : ∀ b ∈ xs, inBlock p b (f b)) :
    B p (bank p f xs) (remainder p bs x) = 𝟘 := by
  induction xs with
  | nil => exact omegaHaarCompletion_pair_zero_left p _
  | cons b xs ih =>
      have he := hf b (List.mem_cons_self ..)
      change P p b.outer (f b) = f b at he
      have hh : B p (f b) (remainder p bs x) = 𝟘 := by
        rw [← he,omegaHaarCompletion_reminimize_selfAdjoint,
          remainder_zero p bs hs b (hm b (List.mem_cons_self ..)),omegaHaarCompletion_pair_zero_right]
      rw [bank,omegaHaarCompletion_pair_add_left,hh,
        ih (fun c hc => hm c (List.mem_cons_of_mem _ hc)) (fun c hc => hf c (List.mem_cons_of_mem _ hc)),add_zero]

theorem comparison_energy (p : N) (bs : List Block) (hs : separated bs)
    (S : Block → H p → H p) (x : H p)
    (hS : ∀ b ∈ bs, inBlock p b (S b (P p b.outer x)))
    (hE : ∀ b ∈ bs, E p (S b (P p b.outer x)) = E p (P p b.outer x)) :
    E p (comparison p bs S x) = E p x := by
  let f (b : Block) := S b (P p b.outer x)
  let u := bank p f bs
  let r := remainder p bs x
  have hp : B p u r = 𝟘 := bank_pair_remainder_zero p bs bs hs x f (fun _ h => h) hS
  have hw (xs : List Block) (hm : ∀ b ∈ xs, b ∈ bs) :
      weights p f xs = weights p (fun b => P p b.outer x) xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
        rw [weights,weights,show E p (f b) = E p (P p b.outer x) from hE b (hm b (List.mem_cons_self ..)),
          ih (fun c hc => hm c (List.mem_cons_of_mem _ hc))]
  calc
    _ = E p u + E p r := by
      change E p (A p u r) = _
      rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hp,
        omegaHaarCompletion_pair_comm p r u,hp,add_zero,zero_add,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    _ = _ := by
      change E p (bank p f bs) + E p r = _
      rw [bank_energy p f bs hs hS,hw bs (fun _ h => h),← carrier_energy p bs hs x]

theorem full_transport_unit (p : N) (bs : List Block) (hs : separated bs) (w : Block → LocalHistory)
    (hw : ∀ b ∈ bs, enclosed b (w b)) (S : Block → H p → H p) (x : H p) (η : F) (hn : 𝟘 ≤ η)
    (hx : E p x ≤ 𝟙)
    (hS : ∀ b ∈ bs, inBlock p b (S b (P p b.outer x)))
    (he : ∀ b ∈ bs, E p (D p (runLocal p (w b) (P p b.outer x)) (S b (P p b.outer x))) ≤
      (η * η) * E p (P p b.outer x)) :
    r86C_haarDist p (FixedFrameReturn.evalWord p (primitiveLetters (assemble w bs)) x)
      (comparison p bs S x) ≤ η := by
  apply r67C_le_of_sq_le _ _ hn
  rw [r86C_haarDist_square]
  change E p (D p (Run p (p3dkPrimitiveWordExpr (primitiveLetters (assemble w bs))) x) (comparison p bs S x)) ≤ _
  rw [exact_primitive_word]
  have hp := r84C_mul_nonneg hn hn
  apply TreeR.le_trans (full_transport_energy p bs hs w hw S x (η * η) hp hS he)
  simpa only [mul_one] using TreeR.mul_le_mul_of_nonneg_left hp hx

theorem whole_carrier_return (p : N) (bs : List Block) (hs : separated bs) (w : Block → LocalHistory)
    (hw : ∀ b ∈ bs, enclosed b (w b)) (S : Block → H p → H p)
    (v : List Cut) (G : H p → H p) (x y : H p) (η ε : F) (hn : 𝟘 ≤ η) (hx : E p x ≤ 𝟙)
    (hS : ∀ z b, b ∈ bs → inBlock p b (S b (P p b.outer z)))
    (hE : ∀ z b, b ∈ bs → E p (S b (P p b.outer z)) = E p (P p b.outer z))
    (hG : ∀ z, E p (G z) = E p z)
    (hy : comparison p bs S y = G (comparison p bs S x))
    (hm : r86C_haarDist p (FixedFrameReturn.evalWord p v (comparison p bs S x))
      (G (comparison p bs S x)) ≤ ε)
    (ht : ∀ z, E p z ≤ 𝟙 → ∀ b ∈ bs,
      E p (D p (runLocal p (w b) (P p b.outer z)) (S b (P p b.outer z))) ≤
        (η * η) * E p (P p b.outer z)) :
    r86C_haarDist p
      (FixedFrameReturn.evalWord p (FixedFrameReturn.returnedWord (primitiveLetters (assemble w bs)) v) x)
      y ≤ (η + ε) + η := by
  exact FixedFrameReturn.return_uniform_unit p _ v (comparison p bs S) G x y η ε
    (fun z => comparison_energy p bs hs S z (hS z) (hE z)) hG hy hx
    (fun z hz => full_transport_unit p bs hs w hw S z η hn hz (hS z) (ht z hz)) hm

theorem widened_pair_enclosed (u : N) (i b d : TreeN) (c : Child (r248Arity b))
    (e : Child (r248Arity d)) (h : TreeN.PathLE (TreeN.succ b) (TreeN.succ d)) :
    enclosed (actualBlock u i d e) [((actualBlock u i b c).left,(actualBlock u i b c).right)] := by
  let a := actualBlock u i b c
  let q := actualBlock u i d e
  have hh : OmegaHaarAnchorLE a.outer q.outer := ⟨h,.origin⟩
  intro k hk
  rcases hk with eq | hk
  · subst k
    exact ⟨omegaHaarAnchorLE_trans _ _ _ a.left_le hh,omegaHaarAnchorLE_trans _ _ _ a.right_le hh⟩
  · cases hk

theorem sibling_carrier_run (p u : N) (ls : List Lane)
    (hl : ls.Pairwise (fun a b => a.label ≠ b.label)) (w : Block → LocalHistory)
    (hw : ∀ b ∈ laneBlocks u ls, enclosed b (w b)) (x : H p) :
    Run p (p3dkPrimitiveWordExpr (primitiveLetters (assemble w (laneBlocks u ls)))) x =
      A p (bank p (fun b => runLocal p (w b) (P p b.outer x)) (laneBlocks u ls))
        (remainder p (laneBlocks u ls) x) := by
  rw [exact_primitive_word]
  exact whole_carrier_run p _ (lanes_separated u ls hl) w hw x

end LocalStar.Rootless.WholeCarrierTransport

#print axioms LocalStar.Rootless.WholeCarrierTransport.carrier_split
#print axioms LocalStar.Rootless.WholeCarrierTransport.carrier_energy
#print axioms LocalStar.Rootless.WholeCarrierTransport.whole_carrier_run
#print axioms LocalStar.Rootless.WholeCarrierTransport.full_transport_energy
#print axioms LocalStar.Rootless.WholeCarrierTransport.exact_primitive_word
#print axioms LocalStar.Rootless.WholeCarrierTransport.odd_letter_control

#print axioms LocalStar.Rootless.WholeCarrierTransport.comparison_energy
#print axioms LocalStar.Rootless.WholeCarrierTransport.full_transport_unit
#print axioms LocalStar.Rootless.WholeCarrierTransport.whole_carrier_return

#print axioms LocalStar.Rootless.WholeCarrierTransport.widened_pair_enclosed
#print axioms LocalStar.Rootless.WholeCarrierTransport.sibling_carrier_run
