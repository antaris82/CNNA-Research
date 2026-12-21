import Phase3_0253.CR5901637bStrongProduct
import Phase3_0253.CR5901637bMemoryLaw

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.MemoryGeometry CNNA.MemoryLaw
open CNNA.FeedbackLaw CNNA.WeightedPair CNNA.StrongProduct

namespace CNNA.WindowExact

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "L" => ffLateralLimit
local notation "E" => r181ResponseEval
local notation "R" => R181ResponseExpr
local notation "I" => cnnaMemory_iter
local notation "≤ₙ" => TreeN.PathLE
local notation "<ₙ" => TreeN.PathLT

set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable (p : N)

theorem free_axis (f : FFLateralSite) (u : Child (r248Arity f.arity))
    (hu : u.idx ≠ f.out.idx) (hi : u.idx ≠ f.inlet.idx) (i n : TreeN) :
    E p (ffWindowDirection p f false n) (mode p f u i) = L p f false (mode p f u i) := by
    have hh (j : TreeN) :
        B p (ffLateralOut p f j) (mode p f u i) = 𝟘 ∧ B p (ffLateralIn p f j) (mode p f u i) = 𝟘 :=
        ⟨ff_buffer_arms_orthogonal p f.node f.arity f.out u (fun h => hu (congrArg Child.idx h.symm)) j i,
         ff_buffer_arms_orthogonal p f.node f.arity f.inlet u (fun h => hi (congrArg Child.idx h.symm)) j i⟩
    rw [ff_lateral_limit_off_bank p f false _ hh]
    exact (ff_window_fixed_off_bank p f.node f.arity f.out f.inlet (cl104_out_ne_in f)
        n (mode p f u i) (fun j _ => hh j)).1

theorem flight (f : FFLateralSite) (i n : TreeN) (hi : <ₙ i n) :
    E p (ffWindowDirection p f false n) (ffLateralOut p f i) = L p f false (ffLateralOut p f i) := by
    rw [(ff_lateral_limit_arrows p f i).2.1]
    exact ff_buffer_outgoing p f.node f.arity f.out f.inlet (cl104_out_ne_in f) n i hi

theorem bank (f : FFLateralSite) (k : Child (r248Arity f.arity))
    (ho : k.idx ≠ f.out.idx) (hi : k.idx ≠ f.inlet.idx) (b n : TreeN) (hn : <ₙ o n) :
    E p (outlet p f k b n) (cl104U p f k) = ewBridgeOutletStep p f k b (cl104U p f k) := by
    change E p (ffWindowDirection p f false n) (E p (cl104OutletCellCutExpr p f k b) _) = _
    have hu : E p (ffWindowDirection p f false n) (cl104U p f k) = L p f false (cl104U p f k) :=
        free_axis p f k ho hi o n
    rw [cl104_outlet_cell_cut_expr_eval,ewBridgeOutletStep,cl104_rot_u p f k ho,
        r181ResponseEval_add,r181ResponseEval_scale,r181ResponseEval_scale,
        ff_lateral_limit_add,ff_lateral_limit_scale,ff_lateral_limit_scale,hu,flight p f o n hn]

theorem older (f : FFLateralSite) (k : Child (r248Arity f.arity))
    (ho : k.idx ≠ f.out.idx) (hi : k.idx ≠ f.inlet.idx) (b n : TreeN) :
    E p (outlet p f k b n) (mode p f k (s o)) =
        ewBridgeOutletStep p f k b (mode p f k (s o)) := by
    have hu : B p (cl104U p f k) (mode p f k (s o)) = 𝟘 :=
        (ff_buffer_arm_gram p f.node f.arity k).2 o (s o) (Ne.symm (TreeN.succ_ne_zero o))
    have hw : B p (ffLateralOut p f o) (mode p f k (s o)) = 𝟘 :=
        ff_buffer_arms_orthogonal p f.node f.arity f.out k (Ne.symm (cl104_k_ne_out f k ho)) o (s o)
    change E p (ffWindowDirection p f false n) (E p (cl104OutletCellCutExpr p f k b) _) = _
    rw [cl104_outlet_cell_cut_expr_eval,ewBridgeOutletStep,cl104_rot_spectator p f k b _ hu hw]
    exact free_axis p f k ho hi (s o) n

theorem foreign (f : FFLateralSite) (k u : Child (r248Arity f.arity))
    (ho : u.idx ≠ f.out.idx) (hi : u.idx ≠ f.inlet.idx) (hk : k.idx ≠ u.idx)
    (b i n : TreeN) :
    E p (outlet p f k b n) (mode p f u i) = ewBridgeOutletStep p f k b (mode p f u i) ∧
        ewBridgeOutletStep p f k b (mode p f u i) = mode p f u i := by
    have hu : B p (cl104U p f k) (mode p f u i) = 𝟘 :=
        ff_buffer_arms_orthogonal p f.node f.arity k u (fun h => hk (congrArg Child.idx h)) o i
    have hw : B p (ffLateralOut p f o) (mode p f u i) = 𝟘 :=
        ff_buffer_arms_orthogonal p f.node f.arity f.out u (fun h => ho (congrArg Child.idx h.symm)) o i
    have he := ff_lateral_other_cut_fixed p f false u ho hi (mode p f u i)
    have hm : omegaHaarCompletion_reminimize p (ffBufferRead f.node f.arity u) (mode p f u i) =
        mode p f u i := ff_buffer_read_same p f.node f.arity u i
    rw [hm] at he
    unfold ewBridgeOutletStep
    rw [cl104_rot_spectator p f k b _ hu hw]
    refine ⟨?_,he⟩
    change E p (ffWindowDirection p f false n) (E p (cl104OutletCellCutExpr p f k b) _) = _
    rw [cl104_outlet_cell_cut_expr_eval,cl104_rot_spectator p f k b _ hu hw]
    exact free_axis p f u ho hi i n

theorem delayed (f : FFLateralSite) (k : Child (r248Arity f.arity))
    (ho : k.idx ≠ f.out.idx) (b i n : TreeN) (hi : <ₙ (s i) n) :
    E p (outlet p f k b n) (ffLateralOut p f (s i)) = ewBridgeOutletStep p f k b (ffLateralOut p f (s i)) := by
    change E p (ffWindowDirection p f false n) (E p (cl104OutletCellCutExpr p f k b) _) = _
    rw [cl104_outlet_cell_cut_expr_eval,ewBridgeOutletStep,cl104_rot_spectator p f k b _
        (cl104_gUV p f k ho _) (cl104_gVVne p f _ _ (Ne.symm (TreeN.succ_ne_zero i)))]
    exact flight p f (s i) n hi


variable (c : Ports) (b : TreeN) (t : K)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g
local notation "Y" => ffLateralOut p h
local notation "U" => cl104U p g c.k
local notation "W" => spare p c
local notation "F" => drive p c b t
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "r" => (a*a)
local notation "M" => ray p c b t

theorem on_bank (n : TreeN) (hn : <ₙ o n) : E p (paired p c b n) U = run p c b U := by
    change E p (outlet p h c.k b n) (E p (outlet p g c.k b n) U) = _
    have hu : E p (outlet p h c.k b n) U = ewBridgeOutletStep p h c.k b U :=
        bank p h c.k c.lo c.li b n hn
    have hx : E p (outlet p h c.k b n) (X (s o)) = ewBridgeOutletStep p h c.k b (X (s o)) :=
        (foreign p h c.k c.g.first.out c.g.outOut c.g.outIn c.ko b (s o) n).1
    rw [bank p g c.k c.ko c.ki b n hn,run,cl104_step_u p g c.k c.ko c.ki,
        r181ResponseEval_add,r181ResponseEval_scale,r181ResponseEval_scale,hu,hx,
        cl104_step_add p h c.k,cl104_step_scale p h c.k,cl104_step_scale p h c.k]

theorem on_spare (n : TreeN) : E p (paired p c b n) W = run p c b W := by
    change E p (outlet p h c.k b n) (E p (outlet p g c.k b n) W) = _
    have hu : E p (outlet p g c.k b n) W = ewBridgeOutletStep p g c.k b W :=
        older p g c.k c.ko c.ki b n
    have he : ewBridgeOutletStep p g c.k b W = W := by
        apply RetentionFeedback.unit_on_axis p _ _ (spare_unit p c)
        · rw [cl104_step_pair p g c.k c.ko,spare_unit]
        · rw [ewBridgeOutletStep,cl104_rot_spectator p g c.k b _ (bank_spare p c) (x_spare p c o)]
          have hl := ff_lateral_other_cut_fixed p g false c.k c.ko c.ki W
          have hr : omegaHaarCompletion_reminimize p (ffBufferRead c.g.first.node c.g.first.arity c.k) W = W :=
            ff_buffer_read_same p c.g.first.node c.g.first.arity c.k (s o)
          rw [hr] at hl
          rw [hl,spare_unit]
    rw [hu,run,he]
    exact older p h c.k c.lo c.li b n

theorem on_write (n i : TreeN) (hi : <ₙ (s i) n) (w : K × K) :
    E p (paired p c b n) (write p c i w) = run p c b (write p c i w) := by
    have hx : E p (paired p c b n) (X (s i)) = run p c b (X (s i)) := by
        change E p (outlet p h c.k b n) (E p (outlet p g c.k b n) (X (s i))) = _
        rw [delayed p g c.k c.ko b i n hi,run,cl104_step_vs p g c.k c.ko]
        exact (foreign p h c.k c.g.first.out c.g.outOut c.g.outIn c.ko b (s (s i)) n).1
    have hy : E p (paired p c b n) (Y (s i)) = run p c b (Y (s i)) := by
        change E p (outlet p h c.k b n) (E p (outlet p g c.k b n) (Y (s i))) = _
        have hh := foreign p g c.k c.g.secondOut (Ne.symm c.g.outOut) (Ne.symm c.g.inOut) c.lo b (s i) n
        have hl : E p (outlet p g c.k b n) (Y (s i)) = Y (s i) := hh.1.trans hh.2
        have hr : ewBridgeOutletStep p g c.k b (Y (s i)) = Y (s i) := hh.2
        rw [hl,run,hr]
        exact delayed p h c.k c.lo b i n hi
    rw [write,r181ResponseEval_add,r181ResponseEval_scale,r181ResponseEval_scale,hx,hy]
    unfold run
    rw [cl104_step_add p g c.k,cl104_step_add p h c.k,cl104_step_scale p g c.k,
        cl104_step_scale p g c.k,cl104_step_scale p h c.k,cl104_step_scale p h c.k]

theorem on_memory (n : TreeN) (hn : <ₙ o n) (d : Bool) :
    E p (paired p c b n) (M d) = run p c b (M d) := by
    cases d
    · exact on_bank p c b n hn
    · change E p (paired p c b n) (A p (S p (t*(a+a)) U) (S p (t*(q*q)) W)) = run p c b (A p _ _)
      rw [r181ResponseEval_add,r181ResponseEval_scale,r181ResponseEval_scale,on_bank p c b n hn,on_spare]
      unfold run
      rw [cl104_step_add p g c.k,cl104_step_add p h c.k,cl104_step_scale p g c.k,
          cl104_step_scale p g c.k,cl104_step_scale p h c.k,cl104_step_scale p h c.k]


theorem shift_iter (f : H p → H p) (m : TreeN) (x : H p) :
    I p f (s m) x = I p f m (f x) := by
    induction m with
    | nil => rfl
    | cons u m ih =>
      cases u
      exact congrArg f ih

theorem distribute (f : H p → H p) (ha : ∀ x y, f (A p x y) = A p (f x) (f y))
    (hs : ∀ u x, f (S p u x) = S p u (f x)) (m : TreeN) (u : K) (x y : H p) :
    I p f m (A p (S p u x) y) = A p (S p u (I p f m x)) (I p f m y) := by
    induction m with
    | nil => rfl
    | cons k m ih =>
      cases k
      rw [cnnaMemory_iter,ih,ha,hs]
      rfl

variable (weak : Bool) (e : R) (he : ∀ x, E p e x = correct p c b t weak x)
local notation "T" => (fun n => R181ResponseExpr.product e (paired p c b n))

include he in
theorem march (m n j : TreeN) (hm : ≤ₙ (s j + m) n) (w : K × K) :
    I p (E p (T n)) m (write p c j w) = I p (F weak) m (write p c j w) := by
    induction m generalizing j with
    | nil => rfl
    | cons u m ih =>
      cases u
      have h₁ : <ₙ (s j) n := TreeN.lt_of_lt_of_le
        (TreeN.lt_of_le_of_lt (TreeN.le_add_right (s j) m) (TreeN.lt_succ_self _))
        (by rw [← TreeN.add_succ]; exact hm)
      have h₂ : ≤ₙ (s (s j)+m) n := by
          rw [TreeN.succ_add,← TreeN.add_succ]
          exact hm
      have hw : E p (T n) (write p c j w) = write p c (s j) w := by
          change E p e (E p (paired p c b n) (write p c j w)) = _
          rw [on_write p c b n j h₁,he]
          exact fly p c b t weak j w
      change I p (E p (T n)) (s m) (write p c j w) = I p (F weak) (s m) (write p c j w)
      rw [shift_iter,shift_iter p (F weak),hw,fly]
      exact ih (s j) h₂

include he in
theorem horizon (ht : (𝟙+r)*t=𝟙) (m n : TreeN) (hm : ≤ₙ m n) (first : Bool) :
    I p (E p (T n)) m (M first) = I p (F weak) m (M first) := by
    induction m generalizing first with
    | nil => rfl
    | cons u m ih =>
      cases u
      have hn : <ₙ o n := TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ m) hm
      have h₁ : ≤ₙ m n := TreeN.le_of_lt (TreeN.lt_of_succ_le hm)
      have h₂ : ≤ₙ (s o+m) n := by
          rw [TreeN.succ_add,TreeN.zero_add]
          exact hm
      have hf : E p (T n) (M first) = F weak (M first) := by
          change E p e (E p (paired p c b n) (M first)) = _
          rw [on_memory p c b t n hn,he]
          rfl
      change I p (E p (T n)) (s m) (M first) = I p (F weak) (s m) (M first)
      rw [shift_iter,shift_iter p (F weak),hf,on_ray p c b t ht,
          distribute p _ (r181ResponseEval_add p (T n)) (r181ResponseEval_scale p (T n)),
          distribute p _ (linear_add p c b t weak) (linear_scale p c b t weak),
          ih h₁,march p c b t weak e he m n o h₂]

end CNNA.WindowExact

