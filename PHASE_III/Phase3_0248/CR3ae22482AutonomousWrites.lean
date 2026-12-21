import Phase3_0247.CR56640a52MemoryOrigin
import Phase3_0187.GenesisDRPPortInverse

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.AutonomousWrites
open Energy MemoryTrain MemoryOrigin

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "D" => ffDRPRecordCoordinates
local notation "W" => ffDRPProtectedRound
local notation "C" => ffDRPRegisterCut
local notation "T" => ffDRPStoredTrain
local notation "Rds" => ffDRPProtectedRounds
local notation "st" => ffDRPState
local notation "back" => ffDRPBackMouth
local notation "mem" => ffDRPBackMemory
local notation "i2" => s (s o)
local notation "i4" => s (s i2)

abbrev Input := R × R × List R × R × R

variable (p : N) (g : FFLateralSite) (f : TreeN)

def realize (z : Input) : H p :=
    st p g f z.1 z.2.1 z.2.2.1 [z.2.2.2.1+z.2.2.2.2,z.2.2.2.1 + -z.2.2.2.2]

def before (v : R × R) (z : Input) : Input :=
    let L := z.2.2.2.1+z.2.2.2.2
    let J := z.2.2.2.1 + -z.2.2.2.2
    let m := mem g f L z.2.1
    (back g f J m,mem g f J m,back g f L z.2.1 :: z.1 :: z.2.2.1,v)

def load : List (R × R) → Input
    | [] => (𝟘,𝟘,[],𝟘,𝟘)
    | v :: vs => before g f v (load vs)

def start (vs : List (R × R)) : H p := realize p g f (load g f vs)

theorem load_step (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (v : R × R) (z : Input) :
    W p g f (realize p g f (before g f v z)) =
        A p (realize p g f z) (ffDRPStored p g v.1 v.2 i2) := by
    obtain ⟨a,t,xs,c,d⟩ := z
    let L := c+d
    let J := c + -d
    let m := mem g f L t
    obtain ⟨u,w⟩ := ff_drp_port_inverse_backward g f L t
    obtain ⟨u',w'⟩ := ff_drp_port_inverse_backward g f J m
    change W p g f (st p g f (back g f J m) (mem g f J m) (back g f L t :: a :: xs)
        [v.1+v.2,v.1 + -v.2]) = _
    rw [ff_drp_protected_driven_block p g h f hf]
    rw [w',u',show m = mem g f L t from rfl,w,u]
    rfl

theorem input_dark (h : g.arity = o) (z : Input) (b : Bool) :
    P p (C g b) (realize p g f z) = Z p := by
    let l := ffDRPRegisterLane g b
    have hr : TreeN.PathLE i2 l.out.idx := by
        cases b
        · exact TreeN.le_refl _
        · change TreeN.PathLE i2 i4
          decide
    have hn (a : Child (r248Arity g.arity)) : l.out.idx ≠ a.idx := by
        have ha : TreeN.PathLT a.idx (s (s g.arity)) := a.lt
        have hb : TreeN.PathLT a.idx i2 :=
            (congrArg (fun k => TreeN.PathLT a.idx (s (s k))) h) ▸ ha
        exact fun e => TreeN.lt_irrefl _ (e ▸ TreeN.lt_of_lt_of_le hb hr)
    have hd (a : Child (r248Arity g.arity)) :
        R251EdgeDisjoint (C g b) (ffBufferRead g.node g.arity a) := by
        cases b <;> apply r188SeparatedCones_disjoint <;>
            exact omega_distinct_child_cones o g.node _ _ (hn a)
    have ho : P p (C g b) (ffLateralOut p g o) = Z p := by
        have e : P p (ffBufferRead g.node g.arity g.out) (ffLateralOut p g o) =
            ffLateralOut p g o := ff_buffer_read_same p g.node g.arity g.out o
        rw [← e]
        exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (hd g.out)
    have ht (j : TreeN) (xs : List R) : P p (C g b) (ffDRPTrain p g j xs) = Z p := by
        induction xs generalizing j with
        | nil => exact omegaHaarCompletion_reminimize_zero p _
        | cons a xs ih =>
            have hm : P p (C g b) (ffLateralIn p g j) = Z p := by
                have e : P p (ffBufferRead g.node g.arity g.inlet) (ffLateralIn p g j) =
                    ffLateralIn p g j := ff_buffer_read_same p g.node g.arity g.inlet j
                rw [← e]
                exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (hd g.inlet)
            rw [ffDRPTrain,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
                hm,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add,ih]
    have hf : R251EdgeDisjoint (C g b) (ffRecordForeign g f) := by
        have hs (c : Child (r248Arity i4)) (hc : c.idx ≠ g.out.idx) :
            R251EdgeDisjoint (ffBufferRead g.node i4 c) (ffRecordForeign g f) := by
            apply r188SeparatedCones_disjoint
            intro v hv
            obtain ⟨t,he⟩ := hv.2
            let a : Child (r248Arity g.arity) := Child.first (TreeN.zero_lt_succ (s g.arity))
            have he' : OmegaInCone o (omegaStep o g.node g.out.idx) v := by
                refine ⟨t ++ [a.idx],?_⟩
                rw [← omega_descend_comp]
                exact he
            exact omega_distinct_child_cones o g.node _ _ hc v ⟨hv.1,he'⟩
        cases b
        · exact hs (ffDRPRegisterLane g false).out (hn g.out)
        · exact hs (ffDRPRegisterLane g true).out (hn g.out)
    have hv : P p (C g b) (ffRecordTransverse p g f) = Z p := by
        unfold ffRecordTransverse omegaHaarAngleTransverse
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hf,
            omegaHaarCompletion_reminimize_scale,ho,omegaHaarCompletion_scale_zeroVector]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    unfold realize ffDRPState
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,ho,hv,ht,
        EventOrder.bank_dark p g h,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

theorem start_empty : start p g f [] = Z p := by
    simp only [start,load,realize,ffDRPState,ffDRPTrain,ffDRPBank,
        zero_add,neg_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem start_dark (h : g.arity = o) (xs : List (R × R)) (b : Bool) :
    P p (C g b) (start p g f xs) = Z p := input_dark p g f h _ b

theorem advance (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (v : R × R) (xs ys : List (R × R)) :
    W p g f (A p (start p g f (v :: xs)) (T p g i2 ys)) =
        A p (start p g f xs) (T p g i2 (v :: ys)) := by
    rw [ff_drp_protected_round_add,ff_drp_protected_train_advance p g h f o]
    rw [start,load,load_step p g f h hf,omegaHaarCompletion_add_assoc]
    rfl

theorem move_front (x : H p) (n : TreeN) :
    Rds p g f x (s n) = Rds p g f (W p g f x) n := by
    induction n with
    | nil => rfl
    | cons c n ih =>
        cases c
        change W p g f (Rds p g f x (s n)) = W p g f (Rds p g f (W p g f x) n)
        rw [ih]

theorem run_prefix (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (xs ys zs : List (R × R)) :
    Rds p g f (A p (start p g f (xs ++ ys)) (T p g i2 zs)) (MemoryOrigin.length xs) =
        A p (start p g f ys) (T p g i2 (xs.reverse ++ zs)) := by
    induction xs generalizing zs with
    | nil => rfl
    | cons v xs ih =>
        rw [List.cons_append,MemoryOrigin.length,move_front,advance p g f h hf,ih,
            List.reverse_cons,List.append_assoc,List.singleton_append]

theorem unforced (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (xs ys : List (R × R)) :
    Rds p g f (start p g f (xs ++ ys)) (MemoryOrigin.length xs) =
        A p (start p g f ys) (T p g i2 xs.reverse) := by
    have e := run_prefix p g f h hf xs ys []
    rw [List.append_nil,ffDRPStoredTrain,omegaHaarCompletion_add_zero] at e
    exact e

theorem finish (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (xs : List (R × R)) :
    Rds p g f (start p g f xs) (MemoryOrigin.length xs) = T p g i2 xs.reverse := by
    have e := unforced p g f h hf xs []
    rwa [List.append_nil,start_empty,omegaHaarCompletion_zero_add] at e

theorem prefix_cut (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (xs ys : List (R × R)) (b : Bool) :
    P p (C g b) (Rds p g f (start p g f (xs ++ ys)) (MemoryOrigin.length xs)) =
        P p (C g b) (T p g i2 xs.reverse) := by
    rw [unforced p g f h hf,omegaHaarCompletion_reminimize_add,start_dark p g f h,
        omegaHaarCompletion_zero_add]

theorem prefix_coordinates (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (xs ys : List (R × R)) (b : Bool) (k : TreeN) :
    D p g (Rds p g f (start p g f (xs ++ ys)) (MemoryOrigin.length xs)) b k =
      profile xs.reverse b k := by
    rw [← ff_drp_record_coords_regional,prefix_cut p g f h hf,ff_drp_record_coords_regional,
        read_all p g h]

theorem one_step_energy (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (v : R × R) (xs : List (R × R)) :
    E p (start p g f (v :: xs)) = E p (start p g f xs) +
        (v.1*v.1*(𝟙+𝟙)+v.2*v.2*(𝟙+𝟙)) := by
    let x := start p g f xs
    let y := ffDRPStored p g v.1 v.2 i2
    have h₀ : ffDRPBankProject p g x = Z p := by
        unfold ffDRPBankProject x
        rw [start_dark p g f h,start_dark p g f h,omegaHaarCompletion_add_zero]
    have h₁ : ffDRPBankProject p g y = y := ff_drp_bank_project_stored p g _ _ _
    have orth : omegaHaarCompletion_pair p x y = 𝟘 := by
        rw [← h₁,← ff_drp_bank_project_selfAdjoint,h₀,omegaHaarCompletion_pair_zero_left]
    have tot : E p (A p x y) = E p x + E p y := by
        rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_comm p y x,orth,add_zero,zero_add,
            omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    have ey : E p y = v.1*v.1*(𝟙+𝟙)+v.2*v.2*(𝟙+𝟙) := by
        rw [← h₁,ff_drp_bank_project_energy]
        unfold y
        rw [(ff_drp_protected_fixed_energy p g _ _ _).1,(ff_drp_protected_fixed_energy p g _ _ _).2]
    have eq : W p g f (start p g f (v :: xs)) = A p x y := load_step p g f h hf v _
    rw [← ff_drp_protected_rounds_energy p g h f _ (s o)]
    change E p (W p g f (start p g f (v :: xs))) = _
    rw [eq,tot,ey]

def cost : List (R × R) → R
    | [] => 𝟘
    | v :: vs => cost vs + (v.1*v.1*(𝟙+𝟙)+v.2*v.2*(𝟙+𝟙))

theorem ledger (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (xs : List (R × R)) (n : TreeN) :
    E p (Rds p g f (start p g f xs) n) = cost xs := by
    rw [ff_drp_protected_rounds_energy p g h]
    induction xs with
    | nil =>
        rw [start_empty,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
        rfl
    | cons v xs ih => rw [one_step_energy p g f h hf,ih,cost]

local notation "F" => ffDRPSourceCoordinate
local notation "B" => omegaHaarCompletion_pair

theorem first_only (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (b : Bool)
    (xs : List (R × R)) :
    let x := Rds p g f (start p g f (pulse b :: xs)) (s o)
    P p (C g (!b)) x = Z p ∧ D p g x b o = 𝟙 ∧ FirstLabel p g x o b := by
    intro x
    have hc (d : Bool) : P p (C g d) x = P p (C g d) (history p g [b]) :=
        prefix_cut p g f h hf [pulse b] xs d
    have he (d : Bool) (k : TreeN) : D p g x d k = profile [pulse b] d k :=
        prefix_coordinates p g f h hf [pulse b] xs d k
    have hs : Single (channel (pulse b)) b := by
        cases b <;> exact ⟨Ne.symm TreeR.zero_ne_one,rfl⟩
    refine ⟨?_,?_,channel (pulse b),⟨funext (fun d => he d o),?_,?_⟩,hs⟩
    · rw [hc]
      exact ((MemoryTrain.exclusive_iff p g h [b] b f o).mpr
          ⟨List.mem_cons_self,by cases b <;> decide⟩).2
    · rw [he]
      cases b <;> rfl
    · intro hh
      cases b
      · exact TreeR.zero_ne_one hh.1.symm
      · exact TreeR.zero_ne_one hh.2.symm
    · intro k hk hh
      cases hk
      unfold row at hh
      exact hh ⟨he _ _,he _ _⟩

theorem autonomous_opposites (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (b : Bool) (n : TreeN) :
    let x := start p g f [pulse b,pulse (!b)]
    let y := W p g f x
    let z := Rds p g f x (i2+n)
    (∀ d, P p (C g d) x = Z p) ∧ FirstLabel p g y o b ∧ P p (C g (!b)) y = Z p ∧
    FirstLabel p g z (s n) b ∧ D p g z b (s n) = 𝟙 ∧ D p g z (!b) n = 𝟙 ∧
    E p (P p (C g b) z) = 𝟙+𝟙 ∧ E p (P p (C g (!b)) z) = 𝟙+𝟙 ∧
    E p z = E p x ∧ E p x = (𝟙+𝟙)+(𝟙+𝟙) := by
    intro x y z
    have hz : z = Rds p g f (history p g [!b,b]) n := by
        unfold z x
        rw [TreeN.succ_add,TreeN.succ_add,TreeN.zero_add,move_front,move_front]
        have e : W p g f (W p g f (start p g f [pulse b,pulse (!b)])) = history p g [!b,b] :=
            finish p g f h hf [pulse b,pulse (!b)]
        rw [e]
    obtain ⟨he,_,hl⟩ := first_only p g f h hf b [pulse (!b)]
    refine ⟨start_dark p g f h _,hl,he,?_,?_,?_,?_,?_,ff_drp_protected_rounds_energy p g h f _ _,?_⟩
    · rw [hz]
      exact (one_origin_two_records p g h b f n).1
    · rw [hz]
      exact (ordered_pair_reads p g h b f n).2.2.1
    · rw [hz]
      exact (ordered_pair_reads p g h b f n).2.2.2
    · rw [hz]
      cases b
      · exact (ordered_pair_reads p g h false f n).1
      · exact (ordered_pair_reads p g h true f n).2.1
    · rw [hz]
      cases b
      · exact (ordered_pair_reads p g h false f n).2.1
      · exact (ordered_pair_reads p g h true f n).1
    · change E p (Rds p g f (start p g f [pulse b,pulse (!b)]) o) = _
      rw [ledger p g f h hf]
      cases b <;> simp only [cost,pulse,Bool.not_false,Bool.not_true,one_mul,zero_mul,add_zero,zero_add]

theorem source_read (hf : TreeN.PathLE g.arity f)
    (v : R × R) (t : R) (d : Bool) :
    F p g (realize p g f (𝟘,t,[],v)) d = channel v d := by
    let a := ffDRPPacket p g o d
    have hm (j : TreeN) : P p (ffBufferRead g.node g.arity g.out) (ffLateralOut p g j) =
        ffLateralOut p g j := ff_buffer_read_same p g.node g.arity g.out j
    have fixed : P p (ffBufferRead g.node g.arity g.out) a = a := by
        unfold a ffDRPPacket
        rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,hm,hm]
    have eq : F p g (realize p g f (𝟘,t,[],v)) d = F p g (realize p g f (𝟘,𝟘,[],v)) d := by
        unfold ffDRPSourceCoordinate
        rw [← show P p (ffBufferRead g.node g.arity g.out) (ffDRPPacket p g o d) =
            ffDRPPacket p g o d from fixed,omegaHaarCompletion_reminimize_selfAdjoint,
            omegaHaarCompletion_reminimize_selfAdjoint]
        unfold realize
        exact congrArg (fun x => ofQ (eps (K := QStar) TreeN.one) * B p a x)
            (ff_drp_same_local_initial p g f hf 𝟘 t 𝟘 [] _)
    rw [eq]
    simp only [realize,ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    exact MemoryTrain.incoming p g v.1 v.2 d

def raw (v : R × R) := realize p g TreeN.one (𝟘,𝟘,[𝟙,𝟘],v)

def q : R := ofQ (eps (K := QStar) TreeN.one * ffDRPCQ)

theorem q_value : q ≠ 𝟘 ∧ q + q = ofQ ffDRPCQ := by
    have he : q + q = ofQ ffDRPCQ := by
        unfold q
        rw [← ofQ_add,← right_distrib,show eps (K := QStar) TreeN.one + eps TreeN.one = 𝟙 from (eps_succ_add o).trans eps_zero,one_mul]
    refine ⟨fun hz => ?_,he⟩
    rw [hz,zero_add,← TreeR.ofQ_zero] at he
    exact (of_decide_eq_false (inst := decEqK ffDRPCQ 𝟘) (by decide +kernel)) (TreeR.ofQ_injective he.symm)

theorem raw_one (h : g.arity = o) (v : R × R) :
    W p g TreeN.one (raw p g v) =
        A p (realize p g TreeN.one (𝟘,-omegaRealTwo,[],q,q))
          (T p g i2 [v]) := by
    have hf : TreeN.PathLE g.arity TreeN.one := h ▸ TreeN.PathLE.zero_le _
    unfold raw realize
    dsimp only
    rw [ff_drp_protected_driven_block p g h TreeN.one hf]
    simp only [ffDRPEmit,ffDRPNext,zero_mul,one_mul,add_zero,q_value.2,
        (ff_drp_binary_ternary_coeffs g h).1,add_neg_cancel,ffDRPStoredTrain,omegaHaarCompletion_add_zero]

theorem raw_two (h : g.arity = o) (v : R × R) (d : Bool) :
    D p g (W p g TreeN.one (W p g TreeN.one (raw p g v))) d o = q := by
    have hf : TreeN.PathLE g.arity TreeN.one := h ▸ TreeN.PathLE.zero_le _
    rw [ff_drp_exact_regional_update p g h]
    change F p g (W p g TreeN.one (raw p g v)) d = q
    rw [raw_one p g h,ffDRPSourceCoordinate,omegaHaarCompletion_pair_add_right,left_distrib]
    change F p g (realize p g TreeN.one (𝟘,-omegaRealTwo,[],q,q)) d +
      F p g (T p g i2 [v]) d = q
    rw [source_read p g TreeN.one hf,source_dark p g h,add_zero]
    cases d <;> rfl

theorem raw_rewrite (h : g.arity = o) (b : Bool) (n : TreeN) :
    let x := raw p g (pulse b)
    let y := W p g TreeN.one x
    let z := Rds p g TreeN.one x (i2+n)
    (∀ d, P p (C g d) x = Z p) ∧ P p (C g (!b)) y = Z p ∧ D p g y b o = 𝟙 ∧
    D p g z b (s n) = 𝟙 ∧ (∀ d, D p g z d n = q) ∧
    D p g z (!b) n ≠ 𝟘 ∧ E p z = E p x := by
    intro x y z
    have hy (d : Bool) : P p (C g d) y = P p (C g d) (history p g [b]) := by
        unfold y x
        rw [raw_one p g h,omegaHaarCompletion_reminimize_add,input_dark p g TreeN.one h,
          omegaHaarCompletion_zero_add]
        rfl
    have hv : D p g y b o = 𝟙 := by
        rw [← ff_drp_record_coords_regional,hy,ff_drp_record_coords_regional]
        exact competitor p g h [] [] b
    have hx : z = Rds p g TreeN.one (W p g TreeN.one y) n := by
        unfold z
        rw [TreeN.succ_add,TreeN.succ_add,TreeN.zero_add,move_front,move_front]
    have hh (d : Bool) : D p g z d n = q := by
        rw [hx]
        have e := ff_drp_bank_older_coordinate_exact p g h TreeN.one (W p g TreeN.one y) n o d
        rw [TreeN.zero_add] at e
        exact e.trans (raw_two p g h (pulse b) d)
    refine ⟨input_dark p g TreeN.one h _,?_,hv,?_,hh,?_,ff_drp_protected_rounds_energy p g h _ _ _⟩
    · rw [hy]
      exact ((MemoryTrain.exclusive_iff p g h [b] b TreeN.one o).mpr
          ⟨List.mem_cons_self,by cases b <;> decide⟩).2
    · rw [hx]
      have e := ff_drp_bank_older_coordinate_exact p g h TreeN.one (W p g TreeN.one y) n (s o) b
      rw [TreeN.succ_add,TreeN.zero_add] at e
      rw [e,ff_drp_exact_regional_update p g h]
      exact hv
    · rw [hh]
      exact q_value.1

end LocalStar.Rootless.AutonomousWrites
