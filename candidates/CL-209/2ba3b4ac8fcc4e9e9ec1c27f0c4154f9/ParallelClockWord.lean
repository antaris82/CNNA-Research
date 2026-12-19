import Rootless_Global.G716HaarResponseHistories
import Rootless_Global.G568HaarResponseCovariance
import Phase3_0148.GenesisEdgePreparation
import Phase3_0201.FoilO4GlobalClock
import Phase3_0152.PrimitiveWordEval

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ParallelClockWord
open Energy FTree Ground

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair

structure Block where
  outer : OmegaHaarAnchorIndex
  left : OmegaHaarAnchorIndex
  right : OmegaHaarAnchorIndex
  left_le : OmegaHaarAnchorLE left outer
  right_le : OmegaHaarAnchorLE right outer

def inBlock (p : N) (b : Block) (x : H p) : Prop := P p b.outer x = x

def apart (b c : Block) : Prop := r185AnchorDisjoint b.outer c.outer

theorem apart_symm {b c : Block} (h : apart b c) : apart c b :=
  r185AnchorDisjoint_symm _ _ h

def separated : List Block → Prop
  | [] => True
  | b::bs => (∀ c ∈ bs, apart b c) ∧ separated bs

def single (p : N) (b : Block) (x : H p) : H p :=
  omegaHaarCompletion_responseStep p b.left b.right x

def double (p : N) (b : Block) (x : H p) : H p := single p b (single p b x)

private theorem inner_reflection_keeps (p : N) (a e : OmegaHaarAnchorIndex)
    (ha : OmegaHaarAnchorLE a e) (x : H p) (hx : P p e x = x) :
    P p e (omegaHaarCompletion_reflection p a x) = omegaHaarCompletion_reflection p a x := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_nested_up p a e ha, hx]

theorem single_keeps (p : N) (b : Block) (x : H p) (hx : inBlock p b x) :
    inBlock p b (single p b x) :=
  inner_reflection_keeps p b.left b.outer b.left_le _
    (inner_reflection_keeps p b.right b.outer b.right_le _ hx)

theorem double_keeps (p : N) (b : Block) (x : H p) (hx : inBlock p b x) :
    inBlock p b (double p b x) :=
  single_keeps p b _ (single_keeps p b x hx)

private theorem off_projection (p : N) (a : OmegaHaarAnchorIndex) (b c : Block)
    (ha : OmegaHaarAnchorLE a b.outer) (h : apart b c) (x : H p) (hx : inBlock p c x) :
    P p a x = Z p := by
  change P p c.outer x = x at hx
  rw [← hx]
  exact omegaHaarCompletion_reminimize_disjoint_zero p a c.outer x
    (r185AnchorDisjoint_down _ _ _ _ ha ⟨TreeN.le_refl _,.origin⟩ h)

theorem single_off (p : N) (b c : Block) (h : apart b c) (x : H p) (hx : inBlock p c x) :
    single p b x = x :=
  r186Step_commonKernel_fixed p b.left b.right x
    (off_projection p b.left b c b.left_le h x hx)
    (off_projection p b.right b c b.right_le h x hx)

theorem double_off (p : N) (b c : Block) (h : apart b c) (x : H p) (hx : inBlock p c x) :
    double p b x = x := by
  unfold double
  rw [single_off p b c h x hx, single_off p b c h x hx]

def pairs : List Block → List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)
  | [] => []
  | b::bs => (b.left,b.right)::(b.left,b.right)::pairs bs

def run (p : N) (bs : List Block) (x : H p) : H p :=
  r181ResponseEval p (r186HistoryExpr (pairs bs)) x

theorem run_cons (p : N) (b : Block) (bs : List Block) (x : H p) :
    run p (b::bs) x = double p b (run p bs x) := by
  change r181ResponseEval p (r186ReflectionExpr b.left)
    (r181ResponseEval p (r186ReflectionExpr b.right)
    (r181ResponseEval p (r186ReflectionExpr b.left)
    (r181ResponseEval p (r186ReflectionExpr b.right) (run p bs x)))) = _
  simp only [r186ReflectionExpr_eval, double, single, omegaHaarCompletion_responseStep]

theorem run_off (p : N) (bs : List Block) (c : Block)
    (hd : ∀ b ∈ bs, apart b c) (x : H p) (hx : inBlock p c x) : run p bs x = x := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      rw [run_cons, ih (fun d hd' => hd d (List.mem_cons_of_mem _ hd'))]
      exact double_off p b c (hd b (List.mem_cons_self ..)) x hx

theorem run_selected (p : N) (bs : List Block) (hbs : separated bs)
    (b : Block) (hb : b ∈ bs) (x : H p) (hx : inBlock p b x) :
    run p bs x = double p b x := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
      change (∀ c ∈ bs, apart a c) ∧ separated bs at hbs
      rw [run_cons]
      rcases List.mem_cons.mp hb with he | ht
      · subst b
        rw [run_off p bs a (fun c hc => apart_symm (hbs.1 c hc)) x hx]
      · rw [ih hbs.2 ht]
        exact double_off p a b (hbs.1 b ht) _ (double_keeps p b x hx)

def repeatOp (f : H p → H p) : TreeN → H p → H p
  | [], x => x
  | _::n, x => f (repeatOp f n x)

theorem double_repeat_keeps (p : N) (b : Block) (n : TreeN) (x : H p) (hx : inBlock p b x) :
    inBlock p b (repeatOp (double p b) n x) := by
  induction n with
  | nil => exact hx
  | cons c n ih => exact double_keeps p b _ ih

theorem repeat_selected (p : N) (bs : List Block) (hbs : separated bs)
    (b : Block) (hb : b ∈ bs) (n : TreeN) (x : H p) (hx : inBlock p b x) :
    repeatOp (run p bs) n x = repeatOp (double p b) n x := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      rw [repeatOp, repeatOp, ih]
      exact run_selected p bs hbs b hb _ (double_repeat_keeps p b n x hx)

theorem run_pair (p : N) (bs : List Block) (x y : H p) :
    B p (run p bs x) (run p bs y) = B p x y := r186History_pair p (pairs bs) x y

theorem repeat_pair (p : N) (bs : List Block) (n : TreeN) (x y : H p) :
    B p (repeatOp (run p bs) n x) (repeatOp (run p bs) n y) = B p x y := by
  induction n with
  | nil => rfl
  | cons c n ih => rw [repeatOp,repeatOp,run_pair,ih]

theorem orthogonal_blocks (p : N) (b c : Block) (h : apart b c) (x y : H p)
    (hx : inBlock p b x) (hy : inBlock p c y) : B p x y = 𝟘 := by
  have hh := omegaHaarCompletion_reminimize_disjoint_pair_zero p b.outer c.outer x y h
  change P p b.outer x = x at hx
  change P p c.outer y = y at hy
  rwa [hx,hy] at hh

def siblingRoot (u : N) (i : TreeN) : N := omegaStep o u i

def actualBlock (u : N) (i b : TreeN) (c : Child (r248Arity b)) : Block where
  outer := r249Base (siblingRoot u i) (s b)
  left := r249Base (siblingRoot u i) b
  right := r249Deep (siblingRoot u i) b (s b) [c]
  left_le := ⟨TreeN.le_succ _,.origin⟩
  right_le := ⟨TreeN.le_refl _,OmegaSelectedWordReach.next (siblingRoot u i) .origin
    (omegaHaarStageChildIncl b (s b) (TreeN.le_succ _) c)⟩

theorem actual_blocks_apart (u : N) (i j b d : TreeN) (c : Child (r248Arity b))
    (e : Child (r248Arity d)) (h : i ≠ j) :
    apart (actualBlock u i b c) (actualBlock u j d e) :=
  p3gp_sibling_disjoint u (s b) (s d) i j h

private theorem commutator_enclosed (p : N) (b : Block) (x : H p) :
    inBlock p b (omegaHaarCompletion_commutator p b.left b.right x) := by
  unfold inBlock omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_nested_up p _ _ b.left_le,
    omegaHaarCompletion_reminimize_nested_up p _ _ b.right_le]

theorem local_chart_enclosed (u : N) (i b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    inBlock (siblingRoot u i) (actualBlock u i b c)
      (ffFoilAdjacentChart (siblingRoot u i) b c x y) := by
  let v := siblingRoot u i
  let d := actualBlock u i b c
  let w := r249Eta v b [c]
  have hw : P v d.left w = w := (p3cy_adjacent_angle_mode v b c).1
  have hbase : P v d.outer w = w := by
    have hh := omegaHaarCompletion_reminimize_nested_up v d.left d.outer d.left_le w
    rwa [hw] at hh
  have hc := commutator_enclosed v d w
  change P v d.outer (omegaHaarCompletion_commutator v d.left d.right w) = _ at hc
  change P v d.outer (A v (S v x w)
    (S v y (S v (ffFoilAdjacentNormalizer b)
      (omegaHaarCompletion_commutator v d.left d.right w)))) = _
  rw [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale, omegaHaarCompletion_reminimize_scale, hbase, hc]
  rfl

def chartAt (p u : N) (i b : TreeN) (c : Child (r248Arity b)) (x y : F) : H p :=
  omegaHaarCompletion_rebase (siblingRoot u i) p (ffFoilAdjacentChart (siblingRoot u i) b c x y)

theorem chart_enclosed (p u : N) (i b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    inBlock p (actualBlock u i b c) (chartAt p u i b c x y) := by
  unfold inBlock chartAt
  rw [← omegaHaarCompletion_reminimize_rebase, local_chart_enclosed u i b c x y]

theorem actual_chart_shared_ticks (p u : N) (i b : TreeN) (c : Child (r248Arity b))
    (bs : List Block) (hbs : separated bs) (hb : actualBlock u i b c ∈ bs)
    (n : TreeN) (x y : F) :
    repeatOp (run p bs) n (chartAt p u i b c x y) =
      repeatOp (double p (actualBlock u i b c)) n (chartAt p u i b c x y) :=
  repeat_selected p bs hbs _ hb n _ (chart_enclosed p u i b c x y)

structure Lane where
  label : TreeN
  width : TreeN
  port : Child (r248Arity width)

def laneBlock (u : N) (a : Lane) : Block := actualBlock u a.label a.width a.port

def laneBlocks (u : N) (ls : List Lane) : List Block := ls.map (laneBlock u)

theorem lanes_separated (u : N) (ls : List Lane)
    (hl : ls.Pairwise (fun a b => a.label ≠ b.label)) : separated (laneBlocks u ls) := by
  induction ls with
  | nil => trivial
  | cons a ls ih =>
      have h := List.pairwise_cons.mp hl
      change (∀ c ∈ laneBlocks u ls, apart (laneBlock u a) c) ∧ separated (laneBlocks u ls)
      refine ⟨?_,ih h.2⟩
      intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      exact actual_blocks_apart u a.label b.label a.width b.width a.port b.port (h.1 b hb)

theorem actual_lane_run (p u : N) (ls : List Lane)
    (hl : ls.Pairwise (fun a b => a.label ≠ b.label)) (a : Lane) (ha : a ∈ ls)
    (n : TreeN) (x y : F) :
    repeatOp (run p (laneBlocks u ls)) n (chartAt p u a.label a.width a.port x y) =
      repeatOp (double p (laneBlock u a)) n (chartAt p u a.label a.width a.port x y) :=
  actual_chart_shared_ticks p u a.label a.width a.port (laneBlocks u ls)
    (lanes_separated u ls hl) (List.mem_map_of_mem ha) n x y
def primitiveCuts : List Block → List OmegaHaarAnchorIndex
  | [] => []
  | b::bs => primitiveCuts bs ++ [b.right,b.left,b.right,b.left]

theorem primitive_cuts_evaluate (p : N) (bs : List Block) (x : H p) :
    p3psWord p (primitiveCuts bs) x = run p bs x := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      rw [primitiveCuts,run_cons]
      unfold p3psWord at ih ⊢
      rw [List.foldl_append,ih]
      rfl

private theorem count_append {V : Type} (xs ys : List V) :
    LocalStar.countL (xs ++ ys) = LocalStar.countL xs + LocalStar.countL ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change s (LocalStar.countL (xs ++ ys)) = (s (LocalStar.countL xs)) + LocalStar.countL ys
      rw [ih]
      rfl

def fourCuts : TreeN := s (s (s (s o)))

theorem exact_primitive_cut_count (bs : List Block) :
    LocalStar.countL (primitiveCuts bs) = LocalStar.countL bs * fourCuts := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      rw [primitiveCuts,count_append,ih]
      change LocalStar.countL bs * fourCuts + fourCuts = fourCuts + LocalStar.countL bs * fourCuts
      exact TreeN.add_comm _ _
def issuedCuts (bs : List Block) : TreeN → List OmegaHaarAnchorIndex
  | [] => []
  | _::n => issuedCuts bs n ++ primitiveCuts bs

theorem issued_cuts_evaluate (p : N) (bs : List Block) (n : TreeN) (x : H p) :
    p3psWord p (issuedCuts bs n) x = repeatOp (run p bs) n x := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      change p3psWord p (issuedCuts bs n ++ primitiveCuts bs) x =
        run p bs (repeatOp (run p bs) n x)
      have h : p3psWord p (issuedCuts bs n ++ primitiveCuts bs) x =
          p3psWord p (primitiveCuts bs) (p3psWord p (issuedCuts bs n) x) :=
        List.foldl_append
      rw [h,ih,primitive_cuts_evaluate]

theorem exact_issued_count (bs : List Block) (n : TreeN) :
    LocalStar.countL (issuedCuts bs n) = n * (LocalStar.countL bs * fourCuts) := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      cases c
      rw [issuedCuts,count_append,ih,exact_primitive_cut_count]
      change n * (LocalStar.countL bs * fourCuts) + (LocalStar.countL bs * fourCuts) =
        (LocalStar.countL bs * fourCuts) + n * (LocalStar.countL bs * fourCuts)
      exact TreeN.add_comm _ _
end LocalStar.Rootless.ParallelClockWord
#print axioms LocalStar.Rootless.ParallelClockWord.single_keeps
#print axioms LocalStar.Rootless.ParallelClockWord.double_keeps
#print axioms LocalStar.Rootless.ParallelClockWord.single_off
#print axioms LocalStar.Rootless.ParallelClockWord.double_off
#print axioms LocalStar.Rootless.ParallelClockWord.run_cons
#print axioms LocalStar.Rootless.ParallelClockWord.run_off
#print axioms LocalStar.Rootless.ParallelClockWord.run_selected
#print axioms LocalStar.Rootless.ParallelClockWord.double_repeat_keeps
#print axioms LocalStar.Rootless.ParallelClockWord.repeat_selected
#print axioms LocalStar.Rootless.ParallelClockWord.run_pair
#print axioms LocalStar.Rootless.ParallelClockWord.repeat_pair
#print axioms LocalStar.Rootless.ParallelClockWord.orthogonal_blocks
#print axioms LocalStar.Rootless.ParallelClockWord.actual_blocks_apart
#print axioms LocalStar.Rootless.ParallelClockWord.local_chart_enclosed
#print axioms LocalStar.Rootless.ParallelClockWord.chart_enclosed
#print axioms LocalStar.Rootless.ParallelClockWord.actual_chart_shared_ticks
#print axioms LocalStar.Rootless.ParallelClockWord.lanes_separated
#print axioms LocalStar.Rootless.ParallelClockWord.actual_lane_run
#print axioms LocalStar.Rootless.ParallelClockWord.primitive_cuts_evaluate
#print axioms LocalStar.Rootless.ParallelClockWord.exact_primitive_cut_count
#print axioms LocalStar.Rootless.ParallelClockWord.issued_cuts_evaluate
#print axioms LocalStar.Rootless.ParallelClockWord.exact_issued_count
