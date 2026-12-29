import ActualQuarterEdgeWord
import Phase3_0231.CL229OtherPower

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PrimitiveRowMark
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "J" k => Child (r248Arity k)
local notation "Cut" => OmegaHaarAnchorIndex
local notation "G" => omegaHaarCompletion_neg
local notation "U" => r163EdgeUnit
local notation "S" => omegaHaarCompletion_scale
local notation "d" => r86C_haarDist
local notation "run" => PrimitiveConjugateMark.run
local notation "signed" => PrimitiveConjugateMark.signed
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "row" => SignMask.row

def parity {ι : Type} : List ι → Bool
    | [] => false
    | _::L => !(parity L)

def rowParity (k : TreeN) : Bool := !(parity (Child.enum (r248Arity k)))

theorem sign_parity {ι : Type} (L : List ι) : PrimitiveStarParity.sign L = if parity L then (-𝟙 : F) else 𝟙 := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      change -PrimitiveStarParity.sign L = if !(parity L) then (-𝟙 : F) else 𝟙
      rw [ih]
      cases parity L
      · rfl
      · exact neg_neg _

theorem turn_parity (k : TreeN) : PrimitiveStarParity.turnSign k = if rowParity k then (-𝟙 : F) else 𝟙 := by
    unfold PrimitiveStarParity.turnSign rowParity
    rw [sign_parity]
    cases parity (Child.enum (r248Arity k))
    · rfl
    · exact neg_neg _

def rowWord (a : N) (n m : TreeN) : List Cut := p3dnReverseWord (PrimitiveStarParity.turnCuts a n m)

def rowError (n : TreeN) : F := r84C_sqrtR (ofQ (RootLayer.twice (RootLayer.twice (RootLayer.twice (inv (r249P n))))))

theorem row_run (p a : N) (n m : TreeN) (x : H p) :
    run p (rowWord a n m) x = signed p (rowParity n) (OtherRoot.move p a n m x) := by
    unfold PrimitiveConjugateMark.run rowWord
    rw [← p3ps_word_existing,PrimitiveStarParity.primitive_placed_turn,turn_parity]
    change S p (if rowParity n then (-𝟙 : F) else 𝟙) (OtherRoot.move p a n m x) = _
    cases rowParity n
    · exact omegaHaarCompletion_scale_one p _
    · exact PrimitiveConjugateMark.scale_neg p _

theorem row_bound (p a v : N) (n m c : TreeN) (hn : TreeN.PathLE (TurnBound.base v c) n)
    (hm : TreeN.PathLE n m) :
    d p (run p (rowWord a n m) (U p (v,c))) (signed p (xor (rowParity n) (row a v)) (U p (v,c))) ≤ rowError n := by
    rw [row_run,← PrimitiveConjugateMark.signed_comp,PrimitiveConjugateMark.signed_dist]
    apply ActualQuarterEdgeWord.dist_bound
    have h := TurnBound.estimate p a v c n m hn hm
    rw [SignMask.edge] at h
    exact h

theorem row_signed_bound (p a v : N) (n m c : TreeN) (hn : TreeN.PathLE (TurnBound.base v c) n)
    (hm : TreeN.PathLE n m) (b : Bool) :
    d p (run p (rowWord a n m) (signed p b (U p (v,c))))
      (signed p (xor (rowParity n) (row a v)) (signed p b (U p (v,c)))) ≤ rowError n := by
    rw [PrimitiveConjugateMark.run_signed,PrimitiveConjugateMark.signed_comp]
    have he : xor (xor (rowParity n) (row a v)) b = xor b (xor (rowParity n) (row a v)) := by
      cases rowParity n <;> cases row a v <;> cases b <;> rfl
    rw [he,← PrimitiveConjugateMark.signed_comp,PrimitiveConjugateMark.signed_dist]
    exact row_bound p a v n m c hn hm

def parentError (k : TreeN) : F := ActualQuarterEdgeWord.rootError k+(ActualQuarterEdgeWord.planeError k+ActualQuarterEdgeWord.freshError k)

def markerWord (p a : N) (k n m : TreeN) : List Cut := PrimitiveConjugateMark.mark (ActualQuarterEdgeWord.word p k) (rowWord a n m)

theorem marker_root_row (p a : N) (k n m : TreeN) (hk : TreeN.PathLE TreeN.one k) (hm : TreeN.PathLE n m)
    (j : (J k)) (hroot : TreeN.PathLE (TurnBound.base p j.idx) n)
    (hfresh : TreeN.PathLE (TurnBound.base (omegaStep o p j.idx) (r248Arity k)) n) :
    d p (run p (markerWord p a k n m) (U p (p,j.idx)))
      (signed p (xor (row a p) (row a (omegaStep o p j.idx))) (U p (p,j.idx))) ≤
      parentError k + (rowError n + (parentError k + rowError n)) := by
    let x := U p (p,j.idx)
    let y := G p (U p (ActualQuarterEdge.freshEdge p k j))
    let b := rowParity n
    let v := omegaStep o p j.idx
    have hy : d p (run p (rowWord a n m) y) (signed p (xor b (row a v)) y) ≤ rowError n :=
      row_signed_bound p a v n m (r248Arity k) hfresh hm true
    have hx : d p (run p (rowWord a n m) x) (signed p (xor b (row a p)) x) ≤ rowError n :=
      row_bound p a p n m j.idx hroot hm
    have h := PrimitiveConjugateMark.mark_sign_error p (ActualQuarterEdgeWord.word p k) (rowWord a n m) x y
      (xor b (row a p)) (xor b (row a v)) (parentError k) (rowError n) (rowError n)
      (ActualQuarterEdgeWord.edge_quarter p k hk j) hy hx
    have he : xor (xor b (row a p)) (xor b (row a v)) = xor (row a p) (row a v) := by
      cases b <;> cases row a p <;> cases row a v <;> rfl
    rw [he] at h
    exact h


theorem double_iter (p : N) (k m n : TreeN) (x : H p) :
    UnaryPath.iterate (ActualEvenMode.doubleStep p k m) n x = StarStride.orbit p k m (n+n) x := by
    induction n with
    | nil => rfl
    | cons i n ih =>
      cases i
      change ActualEvenMode.doubleStep p k m (UnaryPath.iterate (ActualEvenMode.doubleStep p k m) n x) =
        StarStride.orbit p k m (s n+s n) x
      rw [ih,TreeN.succ_add,TreeN.add_succ]
      rfl

def count (k : TreeN) : TreeN := s (RationalQuarterCrossing.quarterIndex (AdjacentEvenQuarter.doubleCos (StarCompression.gain k (s k))))

theorem word_power (p : N) (k : TreeN) (x : H p) :
    run p (ActualQuarterEdgeWord.word p k) x = OtherPower.power p p k (s k) (count k+count k) x := by
    unfold PrimitiveConjugateMark.run ActualQuarterEdgeWord.word
    rw [← p3ps_word_existing]
    unfold PrimitiveEvenQuarter.quarterCuts
    rw [PrimitiveEvenQuarter.run_repeated,double_iter]
    unfold OtherPower.power count
    rw [omegaHaarCompletion_rebase_id,omegaHaarCompletion_rebase_id]

theorem parent_offroot (p v : N) (c k : TreeN) (hpv : p ≠ v)
    (hn : TreeN.PathLE (TurnBound.base v c) k) :
    d p (run p (ActualQuarterEdgeWord.word p k) (U p (v,c))) (U p (v,c)) ≤ rowError k := by
    rw [word_power]
    apply ActualQuarterEdgeWord.dist_bound
    have h := OtherPower.comparison p p v c k (s k) (count k+count k) hpv hn (TreeN.le_succ k)
    have hc := TreeN.le_of_maxN_le_right hn
    let j : (J k) := ⟨c, TreeN.lt_succ_of_le (TreeN.le_trans hc (TreeN.le_succ k))⟩
    exact TreeR.le_trans h (RootLayer.root_bound v k (s k) j)

theorem marker_offroot (p a v : N) (k n m c : TreeN) (hpv : p ≠ v)
    (hk : TreeN.PathLE (TurnBound.base v c) k) (hn : TreeN.PathLE (TurnBound.base v c) n)
    (hm : TreeN.PathLE n m) :
    d p (run p (markerWord p a k n m) (U p (v,c))) (U p (v,c)) ≤
      rowError k + (rowError n + (rowError k + rowError n)) := by
    let x := U p (v,c)
    let b := xor (rowParity n) (row a v)
    have hc := row_bound p a v n m c hn hm
    have h := PrimitiveConjugateMark.mark_sign_error p (ActualQuarterEdgeWord.word p k) (rowWord a n m) x x b b
      (rowError k) (rowError n) (rowError n) (parent_offroot p v c k hpv hk) hc hc
    have he : xor b b = false := by cases b <;> rfl
    rw [he] at h
    exact h

theorem marker_selected_row (p : N) (k n m : TreeN) (hk : TreeN.PathLE TreeN.one k) (hm : TreeN.PathLE n m)
    (i j : (J k)) (hroot : TreeN.PathLE (TurnBound.base p j.idx) n)
    (hfresh : TreeN.PathLE (TurnBound.base (omegaStep o p j.idx) (r248Arity k)) n) :
    d p (run p (markerWord p (omegaStep o p i.idx) k n m) (U p (p,j.idx)))
      (signed p (decide (i = j)) (U p (p,j.idx))) ≤ parentError k + (rowError n + (parentError k + rowError n)) := by
    let a := omegaStep o p i.idx
    have h := marker_root_row p a k n m hk hm j hroot hfresh
    have h0 : row a p = false := decide_eq_false (omega_step_ne_self o p i.idx)
    rw [h0] at h
    have he : row a (omegaStep o p j.idx) = decide (i = j) := by
      by_cases hj : i = j
      · subst j
        unfold SignMask.row a
        rw [decide_eq_true rfl,decide_eq_true rfl]
      · have ha : a ≠ omegaStep o p j.idx := by
          intro he
          have hh := congrArg (omegaIncoming o) he
          unfold a at hh
          rw [omegaIncoming_step,omegaIncoming_step] at hh
          exact hj (Child.ext hh)
        unfold SignMask.row
        rw [decide_eq_false ha,decide_eq_false hj]
    rw [he] at h
    have hf : xor false (decide (i = j)) = decide (i = j) := by cases decide (i = j) <;> rfl
    rw [hf] at h
    exact h

end LocalStar.Rootless.PrimitiveRowMark
