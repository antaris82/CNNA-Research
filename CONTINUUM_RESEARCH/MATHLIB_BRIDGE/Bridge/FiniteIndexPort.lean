import PrimitiveTree.FiniteChild
import Init.Data.List.FinRange

namespace CNNAComparison.IndexPort

def count (n : TreeN) : Nat := n.length

def path : Nat → TreeN
  | 0 => TreeN.zero
  | n+1 => TreeN.succ (path n)

theorem count_path (n : Nat) : count (path n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count (path n) + 1 = n + 1
    rw [ih]

theorem path_count (n : TreeN) : path (count n) = n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change TreeN.succ (path (count n)) = TreeN.succ n
    rw [ih]

theorem count_lt (a b : TreeN) : TreeN.PathLT a b ↔ count a < count b := by
  constructor
  · intro h
    induction h with
    | zero_lt c n => exact Nat.zero_lt_succ _
    | succ_lt c d h ih => exact Nat.succ_lt_succ ih
  · induction a generalizing b with
    | nil =>
      cases b with
      | nil => intro h; exact (Nat.lt_irrefl 0 h).elim
      | cons c b => intro _; exact TreeN.PathLT.zero_lt c b
    | cons c a ih =>
      cases b with
      | nil => intro h; exact (Nat.not_lt_zero _ h).elim
      | cons d b =>
        intro h
        exact TreeN.PathLT.succ_lt c d (ih b (Nat.lt_of_succ_lt_succ h))

def encode {b : TreeN} (x : Child b) : Fin (count b) :=
  ⟨count x.idx,(count_lt _ _).mp x.lt⟩

def decode {b : TreeN} (i : Fin (count b)) : Child b :=
  ⟨path i.val,(count_lt _ _).mpr (by rw [count_path]; exact i.isLt)⟩

theorem decode_encode {b : TreeN} (x : Child b) : decode (encode x) = x := by
  apply Child.ext
  exact path_count _

theorem encode_decode {b : TreeN} (i : Fin (count b)) : encode (decode i) = i := by
  apply Fin.ext
  exact count_path _

theorem encode_lt {b : TreeN} (x y : Child b) :
    TreeN.PathLT x.idx y.idx ↔ (encode x).val < (encode y).val :=
  count_lt _ _

theorem encode_incl {b : TreeN} (c : UnitChild) (x : Child b) :
    encode (Child.incl c x) = (encode x).castSucc := by
  apply Fin.ext
  rfl

theorem encode_last (c : UnitChild) (b : TreeN) :
    encode (Child.last c b) = Fin.last (count b) := by
  apply Fin.ext
  rfl

private theorem mapL_eq_map (f : α → β) (xs : List α) : ListOps.mapL f xs = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change f x :: ListOps.mapL f xs = f x :: xs.map f; rw [ih]

private theorem appL_eq_append (xs ys : List α) : ListOps.appL xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change x :: ListOps.appL xs ys = x :: (xs ++ ys); rw [ih]

theorem encode_enum (b : TreeN) : (Child.enum b).map encode = List.finRange (count b) := by
  induction b with
  | nil => rfl
  | cons c b ih =>
    change (ListOps.appL (ListOps.mapL (Child.incl c) (Child.enum b)) [Child.last c b]).map encode =
      List.finRange (count b + 1)
    rw [appL_eq_append,mapL_eq_map,List.map_append,List.map_map,List.finRange_succ_last,← ih,List.map_map]
    change (Child.enum b).map (encode ∘ Child.incl c) ++ [encode (Child.last c b)] =
      (Child.enum b).map (Fin.castSucc ∘ encode) ++ [Fin.last (count b)]
    rw [encode_last]
    exact congrArg (fun l => l ++ [Fin.last (count b)])
      (List.map_congr_left (fun x _ => encode_incl c x))

theorem fold_enum_port (b : TreeN) (f : α → Child b → α) (init : α) :
    (List.finRange (count b)).foldl (fun a i => f a (decode i)) init =
      (Child.enum b).foldl f init := by
  rw [← encode_enum,List.foldl_map]
  apply congrArg (fun g => (Child.enum b).foldl g init)
  funext a x
  rw [decode_encode]


end CNNAComparison.IndexPort
#print axioms CNNAComparison.IndexPort.count_path
#print axioms CNNAComparison.IndexPort.path_count
#print axioms CNNAComparison.IndexPort.count_lt
#print axioms CNNAComparison.IndexPort.decode_encode
#print axioms CNNAComparison.IndexPort.encode_decode
#print axioms CNNAComparison.IndexPort.encode_lt
#print axioms CNNAComparison.IndexPort.encode_incl
#print axioms CNNAComparison.IndexPort.encode_last

#print axioms CNNAComparison.IndexPort.encode_enum
#print axioms CNNAComparison.IndexPort.fold_enum_port
