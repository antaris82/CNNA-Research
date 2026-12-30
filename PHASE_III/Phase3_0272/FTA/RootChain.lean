import TreeAnalysis.Instances
import TreeAnalysis.CompletenessScope

open CSR CRing TField TOField
namespace CNNA.WordPolar.Track

local notation "s" => TreeN.succ
local notation "Q" => QStar
abbrev Point := QStar × QStar

def radius (u v : Point) : Q :=
    if abs (u.1 + -v.1) ≤ abs (u.2 + -v.2) then abs (u.2 + -v.2) else abs (u.1 + -v.1)

theorem fst_le (u v : Point) : abs (u.1 + -v.1) ≤ radius u v := by
    unfold radius
    split
    · assumption
    · exact le_refl _

theorem snd_le (u v : Point) : abs (u.2 + -v.2) ≤ radius u v := by
    unfold radius
    split
    · exact le_refl _
    · rename_i h
      exact le_of_lt h

def product {A : Type} (f : A → Q) : List A → Q
    | [] => 𝟙
    | x::xs => f x * product f xs

def find (u : Point) (d : Q) : List Point → Point
    | [] => u
    | v::vs => if radius u v < d then v else find u d vs

theorem find_or_bound (u : Point) (d : Q) (hd : 𝟘 ≤ d) (vs : List Point) :
        (find u d vs ∈ vs ∧ radius u (find u d vs) < d) ∨
        (𝟘 ≤ product (fun _ => d) vs ∧ product (fun _ => d) vs ≤ product (radius u) vs) := by
    induction vs with
    | nil => exact .inr ⟨zero_le_one,le_refl _⟩
    | cons v vs ih =>
        rw [find]
        split
        · rename_i h
          exact .inl ⟨List.Mem.head _,h⟩
        · rename_i h
          rcases ih with hit | bound
          · exact .inl ⟨List.Mem.tail v hit.1, hit.2⟩
          · exact .inr ⟨mul_nonneg hd bound.1,
                mul_le_mul hd (le_of_not_lt h) bound.1 bound.2⟩

structure Mesh where
    nodes : TreeN → List Point
    start : Point
    initial : start ∈ nodes []
    step : ∀ n u, u ∈ nodes n →
        product (radius u) (nodes (s n)) < product (fun _ => eps (s n)) (nodes (s n))

namespace Mesh

def path (M : Mesh) : TreeN → Point
    | [] => M.start
    | _::n => find (M.path n) (eps (s n)) (M.nodes (s n))

theorem lives (M : Mesh) (n : TreeN) : M.path n ∈ M.nodes n := by
    induction n with
    | nil => exact M.initial
    | cons c n ih =>
        cases c
        rcases find_or_bound (M.path n) _ (eps_nonneg (s n)) (M.nodes (s n)) with hit | bad
        · exact hit.1
        · exact False.elim (not_lt_of_le bad.2 (M.step _ _ ih))

theorem jump (M : Mesh) (n : TreeN) : radius (M.path n) (M.path (s n)) ≤ eps (s n) := by
    rcases find_or_bound (M.path n) _ (eps_nonneg (s n)) (M.nodes (s n)) with hit | bad
    · exact le_of_lt hit.2
    · exact False.elim (not_lt_of_le bad.2 (M.step _ _ (M.lives n)))

end Mesh

theorem telescope (f : TreeN → Q) (h : ∀ n, abs (f n + -f (s n)) ≤ eps (s n))
        (m n : TreeN) (hm : TreeN.PathLE m n) : abs (f m + -f n) + eps n ≤ eps m := by
    have same (i : TreeN) : abs (f i + -f i) + eps i ≤ eps i := by
        rw [add_neg_cancel,abs_zero,zero_add]
        exact le_refl _
    induction n with
    | nil =>
        cases hm
        exact same _
    | cons c n ih =>
        cases c
        rcases TreeN.lt_or_eq_or_gt m (s n) with hmn | he | hn
        · have hs := ih (TreeN.le_of_lt_succ hmn)
          refine le_trans (add_le_add_right (eps (s n)) (abs_sub_le (f m) (f n) (f (s n)))) ?_
          rw [add_assoc]
          refine le_trans (add_le_add_left _ (add_le_add_right (eps (s n)) (h n))) ?_
          rw [eps_succ_add]
          exact hs
        · rw [he]
          exact same _
        · exact False.elim (TreeN.not_lt_of_le hm hn)

theorem regular (f : TreeN → Q) (h : ∀ n, abs (f n + -f (s n)) ≤ eps (s n)) : IsRegular f := by
    have b (m n : TreeN) (hm : TreeN.PathLE m n) : abs (f m + -f n) ≤ eps m + eps n :=
        le_trans (le_add_of_nonneg_right (eps_nonneg n))
            (le_trans (telescope f h m n hm) (le_add_of_nonneg_right (eps_nonneg n)))
    intro m n
    rcases TreeN.lt_or_eq_or_gt m n with hl | he | hr
    · exact b m n (TreeN.le_of_lt hl)
    · rw [he]
      exact b n n (TreeN.le_refl n)
    · rw [abs_sub_comm,add_comm (eps m)]
      exact b n m (TreeN.le_of_lt hr)

def Mesh.x (M : Mesh) : CSeq Q :=
    CSeq.ofRegular (fun n => (M.path n).1) (regular _ (fun n =>
        le_trans (fst_le _ _) (M.jump n)))

def Mesh.y (M : Mesh) : CSeq Q :=
    CSeq.ofRegular (fun n => (M.path n).2) (regular _ (fun n =>
        le_trans (snd_le _ _) (M.jump n)))

end CNNA.WordPolar.Track
