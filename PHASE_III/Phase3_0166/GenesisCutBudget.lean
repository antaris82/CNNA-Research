import Phase3_0164.GenesisFlagCoupling
import Rootless_Global.G566HaarCommutatorEnergyBound

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "J" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero

def ffCutSum {α : Type} (f : α → R) : List α → R
  | [] => 𝟘
  | a :: l => f a + ffCutSum f l

private theorem ffCutSumCongr {α : Type} (f g : α → R) (l : List α)
    (h : ∀ a ∈ l, f a = g a) : ffCutSum f l = ffCutSum g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [ffCutSum,ffCutSum,h a List.mem_cons_self,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem ffCutSumMono {α : Type} (f g : α → R) (l : List α)
    (h : ∀ a ∈ l, f a ≤ g a) : ffCutSum f l ≤ ffCutSum g l := by
  induction l with
  | nil => exact TreeR.le_refl _
  | cons a l ih =>
    change f a + ffCutSum f l ≤ g a + ffCutSum g l
    exact TreeR.le_trans (TreeR.add_le_add_right _ (h a List.mem_cons_self))
      (TreeR.add_le_add_left _ (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))))

private theorem ffCutSumAdd {α : Type} (f g : α → R) (l : List α) :
    ffCutSum (fun a => f a + g a) l = ffCutSum f l + ffCutSum g l := by
  induction l with
  | nil => change (𝟘 : R) = 𝟘 + 𝟘; rw [zero_add]
  | cons a l ih =>
    change (f a+g a)+ffCutSum (fun a => f a+g a) l = (f a+ffCutSum f l)+(g a+ffCutSum g l)
    rw [ih,add_add_add_comm]

private theorem ffCutSumZero {α : Type} (l : List α) : ffCutSum (fun _ => (𝟘 : R)) l = 𝟘 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [ffCutSum,ih,zero_add]

private theorem ffCutSumSwap {α β : Type} (f : α → β → R) (l : List α) (m : List β) :
    ffCutSum (fun a => ffCutSum (f a) m) l = ffCutSum (fun b => ffCutSum (fun a => f a b) l) m := by
  induction l with
  | nil =>
    change 𝟘 = ffCutSum (fun _ => (𝟘 : R)) m
    exact (ffCutSumZero m).symm
  | cons a l ih =>
    change ffCutSum (f a) m + ffCutSum (fun a => ffCutSum (f a) m) l =
      ffCutSum (fun b => f a b + ffCutSum (fun a => f a b) l) m
    rw [ih,ffCutSumAdd]

private theorem ffCutSumAppend {α : Type} (f : α → R) (l m : List α) :
    ffCutSum f (l ++ m) = ffCutSum f l + ffCutSum f m := by
  induction l with
  | nil => change ffCutSum f m = 𝟘 + ffCutSum f m; rw [zero_add]
  | cons a l ih =>
    change f a + ffCutSum f (l ++ m) = (f a + ffCutSum f l) + ffCutSum f m
    rw [ih,add_assoc]

def ffCutDisjoint (m : TreeN) : List N → Prop
  | [] => True
  | u :: l => (∀ v ∈ l, R251EdgeDisjoint ⟨v,m⟩ ⟨u,m⟩) ∧ ffCutDisjoint m l

private theorem ffCutDifferenceZero (o : N) (x : H o) : D o x (Z o) = x := by
  apply omegaHaarCompletion_pair_ext o
  intro t
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem ff_cut_anchor_energy_budget (o : N) (m : TreeN) (l : List N)
    (hd : ffCutDisjoint m l) (x : H o) :
    ffCutSum (fun u => B o (P o ⟨u,m⟩ x) (P o ⟨u,m⟩ x)) l ≤ B o x x := by
  induction l generalizing x with
  | nil => exact omegaHaarCompletion_pair_nonneg o x
  | cons u l ih =>
    let y := D o x (P o ⟨u,m⟩ x)
    have hp (v : N) (hv : v ∈ l) : P o ⟨v,m⟩ y = P o ⟨v,m⟩ x := by
      unfold y
      rw [omegaHaarCompletion_reminimize_difference,
        omegaHaarCompletion_reminimize_disjoint_zero o ⟨v,m⟩ ⟨u,m⟩ x (hd.1 v hv)]
      exact ffCutDifferenceZero o _
    have hsum : ffCutSum (fun v => B o (P o ⟨v,m⟩ x) (P o ⟨v,m⟩ x)) l =
        ffCutSum (fun v => B o (P o ⟨v,m⟩ y) (P o ⟨v,m⟩ y)) l := by
      apply ffCutSumCongr
      intro v hv
      rw [hp v hv]
    have hpy := omegaHaarCompletion_reminimize_pythagoras o ⟨u,m⟩ x
    simp only [← omegaHaarCompletion_pair_self] at hpy
    change B o x x = B o (P o ⟨u,m⟩ x) (P o ⟨u,m⟩ x) + B o y y at hpy
    rw [ffCutSum,hsum,hpy]
    exact TreeR.add_le_add_left _ (ih hd.2 y)

def ffCutPrefix (u : N) : TreeN → List (N × TreeN)
  | .zero => [(u,TreeN.zero)]
  | .succ k => (u,TreeN.succ k) :: ffCutPrefix u k

def ffCutCells (m : TreeN) : List N → List (N × TreeN)
  | [] => []
  | u :: l => ffCutPrefix u m ++ ffCutCells m l

private theorem ffCutPrefixSum (u : N) (f : N × TreeN → R) (m : TreeN) :
    ffCutSum f (ffCutPrefix u m) = ffFlagSum (fun j => f (u,j)) m := by
  induction m with
  | nil => change f (u,TreeN.zero)+𝟘 = f (u,TreeN.zero); rw [add_zero]
  | cons h m ih =>
    cases h
    change f (u,TreeN.succ m)+ffCutSum f (ffCutPrefix u m) =
      ffFlagSum (fun j => f (u,j)) m + f (u,TreeN.succ m)
    rw [ih,add_comm]

private theorem ffCutCellsSum (m : TreeN) (f : N × TreeN → R) (l : List N) :
    ffCutSum f (ffCutCells m l) = ffCutSum (fun u => ffFlagSum (fun j => f (u,j)) m) l := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [ffCutCells,ffCutSumAppend,ffCutPrefixSum,ih,ffCutSum]

local notation "cell" => (fun (o : N) (a : N × TreeN) => ffFlagCell o (Prod.fst a) (Prod.snd a))

theorem ff_cut_flag_energy_budget (o : N) (m : TreeN) (l : List N)
    (hd : ffCutDisjoint m l) (x : H o) :
    ffCutSum (fun a => B o (cell o a x) (cell o a x)) (ffCutCells m l) ≤ B o x x := by
  rw [ffCutCellsSum]
  have he : ffCutSum (fun u => ffFlagSum (fun j => B o (cell o (u,j) x) (cell o (u,j) x)) m) l =
      ffCutSum (fun u => B o (P o ⟨u,m⟩ x) (P o ⟨u,m⟩ x)) l := by
    apply ffCutSumCongr
    intro u _
    exact ff_flag_energy_telescope o u x m
  rw [he]
  exact ff_cut_anchor_energy_budget o m l hd x

theorem ff_cut_double_bessel (o : N) (m n : TreeN) (l k : List N)
    (hl : ffCutDisjoint m l) (hk : ffCutDisjoint n k) (x : H o) :
    ffCutSum (fun a => ffCutSum (fun b => B o (cell o a (cell o b x)) (cell o a (cell o b x)))
      (ffCutCells n k)) (ffCutCells m l) ≤ B o x x := by
  rw [ffCutSumSwap]
  exact TreeR.le_trans
    (ffCutSumMono _ _ _ (fun b _ => ff_cut_flag_energy_budget o m l hl (cell o b x)))
    (ff_cut_flag_energy_budget o n k hk x)

private theorem ffCutDiffBound (o : N) (x y : H o) :
    B o (D o x y) (D o x y) ≤ (B o x x+B o x x)+(B o y y+B o y y) := by
  have he := omegaHaarCompletion_parallelogram o x y
  simp only [← omegaHaarCompletion_pair_self] at he
  have h := TreeR.add_le_add_left (B o (D o x y) (D o x y))
    (omegaHaarCompletion_pair_nonneg o (J o x y))
  rw [add_zero,he] at h
  exact h

theorem ff_cut_commutator_budget (o : N) (m n : TreeN) (l k : List N)
    (hl : ffCutDisjoint m l) (hk : ffCutDisjoint n k) (x : H o) :
    ffCutSum (fun a => ffCutSum (fun b => B o (D o (cell o a (cell o b x)) (cell o b (cell o a x)))
      (D o (cell o a (cell o b x)) (cell o b (cell o a x)))) (ffCutCells n k)) (ffCutCells m l) ≤
      (B o x x+B o x x)+(B o x x+B o x x) := by
  let f := fun a b => B o (cell o a (cell o b x)) (cell o a (cell o b x))
  let g := fun a b => B o (cell o b (cell o a x)) (cell o b (cell o a x))
  let fs := ffCutSum (fun a => ffCutSum (f a) (ffCutCells n k)) (ffCutCells m l)
  let gs := ffCutSum (fun a => ffCutSum (g a) (ffCutCells n k)) (ffCutCells m l)
  have hf : fs ≤ B o x x := ff_cut_double_bessel o m n l k hl hk x
  have hg : gs ≤ B o x x := by
    unfold gs g
    rw [ffCutSumSwap]
    exact ff_cut_double_bessel o n m k l hk hl x
  have hb : ffCutSum (fun a => ffCutSum (fun b => B o (D o (cell o a (cell o b x)) (cell o b (cell o a x)))
      (D o (cell o a (cell o b x)) (cell o b (cell o a x)))) (ffCutCells n k)) (ffCutCells m l) ≤
      ffCutSum (fun a => ffCutSum (fun b => (f a b+f a b)+(g a b+g a b)) (ffCutCells n k)) (ffCutCells m l) :=
    ffCutSumMono _ _ _ (fun a _ => ffCutSumMono _ _ _ (fun b _ => ffCutDiffBound o _ _))
  have he (a : N × TreeN) : ffCutSum (fun b => (f a b+f a b)+(g a b+g a b)) (ffCutCells n k) =
      (ffCutSum (f a) (ffCutCells n k)+ffCutSum (f a) (ffCutCells n k))+
      (ffCutSum (g a) (ffCutCells n k)+ffCutSum (g a) (ffCutCells n k)) := by
    rw [ffCutSumAdd,ffCutSumAdd,ffCutSumAdd]
  rw [funext he,ffCutSumAdd,ffCutSumAdd,ffCutSumAdd] at hb
  change _ ≤ (fs+fs)+(gs+gs) at hb
  exact TreeR.le_trans hb (TreeR.le_trans
    (TreeR.add_le_add_right _ (TreeR.le_trans (TreeR.add_le_add_right _ hf) (TreeR.add_le_add_left _ hf)))
    (TreeR.add_le_add_left _ (TreeR.le_trans (TreeR.add_le_add_right _ hg) (TreeR.add_le_add_left _ hg))))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cut_anchor_energy_budget
#print axioms LocalStar.Rootless.ff_cut_flag_energy_budget
#print axioms LocalStar.Rootless.ff_cut_double_bessel
#print axioms LocalStar.Rootless.ff_cut_commutator_budget
