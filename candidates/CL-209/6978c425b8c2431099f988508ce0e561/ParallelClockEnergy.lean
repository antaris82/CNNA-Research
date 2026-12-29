import ParallelClockWord

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ParallelClockEnergy
open Energy FTree Ground ParallelClockWord

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair

def bank (p : N) (f : Block → H p) : List Block → H p
  | [] => Z p
  | b::bs => A p (f b) (bank p f bs)

def weights (p : N) (f : Block → H p) : List Block → F
  | [] => 𝟘
  | b::bs => E p (f b) + weights p f bs

private theorem pair_zero_bank (p : N) (f : Block → H p) (bs : List Block) (x : H p)
    (h : ∀ b ∈ bs, B p x (f b) = 𝟘) : B p x (bank p f bs) = 𝟘 := by
  induction bs with
  | nil => exact omegaHaarCompletion_pair_zero_right p x
  | cons b bs ih =>
      rw [bank, omegaHaarCompletion_pair_add_right, h b (List.mem_cons_self ..),
        ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), zero_add]

theorem bank_energy (p : N) (f : Block → H p) (bs : List Block)
    (hbs : separated bs) (hf : ∀ b ∈ bs, inBlock p b (f b)) :
    E p (bank p f bs) = weights p f bs := by
  induction bs with
  | nil =>
      rw [bank, weights, ← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_zero_right]
  | cons b bs ih =>
      change (∀ c ∈ bs, apart b c) ∧ separated bs at hbs
      have hh := hf b (List.mem_cons_self ..)
      have ht (c) (hc : c ∈ bs) := hf c (List.mem_cons_of_mem _ hc)
      have hp := pair_zero_bank p f bs (f b)
        (fun c hc => orthogonal_blocks p b c (hbs.1 c hc) (f b) (f c) hh (ht c hc))
      rw [bank, weights, ← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right, hp,
        omegaHaarCompletion_pair_comm p (bank p f bs) (f b), hp, add_zero, zero_add,
        omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_self, ih hbs.2 ht]

private theorem bank_function_congr (p : N) (f g : Block → H p) (xs : List Block)
    (h : ∀ b ∈ xs, f b = g b) : bank p f xs = bank p g xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      rw [bank, bank, h b (List.mem_cons_self ..), ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

private theorem repeat_add (p : N) (bs : List Block) (n : TreeN) (x y : H p) :
    repeatOp (run p bs) n (A p x y) =
      A p (repeatOp (run p bs) n x) (repeatOp (run p bs) n y) := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      rw [repeatOp,repeatOp,repeatOp,ih]
      exact r181ResponseEval_add p (r186HistoryExpr (pairs bs)) _ _

private theorem repeat_zero (p : N) (bs : List Block) (n : TreeN) :
    repeatOp (run p bs) n (Z p) = Z p := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      rw [repeatOp,ih]
      have h := r181ResponseEval_scale p (r186HistoryExpr (pairs bs)) (𝟘 : F) (Z p)
      rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at h
      exact h

private theorem repeat_bank (p : N) (bs xs : List Block) (n : TreeN) (f : Block → H p) :
    repeatOp (run p bs) n (bank p f xs) =
      bank p (fun b => repeatOp (run p bs) n (f b)) xs := by
  induction xs with
  | nil => exact repeat_zero p bs n
  | cons b xs ih => rw [bank,bank,repeat_add,ih]

theorem shared_bank_exact (p : N) (bs : List Block) (hbs : separated bs) (n : TreeN) (f : Block → H p)
    (hf : ∀ b ∈ bs, inBlock p b (f b)) :
    repeatOp (run p bs) n (bank p f bs) =
      bank p (fun b => repeatOp (double p b) n (f b)) bs := by
  rw [repeat_bank]
  exact bank_function_congr p _ _ _ (fun b hb => repeat_selected p bs hbs b hb n (f b) (hf b hb))

private theorem diff_add_four (p : N) (x y a b : H p) :
    D p (A p x y) (A p a b) = A p (D p x a) (D p y b) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
  rw [neg_add,add_add_add_comm]

private theorem bank_diff (p : N) (f g : Block → H p) (xs : List Block) :
    D p (bank p f xs) (bank p g xs) = bank p (fun b => D p (f b) (g b)) xs := by
  induction xs with
  | nil => exact (omegaHaarCompletion_difference_zero_iff p _ _).2 rfl
  | cons b xs ih => rw [bank,bank,bank,diff_add_four,ih]

private theorem weights_bound (p : N) (f g : Block → H p) (xs : List Block) (δ : F)
    (h : ∀ b ∈ xs, E p (f b) ≤ δ * E p (g b)) : weights p f xs ≤ δ * weights p g xs := by
  induction xs with
  | nil => rw [weights,weights,mul_zero]; exact TreeR.le_refl _
  | cons b xs ih =>
      rw [weights,weights,left_distrib]
      exact TreeR.add_le_add (h b (List.mem_cons_self ..))
        (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem shared_bank_error (p : N) (bs : List Block) (hbs : separated bs) (n : TreeN)
    (f g : Block → H p) (hf : ∀ b ∈ bs, inBlock p b (f b)) (hg : ∀ b ∈ bs, inBlock p b (g b))
    (δ : F) (he : ∀ b ∈ bs, E p (D p (repeatOp (double p b) n (f b)) (g b)) ≤ δ * E p (f b)) :
    E p (D p (repeatOp (run p bs) n (bank p f bs)) (bank p g bs)) ≤ δ * E p (bank p f bs) := by
  rw [shared_bank_exact p bs hbs n f hf, bank_diff, bank_energy p f bs hbs hf]
  have hs : ∀ b ∈ bs, inBlock p b (D p (repeatOp (double p b) n (f b)) (g b)) := by
    intro b hb
    have hu := double_repeat_keeps p b n (f b) (hf b hb)
    have hv := hg b hb
    unfold inBlock at hu hv ⊢
    rw [omegaHaarCompletion_reminimize_difference, hu, hv]
  rw [bank_energy p _ bs hbs hs]
  exact weights_bound p _ f bs δ he

end LocalStar.Rootless.ParallelClockEnergy
#print axioms LocalStar.Rootless.ParallelClockEnergy.bank_energy
#print axioms LocalStar.Rootless.ParallelClockEnergy.shared_bank_exact
#print axioms LocalStar.Rootless.ParallelClockEnergy.shared_bank_error
