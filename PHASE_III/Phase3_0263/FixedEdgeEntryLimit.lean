import Phase3_0263.FixedEdgeMatrix
import TreeAnalysis.ApproxClosure

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.FixedEdgeEntryLimit
open EdgeReturn StarCompression FixedEdgeMatrix

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "t" => omegaRealTwo
local notation "J" k => Child (r248Arity k)
local notation "L" => TreeN.PathLE

def Growing (q : TreeN → TreeN) := ∀ j, ∃ n₀, ∀ n, L n₀ n → L j (q n)

def amplitude (k m n : TreeN) : F :=
    (shape (trace k m) n).1 * -(t*(t*(t*ofQ (gain k m))))

theorem split_entry (p : N) (k m n : TreeN) (i j : J k) (hk : L k m) :
    signal p k i (UnaryPath.iterate (block p k m) n (root p k j)) =
      signal p k i (root p k j) + amplitude k m n * mode p k i (root p k j) := by
  rw [(entries p k m i j hk n).1,first_jump p k m i j hk]
  unfold amplitude
  simp only [mul_assoc,neg_mul]

theorem root_pair (p : N) (k : TreeN) (i j : J k) :
    signal p k i (root p k j) = ofQ (pt i.idx j.idx) := by
  unfold signal root pt ind
  by_cases h : j.idx = i.idx
  · rw [h,decide_eq_true rfl,r163EdgeUnit_pair_self,ofQ_one]
  · have h' : (p,j.idx) ≠ (p,i.idx) := fun he => h (congrArg Prod.snd he)
    rw [decide_eq_false h,r163EdgeUnit_pair_distinct p _ _ h',ofQ_zero]

theorem const (a : F) : TreeR.ConvergesTo (fun _ => a) a := by
  intro k
  refine ⟨o,fun _ _ => ⟨?_,?_⟩⟩ <;>
    (have h := TreeR.add_le_add_left a (TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps (K := QStar) k)); rw [add_zero] at h; exact h)

theorem inverse_width (q : TreeN → TreeN) (hq : Growing q) :
    TreeR.ConvergesTo (fun n => ofQ (inv (r249P (q n)))) (𝟘 : F) := by
  intro k
  obtain ⟨n₀,hn₀⟩ := hq (TOField.archBound (inv (eps (K := QStar) k)))
  refine ⟨n₀,fun n hn => ⟨?_,?_⟩⟩
  · rw [zero_add]
    have h := p3f_arity_inverse_small TreeN.one k (q n) (hn₀ n hn)
    rw [TreeN.one_add] at h
    exact ofQ_le_ofQ h
  · have hpos : (𝟘 : QStar) < r249P (q n) := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have h := ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos hpos))
    rw [ofQ_zero] at h
    have hr := TreeR.add_le_add_left (ofQ (inv (r249P (q n))))
      (TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps (K := QStar) k))
    rw [add_zero] at hr
    exact TreeR.le_trans h hr

theorem fixed_labels (p : N) (q w steps : TreeN → TreeN)
    (i j : (n : TreeN) → J (q n)) (hq : Growing q) (hw : ∀ n, L (q n) (w n))
    (d phase : F) (hd : ∀ n, ofQ (pt (i n).idx (j n).idx) = d)
    (hc : TreeR.ConvergesTo (fun n => amplitude (q n) (w n) (steps n)) (phase + -𝟙)) :
    TreeR.ConvergesTo
      (fun n => signal p (q n) (i n) (UnaryPath.iterate (block p (q n) (w n))
        (steps n) (root p (q n) (j n)))) (phase*d) := by
  have inv₀ := inverse_width q hq
  have neg₀ := TreeR.converges_neg inv₀
  rw [neg_zero] at neg₀
  have h₁ := TreeR.converges_add (const 𝟙) neg₀
  have h₂ := TreeR.converges_add (const d) neg₀
  have hm := TreeR.converges_mul h₁ h₂
  rw [add_zero,add_zero,one_mul] at hm
  have hh := TreeR.converges_add (const d) (TreeR.converges_mul hc hm)
  rw [right_distrib,neg_mul,one_mul,← add_assoc,add_comm d,add_assoc,add_neg_cancel,add_zero] at hh
  have he : (fun n => signal p (q n) (i n) (UnaryPath.iterate (block p (q n) (w n))
      (steps n) (root p (q n) (j n)))) =
      (fun n => d + amplitude (q n) (w n) (steps n) *
        ((𝟙 + -ofQ (inv (r249P (q n)))) * (d + -ofQ (inv (r249P (q n)))))) := by
    funext n
    rw [split_entry p _ _ _ _ _ (hw n),root_pair,FixedEdgeMatrix.initial_mode,ofQ_mul,ofQ_add,ofQ_add,
      ofQ_one,ofQ_neg,hd]
  rw [he]
  exact hh

end LocalStar.Rootless.FixedEdgeEntryLimit
