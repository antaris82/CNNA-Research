import Phase3_0221.CL219StarSampling
import Phase3_0217.CL215ProjectiveDynamics

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.RefinementChain
open StarSampling StarCompression

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize

def Accepts (p : N) (k m : TreeN) : Prop :=
  TreeN.PathLT k m ∧ ∃ (n : TreeN) (L : H p → H p), ∀ x,
    P p (r249Base p k) (StarStride.orbit p k m (s n) x) = L (P p (r249Base p k) x)

theorem possibilities (p : N) (k m : TreeN) :
    Accepts p k m ↔ (k = o ∧ m = TreeN.one) ∨ (k = TreeN.one ∧ m = seven) := by
  constructor
  · intro ⟨h,n,L,hL⟩
    exact (arity_iff k m).mp (required p k m h n ⟨L,hL⟩).1
  · intro h
    have hl : TreeN.PathLT k m := by
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact TreeN.zero_lt_succ _
      · exact TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)
    exact ⟨hl,TreeN.two,(classification p k m hl TreeN.two).mpr
      ⟨(arity_iff k m).mpr h,TreeN.one,rfl⟩⟩

theorem two_links (p u : N) (k m b : TreeN) :
    Accepts p k m ∧ Accepts u m b ↔ k = o ∧ m = TreeN.one ∧ b = seven := by
  rw [possibilities,possibilities]
  constructor
  · rintro ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩, ⟨h,rfl⟩|⟨h,rfl⟩⟩
    · cases h
    · exact ⟨rfl,rfl,rfl⟩
    · cases h
    · cases h
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩

theorem no_chain (p u v : N) (a b c d : TreeN)
    (h : Accepts p a b) (g : Accepts u b c) : ¬ Accepts v c d := by
  intro t
  obtain ⟨rfl,rfl,rfl⟩ := (two_links p u a b c).mp ⟨h,g⟩
  have he := ((two_links u v _ _ d).mp ⟨g,t⟩).1
  cases he

theorem beyond (p : N) (k m : TreeN) (h : TreeN.PathLE TreeN.two k) : ¬ Accepts p k m := by
  intro g
  rcases (possibilities p k m).mp g with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact TreeN.not_lt_of_le h (TreeN.zero_lt_succ _)
  · exact TreeN.not_lt_of_le h (TreeN.lt_succ_self _)

theorem cofinal_tail (c : R77CofinalSchedule) :
    ∃ n, ∀ j, TreeN.PathLE n j → ∀ (p : N) (m : TreeN), ¬ Accepts p (c.stage j).b m := by
  obtain ⟨n,h⟩ := c.cofinal ⟨(c.stage o).root,TreeN.two⟩
  refine ⟨n,?_⟩
  intro j hj p m
  exact beyond p _ m (TreeN.le_trans h.1 (c.mono n j hj).1)

theorem intrinsic_tail (j : TreeN) (hj : TreeN.PathLE TreeN.two j) (p : N) (m : TreeN) :
    ¬ Accepts p (p3dotOut j).b m := beyond p j m hj

end LocalStar.Rootless.RefinementChain
