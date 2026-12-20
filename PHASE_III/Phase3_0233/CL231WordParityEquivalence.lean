import Phase3_0233.CL231WordLimit

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.WordParityEquivalence
open WordBound

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "δ" => r73HaarSqDist
local notation "L" => TreeN.PathLE
local notation "epsR" k => ofQ (eps (K := QStar) k)

def Agreement (f g : TreeN → N → Bool) : Prop :=
    ∀ a, ∃ t, ∀ n, L t n → f n a = g n a

theorem near_common (p : N) (A B C : TreeN → H p → H p)
    (ha : MaskLimit.Near p A C) (hb : MaskLimit.Near p B C) : MaskLimit.Near p A B := by
    intro x k
    obtain ⟨j,hj⟩ := ha x (s (s k))
    obtain ⟨l,hl⟩ := hb x (s (s k))
    refine ⟨TreeN.maxN j l,?_⟩
    intro n hn
    exact MaskLimit.close p _ _ (C n x) k
      (hj n (TreeN.le_trans (TreeN.le_maxN_left _ _) hn))
      (hl n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn))

theorem near_chain (p : N) (A B C : TreeN → H p → H p)
    (ha : MaskLimit.Near p A B) (hb : MaskLimit.Near p B C) : MaskLimit.Near p A C :=
    near_common p A C B ha (MaskLimit.symmetry p B C hb)

theorem signs_iff (p : N) (f g : TreeN → N → Bool) :
    MaskLimit.Near p (MaskLimit.Signs p f) (MaskLimit.Signs p g) ↔ Agreement f g := by
    constructor
    · intro h a
      obtain ⟨t,ht⟩ := h (r163EdgeUnit p (a,o)) o
      exact ⟨t,fun n hn => MaskLimit.distinguish p (f n) (g n) a (ht n hn)⟩
    · intro h
      apply MaskLimit.approx p _ _ (fun n => SignMask.pair p (f n))
        (fun n => SignMask.pair p (g n))
      intro e k
      obtain ⟨t,ht⟩ := h e.1
      refine ⟨t,?_⟩
      intro n hn
      change δ p (SignMask.flip p (f n) (r163EdgeUnit p e))
        (SignMask.flip p (g n) (r163EdgeUnit p e)) ≤ epsR k
      rw [SignMask.edge,SignMask.edge,ht n hn]
      let z := if g n e.1 then omegaHaarCompletion_neg p (r163EdgeUnit p e) else r163EdgeUnit p e
      change δ p z z ≤ epsR k
      unfold r73HaarSqDist
      rw [(omegaHaarCompletion_difference_zero_iff p z z).mpr rfl,
        (omegaHaarCompletion_energy_zero_iff p _).mpr (omegaHaarCompletion_zero_pinned p)]
      rw [← ofQ_zero]
      exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (eps_pos _))

theorem words_iff (p : N) (w v : TreeN → Schedule) (k l : TreeN → TreeN)
    (hw : ∀ n, admissible (k n) (w n)) (hg : WordLimit.Growing k) (hc : WordLimit.Small w k)
    (hv : ∀ n, admissible (l n) (v n)) (hj : WordLimit.Growing l) (hd : WordLimit.Small v l) :
    MaskLimit.Near p (WordLimit.sequence p w) (WordLimit.sequence p v) ↔
      Agreement (WordLimit.visits w) (WordLimit.visits v) := by
    have ha := WordLimit.near p w k hw hg hc
    have hb := WordLimit.near p v l hv hj hd
    constructor
    · intro h
      apply (signs_iff p _ _).mp
      exact near_chain p _ _ _ (MaskLimit.symmetry p _ _ ha) (near_chain p _ _ _ h hb)
    · intro h
      exact near_common p _ _ _ (near_chain p _ _ _ ha ((signs_iff p _ _).mpr h)) hb

theorem same_limits (p : N) (w v : TreeN → Schedule) (k l : TreeN → TreeN)
    (hw : ∀ n, admissible (k n) (w n)) (hg : WordLimit.Growing k) (hc : WordLimit.Small w k)
    (hv : ∀ n, admissible (l n) (v n)) (hj : WordLimit.Growing l) (hd : WordLimit.Small v l)
    (h : Agreement (WordLimit.visits w) (WordLimit.visits v)) (V : H p → H p) :
    MaskLimit.Strong p (WordLimit.sequence p w) V ↔ MaskLimit.Strong p (WordLimit.sequence p v) V := by
    have hn := (words_iff p w v k l hw hg hc hv hj hd).mpr h
    exact ⟨MaskLimit.transfer p _ _ V hn,MaskLimit.transfer p _ _ V (MaskLimit.symmetry p _ _ hn)⟩

end LocalStar.Rootless.WordParityEquivalence
