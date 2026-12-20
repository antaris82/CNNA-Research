import Phase3_0235.CL233PowerLimit

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PowerRowLocalization
open Frontier MaskLimit SignMask

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "U" => r163EdgeUnit
local notation "D" => r73HaarSqDist
local notation "B" => omegaHaarCompletion_pair
local notation "L" => TreeN.PathLE
local notation "epsR" k => ofQ (eps (K := QStar) k)

variable (p : N) (a : TreeN → N) (b m r : TreeN → TreeN) (V : H p → H p)

theorem exact_threshold (u : N) (c k : TreeN) :
    ∃ l, ∀ n, L l (b n) → L (b n) (m n) →
      (D p (V (U p (u,c))) (PowerLimit.seq p a b m r n (U p (u,c))) ≤ epsR (s (s k))) →
      (epsR k) < D p (V (U p (u,c))) (U p (u,c)) →
      a n = u := by
    obtain ⟨l,hl⟩ := OtherPower.uniform p u c (s (s k))
    refine ⟨l,?_⟩
    intro n hb hm hc hg
    by_cases h : a n = u
    · exact h
    · have he := hl _ _ _ (r n) h hb hm
      rw [sq_symm] at he
      exact False.elim (TreeR.not_lt_of_le (close p _ _ _ k hc he) hg)

theorem witness_settles (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (h : Strong p (PowerLimit.seq p a b m r) V) (u : N) (c k : TreeN)
    (hg : (epsR k) < D p (V (U p (u,c))) (U p (u,c))) : PowerLimit.Settles a u := by
    obtain ⟨l,hl⟩ := exact_threshold p a b m r V u c k
    obtain ⟨i,hi⟩ := hb l
    obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp (h (U p (u,c))) (s (s k))
    exact ⟨TreeN.maxN i j,fun n hn =>
      hl n (hi n (TreeN.le_of_maxN_le_left hn)) (hm n)
        (hj n (TreeN.le_of_maxN_le_right hn)) hg⟩

theorem settles_unique (u v : N) (hu : PowerLimit.Settles a u) (hv : PowerLimit.Settles a v) :
    u = v := by
    obtain ⟨i,hi⟩ := hu
    obtain ⟨j,hj⟩ := hv
    exact (hi _ (TreeN.le_maxN_left i j)).symm.trans (hj _ (TreeN.le_maxN_right i j))

theorem off_row (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (h : Strong p (PowerLimit.seq p a b m r) V) (u : N) (hu : PowerLimit.Settles a u)
    (v : N) (hv : v ≠ u) (c : TreeN) (x : H p) :
    r164EdgeCoord p (V x) (v,c) = r164EdgeCoord p x (v,c) := by
    have hu' : ¬ PowerLimit.Settles a v := fun hh => hv (settles_unique a v u hh hu)
    have he := PowerLimit.fixed_if p a b m r V hb hm h v c hu'
    have hp := PairLimits.pair p _ _ (PowerLimit.isometry p a b m r) h
    change B p (V x) (U p (v,c)) = B p x (U p (v,c))
    rw [← he, hp, he]

theorem localized (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (h : Strong p (PowerLimit.seq p a b m r) V) (u : N) (c k : TreeN)
    (hg : (epsR k) < D p (V (U p (u,c))) (U p (u,c))) :
    PowerLimit.Settles a u ∧
      ∀ v, v ≠ u → ∀ d (x : H p), r164EdgeCoord p (V x) (v,d) = r164EdgeCoord p x (v,d) := by
    have hs := witness_settles p a b m r V hb hm h u c k hg
    exact ⟨hs,off_row p a b m r V hb hm h u hs⟩

theorem identity_without_settling (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (h : Strong p (PowerLimit.seq p a b m r) V)
    (hu : ∀ u, ¬ PowerLimit.Settles a u) : V = fun x => x := by
    have hp := PairLimits.pair p _ _ (PowerLimit.isometry p a b m r) h
    funext x
    apply r164EdgeCoord_ext p
    rintro ⟨u,c⟩
    have he := PowerLimit.fixed_if p a b m r V hb hm h u c (hu u)
    change B p (V x) (U p (u,c)) = B p x (U p (u,c))
    rw [← he,hp,he]

end LocalStar.Rootless.PowerRowLocalization
