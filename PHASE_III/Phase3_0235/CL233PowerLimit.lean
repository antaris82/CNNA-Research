import Phase3_0234.CL232Frontier
import Phase3_0235.CL233PairLimits
import Phase3_0235.CL233PowerReverse

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PowerLimit
open Frontier OtherPower CompletionDynamics MaskLimit OtherRoot SignMask

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "J" => OmegaOrientedEdge TreeN.zero
local notation "U" => r163EdgeUnit
local notation "G" => omegaHaarCompletion_neg
local notation "B" => omegaHaarCompletion_pair
local notation "D" => r73HaarSqDist
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "L" => TreeN.PathLE
local notation "epsR" k => ofQ (eps (K := QStar) k)

variable (p : N) (a : TreeN → N) (b m r : TreeN → TreeN)

def seq (j : TreeN) := power p (a j) (b j) (m j) (r j)

theorem isometry (n : TreeN) (x y : H p) :
    B p (seq p a b m r n x) (seq p a b m r n y) = B p x y := by
  unfold seq power
  rw [r252_rebase_pair,StarTail.orbit_pair,r252_rebase_pair]

def Settles (u : N) := ∃ j, ∀ n, L j n → a n = u

variable (V : H p → H p)

theorem fixed_if (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (h : Strong p (seq p a b m r) V) (u : N) (c : TreeN) (ha : ¬ Settles a u) :
    V (U p (u,c)) = U p (u,c) := by
  apply r77C_eq_of_sqDist_small
  intro k
  obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp (h (U p (u,c))) (s (s k))
  obtain ⟨l,hl⟩ := OtherPower.uniform p u c (s (s k))
  obtain ⟨j,hj⟩ := hb l
  apply TreeR.le_of_not_lt
  intro bad
  apply ha
  refine ⟨TreeN.maxN i j,fun n hn => ?_⟩
  by_cases hh : a n = u
  · exact hh
  · have hu := hl _ _ _ (r n) hh (hj n (TreeN.le_of_maxN_le_right hn)) (hm n)
    rw [sq_symm] at hu
    exact False.elim (TreeR.not_lt_of_le (close p _ _ _ k (hi n (TreeN.le_of_maxN_le_left hn)) hu) bad)

theorem symmetric_edges (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (h : Strong p (seq p a b m r) V) (e f : J) :
    B p (V (U p e)) (U p f) = B p (U p e) (V (U p f)) := by
  obtain ⟨u,c⟩ := e
  obtain ⟨v,d⟩ := f
  have hp := PairLimits.pair p _ _ (isometry p a b m r) h (U p (u,c)) (U p (v,d))
  apply TreeR.eq_of_not_not_eq
  intro hn
  have ne (h' : ¬ Settles a u) : False := by
    have hu := fixed_if p a b m r V hb hm h u c h'
    rw [hu] at hp
    exact hn (by rw [hu,hp])
  apply ne
  rintro ⟨j,hj⟩
  have nf (h' : ¬ Settles a v) : False := by
    have hv := fixed_if p a b m r V hb hm h v d h'
    rw [hv] at hp
    exact hn (by rw [hv,hp])
  apply nf
  rintro ⟨i,hi⟩
  have huv := (hj _ (TreeN.le_maxN_left j i)).symm.trans (hi _ (TreeN.le_maxN_right j i))
  subst v
  apply hn
  have hs := PairLimits.both p _ _ _ _ (h (U p (u,c))) (PairLimits.fixed p (U p (u,d)))
  have ht := PairLimits.both p _ _ _ _ (PairLimits.fixed p (U p (u,c))) (h (U p (u,d)))
  apply TreeR.limit_unique hs
  intro k
  obtain ⟨l,hl⟩ := ht k
  refine ⟨TreeN.maxN j l,fun n h' => ?_⟩
  have hz := hl n (TreeN.le_of_maxN_le_right h')
  have he : B p (seq p a b m r n (U p (u,c))) (U p (u,d)) =
      B p (U p (u,c)) (seq p a b m r n (U p (u,d))) := by
    unfold seq
    rw [hj n (TreeN.le_of_maxN_le_left h'),PowerReverse.power_symmetry]
  dsimp only
  rw [he]
  exact hz

theorem finite_symmetry (hp : ∀ x y, B p (V x) (V y) = B p x y)
    (hs : ∀ e f, B p (V (U p e)) (U p f) = B p (U p e) (V (U p f)))
    (f : J) (cut : List J) (w : J → F) :
    B p (V (r164EdgeSum p cut w)) (U p f) = B p (r164EdgeSum p cut w) (V (U p f)) := by
  induction cut with
  | nil =>
    change B p (V (omegaHaarCompletion_zero p)) (U p f) = B p (omegaHaarCompletion_zero p) _
    rw [EdgeLift.maps_zero p _ hp,omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_left]
  | cons e l ih =>
    change B p (V (omegaHaarCompletion_add p (omegaHaarCompletion_scale p (w e) (U p e))
      (r164EdgeSum p l w))) (U p f) = B p (omegaHaarCompletion_add p
      (omegaHaarCompletion_scale p (w e) (U p e)) (r164EdgeSum p l w)) _
    rw [EdgeLift.maps_add p _ hp,EdgeLift.maps_scale p _ hp,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,hs,ih]

theorem test (hp : ∀ x y, B p (V x) (V y) = B p x y)
    (hs : ∀ e f, B p (V (U p e)) (U p f) = B p (U p e) (V (U p f)))
    (x : H p) (e : J) : B p (V x) (U p e) = B p x (V (U p e)) := by
  induction x using Quotient.ind with
  | _ X =>
    let Y := fun n => realize p (sample p X n)
    have hy := sample_converges p X
    have hu : OmegaHaarCompletionConverges p (fun n => V (Y n)) (V (omegaHaarNamedEnergy_class p X)) := by
      apply (r73_haarConverges_iff_sqDist _ _ _).mpr
      intro k
      obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp hy k
      exact ⟨j,fun n hn => by rw [EdgeLift.isometry p _ hp]; exact hj n hn⟩
    have ht := PairLimits.both p _ _ _ _ hu (PairLimits.fixed p (U p e))
    have hw : (fun n => B p (V (Y n)) (U p e)) = fun n => B p (Y n) (V (U p e)) := by
      funext n
      unfold Y
      rw [← EdgeLift.packet_expansion p (sample p X n)]
      exact finite_symmetry p V hp hs e _ _
    rw [hw] at ht
    exact TreeR.limit_unique ht (PairLimits.both p _ _ _ _ hy (PairLimits.fixed p (V (U p e))))

theorem involutive (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (h : Strong p (seq p a b m r) V) (x : H p) : V (V x) = x := by
  have hp := PairLimits.pair p _ _ (isometry p a b m r) h
  have hs := symmetric_edges p a b m r V hb hm h
  apply r164EdgeCoord_ext p
  intro e
  exact (test p V hp hs (V x) e).trans (hp x (U p e))

def Realizes (p : N) (T : H p → H p) :=
  ∃ a b m r, Growing b ∧ (∀ n, L (b n) (m n)) ∧ Strong p (seq p a b m r) T

theorem divisible {Time : Type} (p : N) (T : Time → H p → H p)
    (h : ∀ t, Realizes p (T t))
    (div : ∀ t, ∃ u, ∀ x, T t x = T u (T u x)) (t : Time) (x : H p) : T t x = x := by
  obtain ⟨u,hu⟩ := div t
  obtain ⟨a,b,m,r,hb,hm,hl⟩ := h u
  exact (hu x).trans (involutive p a b m r (T u) hb hm hl x)

end LocalStar.Rootless.PowerLimit
