import Phase3_0232.CL230MaskLimit
import Phase3_0231.CL229OtherPower
import Phase3_0234.CL232Revisit

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.Frontier
open MaskLimit OtherRoot SignMask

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

def Growing (b : TreeN → TreeN) := ∀ j, ∃ t, ∀ n, L t n → L j (b n)
def Leaves (a : TreeN → N) := ∀ u, ∃ t, ∀ n, L t n → a n ≠ u
def Misses (a : TreeN → N) := ∀ u k, ∃ n, L k n ∧ a n ≠ u
def Returns (a : TreeN → N) := ∀ u k, ∃ n, L k n ∧ a n = u

def Covers (a : TreeN → N) (b : TreeN → TreeN) :=
  ∀ (v : OmegaHaarAnchorIndex) k, ∃ n, L k n ∧ OmegaHaarAnchorLE v ⟨a n,b n⟩

theorem cover_misses (a : TreeN → N) (b : TreeN → TreeN) (hc : Covers a b) : Misses a := by
  intro u k
  let v := omegaParent o u
  obtain ⟨n,hn,h⟩ := hc ⟨v,o⟩ k
  refine ⟨n,hn,?_⟩
  intro he
  obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h.2
  change omegaDescend o (a n) (ArityEmbedding.wordOmega w) = v at hw
  rw [he] at hw
  apply omega_not_inCone_child_parent o v (omegaIncoming o u)
  rw [show omegaStep o v (omegaIncoming o u) = u from omegaStep_parent o u]
  exact ⟨_,hw⟩

theorem monotone_leaves (d : R77CofinalSchedule) : Leaves (fun n => (d.stage n).root) := by
  intro u
  let v := omegaParent o u
  obtain ⟨j,hj⟩ := d.cofinal ⟨v,o⟩
  refine ⟨j,?_⟩
  intro n hn he
  have h := omegaHaarAnchorLE_trans _ _ _ hj (d.mono j n hn)
  obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h.2
  change omegaDescend o (d.stage n).root (ArityEmbedding.wordOmega w) = v at hw
  change (d.stage n).root = u at he
  rw [he] at hw
  apply omega_not_inCone_child_parent o v (omegaIncoming o u)
  rw [show omegaStep o v (omegaIncoming o u) = u from omegaStep_parent o u]
  exact ⟨_,hw⟩

theorem monotone_grows (d : R77CofinalSchedule) : Growing (fun n => (d.stage n).b) := by
  intro k
  obtain ⟨j,h⟩ := d.cofinal ⟨(d.stage o).root,k⟩
  exact ⟨j,fun n hn => TreeN.le_trans h.1 (d.mono j n hn).1⟩

variable (p : N) (a : TreeN → N) (b m : TreeN → TreeN)

def pulse (n : TreeN) := move p (a n) (b n) (m n)
def trace (n : TreeN) := row (a n)

theorem one (hb : Growing b) (hm : ∀ n, L (b n) (m n)) :
    Near p (pulse p a b m) (Signs p (trace a)) := by
  apply approx p _ _ (fun n => move_pair p (a n) (b n) (m n)) (fun n => SignMask.pair p (trace a n))
  rintro ⟨v,c⟩ k
  obtain ⟨l,hl⟩ := RootLayer.root_rebased p v c k
  obtain ⟨r,hr⟩ := other_limit p v c k
  obtain ⟨j,hj⟩ := hb (TreeN.maxN l r)
  refine ⟨j,?_⟩
  intro n hn
  change D p (move p (a n) (b n) (m n) (U p (v,c))) (SignMask.flip p (row (a n)) (U p (v,c))) ≤ _
  rw [edge]
  by_cases he : a n = v
  · rw [he,ite_eq_left (show row v (v,c).1 = true from decide_eq_true rfl)]
    exact hl _ _ (TreeN.le_of_maxN_le_left (hj n hn))
  · rw [ite_eq_right (show ¬ row (a n) (v,c).1 = true from fun h => he (of_decide_eq_true h))]
    exact hr _ _ _ he (TreeN.le_of_maxN_le_right (hj n hn)) (hm n)

theorem fixed_root (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (u : N) :
    Strong p (pulse p (fun _ => u) b m) (SignMask.flip p (row u)) :=
  (criterion p _ _ (one p _ b m hb hm) (row u)).mpr (fun _ => ⟨o,fun _ _ => rfl⟩)

theorem identity_iff (hb : Growing b) (hm : ∀ n, L (b n) (m n)) :
    Strong p (pulse p a b m) (fun x => x) ↔ Leaves a := by
  have h := criterion p _ _ (one p a b m hb hm) (fun _ => false)
  rw [show SignMask.flip p (fun _ => false) = fun x => x from funext (SignMask.none p)] at h
  rw [h]
  constructor
  · intro ht u
    obtain ⟨j,hj⟩ := ht u
    refine ⟨j,fun n hn he => ?_⟩
    have hu : row (a n) u = true := decide_eq_true he
    have hf : row (a n) u = false := hj n hn
    rw [hu] at hf
    cases hf
  · intro ht u
    obtain ⟨j,hj⟩ := ht u
    exact ⟨j,fun n hn => decide_eq_false (hj n hn)⟩

theorem limit_test (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (hc : Misses a)
    (V : H p → H p) :
    Strong p (pulse p a b m) V ↔ Leaves a ∧ V = fun x => x := by
  constructor
  · intro h
    have hs := stable p (trace a) V (transfer p _ _ V (one p a b m hb hm) h)
    have hl : Leaves a := by
      intro u
      obtain ⟨j,hj⟩ := hs u
      obtain ⟨i,hi,hu⟩ := hc u j
      refine ⟨j,fun n hn he => ?_⟩
      have hh : row (a n) u = row (a i) u := hj n i hn hi
      exact hu (of_decide_eq_true (hh.symm.trans (decide_eq_true he)))
    exact ⟨hl,unique p _ _ _ h ((identity_iff p a b m hb hm).mpr hl)⟩
  · rintro ⟨hl,rfl⟩
    exact (identity_iff p a b m hb hm).mpr hl

theorem no_recurrent_limit (hb : Growing b) (hm : ∀ n, L (b n) (m n)) (ha : Returns a) :
    ¬ ∃ V, Strong p (pulse p a b m) V := by
  rintro ⟨V,h⟩
  have miss : Misses a := by
    intro u k
    obtain ⟨n,hn,he⟩ := ha (omegaStep o u o) k
    exact ⟨n,hn,fun hu => omega_step_ne_self o u o (he.symm.trans hu)⟩
  let u : N := OmegaNode.spine TreeZ.zeroZ
  obtain ⟨j,hj⟩ := ((limit_test p a b m hb hm miss V).mp h).1 u
  obtain ⟨i,hi,hu⟩ := ha u j
  exact hj i hi hu

theorem visits (r : N) (hm : ∀ n, L n (m n)) :
    ¬ ∃ V, Strong p (pulse p (fun n => (Revisit.schedule r n).root) (fun n => n) m) V := by
  apply no_recurrent_limit p _ _ m (fun j => ⟨j,fun _ h => h⟩) hm
  intro u k
  obtain ⟨n,hn,he⟩ := Revisit.hits r u k
  exact ⟨n,TreeN.le_of_lt hn,he⟩

theorem powers_identity (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (ha : Leaves a) (r : TreeN → TreeN) :
    Strong p (fun n => OtherPower.power p (a n) (b n) (m n) (r n)) (fun x => x) := by
  have hh : Near p (fun n => OtherPower.power p (a n) (b n) (m n) (r n)) (fun _ x => x) := by
    apply approx
    · intro n x y
      unfold OtherPower.power
      rw [r252_rebase_pair,StarTail.orbit_pair,r252_rebase_pair]
    · exact fun _ _ _ => rfl
    · rintro ⟨v,c⟩ k
      obtain ⟨l,hl⟩ := OtherPower.uniform p v c k
      obtain ⟨j,hj⟩ := hb l
      obtain ⟨i,hi⟩ := ha v
      exact ⟨TreeN.maxN j i,fun n hn => hl _ _ _ _ (hi n (TreeN.le_of_maxN_le_right hn))
        (hj n (TreeN.le_of_maxN_le_left hn)) (hm n)⟩
  intro x
  exact (r73_haarConverges_iff_sqDist _ _ _).mpr (symmetry p _ _ hh x)

theorem monotone_identity (d : R77CofinalSchedule) (hm : ∀ n, L (d.stage n).b (m n))
    (r : TreeN → TreeN) :
    Strong p (fun n => OtherPower.power p (d.stage n).root (d.stage n).b (m n) (r n))
      (fun x => x) :=
  powers_identity p _ _ _ (monotone_grows d) hm (monotone_leaves d) r

end LocalStar.Rootless.Frontier
