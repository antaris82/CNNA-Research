import Phase3_0243.CL239GlobalConflict
import Phase3_0244.CL240FiniteEscape

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.EscapingAgreement
open GlobalConflict OtherRoot FiniteEscape

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => r163EdgeUnit
local notation "Q" => r249Base
local notation "L" => TreeN.PathLE
local notation "F" => TreeR QStar

variable (p : N)

def states (n : TreeN) := U p (FiniteEscape.edge n)

def Meets (x : H p) (v : N) :=
  ∀ b m l, P p (Q v m) (cube p (omegaParent o v) b m x) = P p (Q v m) (cube p v m l x)

theorem local_tail (v : N) :
    ∃ k, ∀ n, L k n → Meets p (states p n) v := by
  obtain ⟨k,hk⟩ := FiniteEscape.tail p [omegaParent o v,v]
  refine ⟨k,fun n hn b m l => ?_⟩
  have ha := ((hk n hn).2 _ (Or.inl rfl) b m o).2.1
  have hb := ((hk n hn).2 _ (Or.inr (Or.inl rfl)) m l o).2.1
  unfold states cube JoinedStar.triple
  rw [ha,ha,ha,hb,hb,hb]

theorem finite_tail (roots : List N) :
    ∃ k, ∀ n, L k n → ∀ v, InL v roots → Meets p (states p n) v := by
  induction roots with
  | nil => exact ⟨o,fun _ _ _ h => False.elim h⟩
  | cons u us ih =>
    obtain ⟨i,hi⟩ := local_tail p u
    obtain ⟨j,hj⟩ := ih
    refine ⟨TreeN.maxN i j,fun n hn v hv => ?_⟩
    rcases hv with hf|ht
    · subst v
      exact hi n (TreeN.le_of_maxN_le_left hn)
    · exact hj n (TreeN.le_of_maxN_le_right hn) v ht

theorem finite_vs_all (roots : List N) (b m l : TreeN → TreeN) (hb : Frontier.Growing b)
    (hm : ∀ n, L (b n) (m n)) (hl : ∀ n, L (m n) (l n)) :
    (∃ x, E p x = 𝟙 ∧ ∀ v, InL v roots → Meets p x v) ∧
    ¬ ∃ x, E p x = 𝟙 ∧ ExactRead p b m l (fun _ => x) := by
  obtain ⟨k,hk⟩ := finite_tail p roots
  exact ⟨⟨states p k,FiniteEscape.unit p k,hk k (TreeN.le_refl k)⟩,no_unit p b m l hb hm hl⟩

theorem compatible (b m l : TreeN → TreeN) : Compatible p b m l (states p) := by
  intro v c k
  obtain ⟨j,hj⟩ := local_tail p v
  refine ⟨j,fun n hn => ?_⟩
  dsimp only
  unfold delta
  rw [hj n hn _ _ _,add_neg_cancel]
  exact (omegaRealConverges_constant (𝟘 : F) k).elim (fun j hj => hj j (TreeN.le_refl j))

theorem escape (b m l : TreeN → TreeN) :
    (∀ n, E p (states p n) = 𝟙) ∧ Compatible p b m l (states p) ∧
    (∀ x, TreeR.ConvergesTo (fun n => B p x (states p n)) 𝟘) ∧
    ∀ f, Frontier.Growing f → ∀ x, ¬ OmegaHaarCompletionConverges p (fun n => states p (f n)) x :=
  ⟨FiniteEscape.unit p,compatible p b m l,FiniteEscape.weak p,FiniteEscape.no_strong_subsequence p⟩

def LocalApproximants (J : H p → F) (R : TreeN → H p → F) :=
  (∀ n, ∃ roots : List N, ∀ x, (∀ v, InL v roots → Meets p x v) → R n x = 𝟘) ∧
  ∀ k, ∃ n, ∀ x, E p x = 𝟙 → J x ≤ R n x + ofQ (eps (K := QStar) k)

theorem tend_zero (J : H p → F) (R : TreeN → H p → F) (hn : ∀ x, 𝟘 ≤ J x)
    (hu : LocalApproximants p J R) :
    TreeR.ConvergesTo (fun n => J (states p n)) 𝟘 := by
  intro k
  obtain ⟨j,hj⟩ := hu.2 k
  obtain ⟨roots,hr⟩ := hu.1 j
  obtain ⟨n,h⟩ := finite_tail p roots
  refine ⟨n,fun i hi => ?_⟩
  have he := hj (states p i) (FiniteEscape.unit p i)
  rw [hr _ (h i hi)] at he
  refine ⟨he,?_⟩
  have hh := TreeR.add_le_add (hn (states p i))
    (TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps (K := QStar) k))
  rw [zero_add] at hh
  exact hh

theorem no_minimum (J : H p → F) (R : TreeN → H p → F) (hn : ∀ x, 𝟘 ≤ J x)
    (hu : LocalApproximants p J R) (detect : ∀ x, J x = 𝟘 → ∀ v, Meets p x v) :
    ¬ ∃ y, E p y = 𝟙 ∧ ∀ x, E p x = 𝟙 → J y ≤ J x := by
  rintro ⟨y,hy,hg⟩
  have hd : J y = 𝟘 := by
    apply TreeR.limit_unique (omegaRealConverges_constant (J y))
    intro k
    obtain ⟨j,hj⟩ := tend_zero p J R hn hu k
    refine ⟨j,fun n h => ⟨TreeR.le_trans (hg _ (FiniteEscape.unit p n)) (hj n h).1,?_⟩⟩
    have hh := TreeR.add_le_add (hn y) (TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps (K := QStar) k))
    rw [zero_add] at hh
    exact hh
  have h0 := only_zero p (fun n => n) (fun n => s n) (fun n => s (s n)) y
    (fun k => ⟨k,fun _ h => h⟩) (fun n => TreeN.le_succ n) (fun n => TreeN.le_succ _)
    (fun v n _ => detect y hd v _ _ _)
  rw [h0,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left] at hy
  exact TreeR.ne_of_apart (Or.inl TreeR.zero_lt_one) hy

theorem nonuniform (R : TreeN → H p → F) : ¬ LocalApproximants p (E p) R := by
  intro hu
  have hz := tend_zero p (E p) R (omegaHaarCompletion_energy_nonneg p) hu
  rw [show (fun n => E p (states p n)) = fun _ : TreeN => 𝟙 from
    funext (FiniteEscape.unit p)] at hz
  have bad := TreeR.limit_unique hz (omegaRealConverges_constant 𝟙)
  exact TreeR.ne_of_apart (Or.inl TreeR.zero_lt_one) bad

end LocalStar.Rootless.EscapingAgreement
