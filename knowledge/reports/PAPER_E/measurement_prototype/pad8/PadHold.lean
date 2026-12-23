import ServicePair
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService
namespace CNNA.PaperEPadding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "num" => (TreeR.natR : TreeN → F)
local notation "L" => TreeN.PathLE
variable (p : N) (g : FFLateralSite)

def sample (κ K : F) (Y : TreeN → F) (d : TreeN → TreeN) : TreeN → List (H p)
    | [] => []
    | _::t => serve p g κ K (Y (s t)) (sample κ K Y d t) (d t)

def Spaced (Y : TreeN → F) (d : TreeN → TreeN) (D : TreeN) :=
    ∀ t, Y (s t) = Y t ∨ L D (d t)

variable {κ K y : F} {j r m : TreeN} {xs zs : List (H p)} {Y : TreeN → F}

theorem stable (hk : 𝟘 ≤ K) (hr : Rest p g xs j) (hy : y ≤ (num j+𝟙)*P) (m : TreeN) :
    Rest p g (waitAt p g κ K y xs m) j := by
    induction m with
    | nil => exact hr
    | cons b n ih =>
        cases b
        change Rest p g (tickAt p g κ K y (waitAt p g κ K y xs n)) j
        rw [tickAt,passive p g hk (by rw [(exact_mass p g ih).1]; exact hy)]
        exact .cold (rest_shift p g κ ih)

theorem more (hk : 𝟘 ≤ K) (hr : Rest p g (serve p g κ K y xs r) j)
    (hy : y ≤ (num j+𝟙)*P) (hm : L r m) : Rest p g (serve p g κ K y xs m) j := by
    obtain ⟨b,rfl⟩ := TreeN.exists_of_le hm
    clear hm
    have eq : serve p g κ K y xs (r+b) = waitAt p g κ K y (serve p g κ K y xs r) b := by
        induction b with
        | nil => change serve p g κ K y xs (r+o) = _; rw [TreeN.add_zero]; rfl
        | cons z b ih =>
            cases z
            change serve p g κ K y xs (r+s b) = _
            rw [TreeN.add_succ]
            exact congrArg (tickAt p g κ K y) ih
    rw [eq]
    exact stable p g hk hr hy _

theorem same_release (hm : mass p g xs = mass p g zs)
    (hr : Release p g κ K y xs r) : Release p g κ K y zs r := by
    cases r with
    | nil => rw [Release,← hm]; exact hr
    | cons b r => rw [Release,fresh,← hm]; exact hr

theorem weaken {d : TreeN → TreeN} {D E : TreeN} (h : Spaced Y d E)
    (hl : L D E) : Spaced Y d D := by
    intro t
    exact (h t).imp_right (TreeN.le_trans hl)

def Uniform (κ K : F) (Y : TreeN → F) (D t : TreeN) :=
    ∃ j, num j*P ≤ Y t ∧ Y t ≤ (num j+𝟙)*P ∧
        ∀ d, Spaced Y d D → Rest p g (sample p g κ K Y d t) j

theorem advance (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ) (hw : Window Y)
    (hc : Cut Y) {D t : TreeN} (h : Uniform p g κ K Y D t) :
    ∃ E, L D E ∧ Uniform p g κ K Y E (s t) := by
    obtain ⟨j,lo,hi,hj⟩ := h
    have hu := TreeR.le_trans (hw.2 t).2 (TreeR.add_le_add_right P hi)
    rcases hc (s t) j with h|h
    · refine ⟨D,TreeN.le_refl _,j,TreeR.le_trans lo (hw.2 t).1,h,?_⟩
      intro d hd
      have hz := hj d hd
      change Rest p g (serve p g κ K (Y (s t)) (sample p g κ K Y d t) (d t)) j
      rw [serve,tickAt,passive p g hk (by rw [(exact_mass p g hz).1]; exact h)]
      exact stable p g hk (.cold (rest_shift p g κ hz)) h _
    · have hnot : ¬ Y (s t) ≤ (num j+𝟙)*P := fun hle => TreeR.not_lt_of_le hle h
      have hz := hj (fun _ => D) (fun _ => Or.inr (TreeN.le_refl D))
      have em := (exact_mass p g hz).1
      have hu' := hu
      have hc' := hc (s t) j
      rw [← em] at hu' hc'
      obtain ⟨r,hr⟩ := available p g hk hg hκ hu' hc'
      have hi' : Y (s t) ≤ (num (s j)+𝟙)*P := by
          rw [nextNum,right_distrib (num j+𝟙),one_mul]
          exact hu
      refine ⟨D+r,TreeN.le_add D r,s j,?_,hi',?_⟩
      · rw [nextNum]; exact TreeR.le_of_lt h
      intro d hd
      have hl : L r (d t) := by
          rcases hd t with eq|lt
          · rw [eq] at hnot; exact (hnot hi).elim
          · exact TreeN.le_trans (TreeN.le_add_left _ _) lt
      have hp := hj d (weaken hd (TreeN.le_add D r))
      have hrr := same_release p g (em.trans (exact_mass p g hp).1.symm) hr
      rcases transaction p g hk hg hp hu hrr with ⟨hcold,_⟩|⟨_,hhot⟩
      · exact (hnot hcold).elim
      · exact more p g hk hhot hi' hl

theorem finite (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hκ : 𝟙 < κ) (hw : Window Y)
    (hc : Cut Y) (n : TreeN) : ∃ D, ∀ t, L t n → Uniform p g κ K Y D t := by
    induction n with
    | nil =>
        refine ⟨o,?_⟩
        intro t ht
        have eq := TreeN.le_antisymm ht (TreeN.zero_le _)
        rw [show t = o from eq]
        refine ⟨o,?_,?_,fun _ _ => .empty⟩
        · rw [hw.1,show num o = 𝟘 from rfl,zero_mul]; exact TreeR.le_refl _
        · rw [hw.1,show num o = 𝟘 from rfl,zero_add,one_mul]; exact TreeR.le_of_lt price_pos
    | cons b n ih =>
        cases b
        obtain ⟨D,hd⟩ := ih
        obtain ⟨E,he,hE⟩ := advance p g hk hg hκ hw hc (hd n (TreeN.le_refl _))
        refine ⟨E,?_⟩
        intro t ht
        rcases TreeN.eq_or_lt_of_le ht with eq|lt
        · rw [eq]; exact hE
        · obtain ⟨j,lo,hi,hj⟩ := hd t (TreeN.le_of_lt_succ lt)
          exact ⟨j,lo,hi,fun d hh => hj d (weaken hh he)⟩

end CNNA.PaperEPadding
