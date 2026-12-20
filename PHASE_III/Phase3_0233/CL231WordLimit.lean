import Phase3_0233.CL231WordBound
import Phase3_0232.CL230MaskLimit

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.WordLimit
open WordBound

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "J" => OmegaOrientedEdge o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "U" => r163EdgeUnit
local notation "δ" => r73HaarSqDist
local notation "L" => TreeN.PathLE

def Growing (k : TreeN → TreeN) : Prop :=
    ∀ i, ∃ t, ∀ n, L t n → L i (k n)

def Small (ws : TreeN → Schedule) (k : TreeN → TreeN) : Prop :=
    ∀ i, ∃ t, ∀ n, L t n → cost (k n) (Word.depth (ws n)) ≤ eps (K := QStar) i

def sequence (p : N) (ws : TreeN → Schedule) (n : TreeN) : H p → H p := run p (ws n)

def visits (ws : TreeN → Schedule) (n : TreeN) : N → Bool := parity (ws n)

section
variable (p : N) (ws : TreeN → Schedule) (k : TreeN → TreeN)
    (had : ∀ n, admissible (k n) (ws n)) (hg : Growing k) (hc : Small ws k)
include had hg hc

theorem near : MaskLimit.Near p (sequence p ws) (MaskLimit.Signs p (visits ws)) := by
    apply MaskLimit.approx p _ _ (fun n => run_pair p (ws n))
      (fun n => SignMask.pair p (visits ws n))
    intro e i
    obtain ⟨t,ht⟩ := hg (TurnBound.base e.1 e.2)
    obtain ⟨u,hu⟩ := hc i
    refine ⟨TreeN.maxN t u,?_⟩
    intro n hn
    have h1 := ht n (TreeN.le_trans (TreeN.le_maxN_left _ _) hn)
    have h2 := hu n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)
    exact TreeR.le_trans (word_bound p (ws n) (k n) e h1 (had n)) (TreeR.ofQ_le_ofQ h2)

theorem criterion (g : N → Bool) :
    MaskLimit.Strong p (sequence p ws) (SignMask.flip p g) ↔ MaskLimit.Matches (visits ws) g :=
    MaskLimit.criterion p _ _ (near p ws k had hg hc) g

theorem stable (V : H p → H p) (hV : MaskLimit.Strong p (sequence p ws) V) (a : N) :
    ∃ t, ∀ n m, L t n → L t m → parity (ws n) a = parity (ws m) a :=
    MaskLimit.stable p (visits ws) V (MaskLimit.transfer p _ _ V (near p ws k had hg hc) hV) a

theorem attained (V : H p → H p) (hV : MaskLimit.Strong p (sequence p ws) V) :
    MaskLimit.Attained p V := ⟨sequence p ws,visits ws,near p ws k had hg hc,hV⟩

theorem involutive (V : H p → H p) (hV : MaskLimit.Strong p (sequence p ws) V) (x : H p) :
    V (V x) = x := MaskLimit.involutive p V (attained p ws k had hg hc V hV) x

theorem half (T V : H p → H p) (hV : MaskLimit.Strong p (sequence p ws) V)
    (hT : ∀ x, T x = V (V x)) : T = fun x => x :=
    MaskLimit.half p T V (attained p ws k had hg hc V hV) hT

end

theorem divisible {Time : Type} (p : N) (T : Time → H p → H p)
    (hd : ∀ t, ∃ r, ∀ x, T t x = T r (T r x))
    (hr : ∀ r, ∃ ws : TreeN → Schedule, ∃ k : TreeN → TreeN,
      (∀ n, admissible (k n) (ws n)) ∧ Growing k ∧ Small ws k ∧
        MaskLimit.Strong p (sequence p ws) (T r)) (t : Time) :
    T t = fun x => x := by
    obtain ⟨r,h⟩ := hd t
    obtain ⟨ws,k,had,hg,hc,hV⟩ := hr r
    exact half p ws k had hg hc (T t) (T r) hV h

theorem double_cost (k r : TreeN) :
    cost k (r + r) = (cost k r + cost k r) + (cost k r + cost k r) := by
    unfold cost
    rw [natCast_add,right_distrib,left_distrib,right_distrib,right_distrib]

def doubled (ws : TreeN → Schedule) (n : TreeN) := ws n ++ ws n

theorem double_small (ws : TreeN → Schedule) (k : TreeN → TreeN) (hc : Small ws k) :
    Small (doubled ws) k := by
    intro i
    obtain ⟨t,ht⟩ := hc (s (s i))
    refine ⟨t,?_⟩
    intro n hn
    have hh := TOField.add_le_add (ht n hn) (ht n hn)
    rw [eps_succ_add] at hh
    have hd := TOField.add_le_add hh hh
    rw [eps_succ_add] at hd
    rw [doubled,← p3wl_appL_eq_append,WordAlg.depth_appL,double_cost]
    exact hd

theorem square_sequence (p : N) (ws : TreeN → Schedule) (k : TreeN → TreeN)
    (had : ∀ n, admissible (k n) (ws n)) (hg : Growing k) (hc : Small ws k) :
    MaskLimit.Strong p (fun n x => run p (ws n) (run p (ws n) x)) (fun x => x) := by
    have ha (n : TreeN) : admissible (k n) (doubled ws n) :=
      admissible_append _ _ _ (had n) (had n)
    have hm : MaskLimit.Matches (visits (doubled ws)) (fun _ => false) := by
      intro a
      refine ⟨o,?_⟩
      intro n _
      rw [visits,doubled,parity_double]
    have he := (criterion p (doubled ws) k ha hg (double_small ws k hc) (fun _ => false)).mpr hm
    have hrun : sequence p (doubled ws) = fun n x => run p (ws n) (run p (ws n) x) :=
      funext (fun n => funext (fun x => run_append p (ws n) (ws n) x))
    rw [hrun,show SignMask.flip p (fun _ => false) = fun x => x from funext (SignMask.none p)] at he
    exact he

end LocalStar.Rootless.WordLimit
