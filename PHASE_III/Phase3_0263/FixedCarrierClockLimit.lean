import Phase3_0263.FixedCarrierClock

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.FixedCarrierClockLimit
open EdgeReturn FixedEdgeOffRow FixedEdgeEntryLimit FixedEdgePhaseLimit FixedCarrierClock

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "J" => OmegaOrientedEdge o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "C" => r164EdgeCoord
local notation "L" => TreeN.PathLE
local notation "Ad" k => Child (r248Arity k)

def admitLabel (q j : TreeN) : Ad q :=
  if h : TreeN.PathLT j (r248Arity q) then ⟨j,h⟩
  else ⟨o,TreeN.zero_lt_succ _⟩

theorem label_idx (q j : TreeN) (h : L j q) : (admitLabel q j).idx = j := by
  unfold admitLabel
  rw [dite_eq_left (TreeN.lt_succ_of_le (TreeN.le_trans h (TreeN.le_succ q)))]

theorem root_dot (p : N) (a b : TreeN) :
    B p (U p (p,a)) (U p (p,b)) = ofQ (pt b a) := by
  unfold pt ind
  by_cases h : a = b
  · rw [h,decide_eq_true rfl,r163EdgeUnit_pair_self,ofQ_one]
  · have hh : (p,b) ≠ (p,a) := fun he => h (congrArg Prod.snd he).symm
    rw [decide_eq_false h,r163EdgeUnit_pair_distinct p _ _ hh,ofQ_zero]

theorem visible_off (p : N) (phase : F) (e : J) (he : p ≠ e.1) :
    visible p phase (U p e) = U p e := by
  apply r164EdgeCoord_ext p
  intro f
  rw [coord]
  by_cases hf : p = f.1
  · have hh : f ≠ e := fun h => he (h ▸ hf)
    have hz : C p (U p e) f = 𝟘 := r163EdgeUnit_pair_distinct p _ _ hh
    rw [ite_eq_left hf,hz,mul_zero]
  · exact ite_eq_right hf

theorem entries (p : N) (q w r : TreeN → TreeN) (phase : F)
    (hq : Growing q) (hw : ∀ n, L (q n) (w n))
    (hc : TreeR.ConvergesTo (fun n => cosineRead (q n) (w n) (r n)) phase) (e f : J) :
    TreeR.ConvergesTo (fun n => B p (action p q w r n (U p e)) (U p f))
      (B p (visible p phase (U p e)) (U p f)) := by
  by_cases he : p = e.1
  · by_cases hf : p = f.1
    · obtain ⟨v,a⟩ := e
      obtain ⟨u,b⟩ := f
      change p = v at he
      change p = u at hf
      subst v
      subst u
      let i := fun n => admitLabel (q n) b
      let j := fun n => admitLabel (q n) a
      obtain ⟨M,hM⟩ := hq (TreeN.maxN a b)
      have hi (n : TreeN) (hn : L M n) : (i n).idx = b :=
        label_idx _ _ (TreeN.le_trans (TreeN.le_maxN_right a b) (hM n hn))
      have hj (n : TreeN) (hn : L M n) : (j n).idx = a :=
        label_idx _ _ (TreeN.le_trans (TreeN.le_maxN_left a b) (hM n hn))
      let d : F := ofQ (pt b a)
      have hd : ∃ K, ∀ n, L K n → ofQ (pt (i n).idx (j n).idx) = d :=
        ⟨M,fun n hn => by rw [hi n hn,hj n hn]⟩
      have hh := FixedEdgePhaseLimit.fixed_labels p q w r i j hq hw d phase hd hc
      have hvis : B p (visible p phase (U p (p,a))) (U p (p,b)) = phase*d := by
        change C p (visible p phase (U p (p,a))) (p,b) = _
        rw [coord,ite_eq_left rfl]
        unfold r164EdgeCoord d
        rw [root_dot]
      rw [hvis]
      apply eventually_same hh
      refine ⟨M,fun n hn => ?_⟩
      rw [signal,root,root,action,hi n hn,hj n hn,omegaHaarCompletion_pair_comm]
    · have h : B p (visible p phase (U p e)) (U p f) = B p (U p e) (U p f) := by
        change C p (visible p phase (U p e)) f = C p (U p e) f
        rw [coord,ite_eq_right hf]
      rw [h]
      exact entry_off_test p q w r e f hq hw hf
  · rw [visible_off p phase e he]
    exact entry_off_input p q w r e f hq hw he

theorem fixed_carrier_weak_limit (p : N) (q w r : TreeN → TreeN) (phase : F)
    (hq : Growing q) (hw : ∀ n, L (q n) (w n)) (hp : phase*phase ≤ 𝟙)
    (hc : TreeR.ConvergesTo (fun n => cosineRead (q n) (w n) (r n)) phase)
    (x y : H p) :
    TreeR.ConvergesTo (fun n => B p (action p q w r n x) y) (B p (visible p phase x) y) :=
  FixedCarrierOperatorWeak.weak_of_edges p (action p q w r) (visible p phase) (controlled_action p q w r)
    (controlled_visible p phase hp) (entries p q w r phase hq hw hc) x y

theorem no_composition (p : N) (j : TreeN) :
    visible p 𝟘 (visible p 𝟘 (U p (p,j))) ≠ visible p (-𝟙) (U p (p,j)) := by
  intro h
  have hh := congrArg (fun x => C p x (p,j)) h
  change C p (visible p 𝟘 (visible p 𝟘 (U p (p,j)))) (p,j) =
    C p (visible p (-𝟙) (U p (p,j))) (p,j) at hh
  rw [coord,ite_eq_left rfl,zero_mul,coord,ite_eq_left rfl] at hh
  change (𝟘 : F) = -𝟙 * B p (U p (p,j)) (U p (p,j)) at hh
  rw [r163EdgeUnit_pair_self,mul_one] at hh
  have hz := congrArg (fun a : F => -a) hh
  rw [neg_zero,neg_neg] at hz
  exact TreeR.zero_ne_one hz

end LocalStar.Rootless.FixedCarrierClockLimit
