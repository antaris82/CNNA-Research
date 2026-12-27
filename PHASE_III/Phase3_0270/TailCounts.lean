import Phase3_0267.HiddenFeed
import Phase3_0267.FiniteLimit
import Phase3_0267.BlankLogic
import Phase3_0267.PhaseRead

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge
namespace CNNA.PaperELimit

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "G" => ffDRPRecordGain apparatus u
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "four" => s (s TreeN.two)
local notation "readout" => CNNA.PaperEHidden.read

def normalizer : F := ofQ (inv (qGain+qGain))

theorem fixed_scale : normalizer * (G+G) = 𝟙 := by
  have hp := site_gain.2
  rw [site_gain.1,← ofQ_zero] at hp
  have h := TreeR.lt_of_ofQ_lt hp
  have ht : 𝟘 < qGain+qGain := TOField.lt_trans h (TOField.lt_add_of_pos_right h)
  rw [normalizer,site_gain.1,← ofQ_add,← ofQ_mul,mul_comm,TField.mul_inv_cancel' (TOField.ne_of_lt ht).symm,ofQ_one]

def signal (p : N) (n : TreeN) :=
  ffDRPSourceOnly p apparatus u (lobe n) (otherLobe n)

theorem clean (p : N) (n k : TreeN) (i : Bool) :
    normalizer * readout p apparatus u (signal p n) (four+k) i = eval (feed i n) := by
  have hh := RegisterTransfer.calibrated_phase_weight p apparatus rfl u (TreeN.zero_le u)
    apparatus.out n k
  have he : readout p apparatus u (signal p n) (four+k) i = E p (signal p n) * eval (feed i n) := by
    cases i
    · exact hh.2.1
    · exact hh.2.2
  have hb : E p (signal p n) = G+G := hh.1
  rw [he,hb,← mul_assoc,fixed_scale,one_mul]

structure Deep (p : N) where
  vector : V p
  regions : TreeN → TreeN → List OmegaHaarAnchorIndex
  disjoint : ∀ n j, p3dsLayerDisjoint (regions n j)
  escape : ∀ n m, ∃ i, ∀ j, TreeN.PathLE i j → ∀ a, InL a (regions n j) → TreeN.PathLT m (ffSideDepth a.root)
  hold : TreeN → TreeN → TreeN

variable (p : N) (d : Deep p)

def noisy (i : Bool) (n j : TreeN) :=
  normalizer * readout p apparatus u
    (A p (signal p n) (p3dsLayerSum p (d.regions n j) d.vector)) (four+d.hold n j) i

theorem signal_limit (i : Bool) (n : TreeN) :
    ConvergesTo (noisy p d i n) (eval (feed i n)) := by
  have h := CNNA.PaperEHidden.deep_layer_limit p (fun _ => apparatus) (fun _ => rfl)
    (fun _ => u) (fun j => four+d.hold n j) (fun _ => i) (fun _ => signal p n)
    d.vector (E p (signal p n)) normalizer (fun _ => TreeR.le_refl _) (d.regions n)
    (d.disjoint n) (d.escape n)
  have hc := TreeR.converges_add h (omegaRealConverges_constant (eval (feed i n)))
  rw [zero_add] at hc
  intro k
  obtain ⟨l,hl⟩ := hc k
  refine ⟨l,?_⟩
  intro j hj
  have hh := hl j hj
  dsimp only at hh
  rw [left_distrib,mul_neg,clean,add_assoc,neg_add_cancel,add_zero] at hh
  exact hh

def integrated (i : Bool) (j : TreeN) : TreeN → F
  | [] => 𝟘
  | _::n => integrated i j n + noisy p d i n j

theorem integrated_limit (i : Bool) (n : TreeN) :
    ConvergesTo (fun j => integrated p d i j n) (eval (weightPrefix (feed i) n)) := by
  induction n with
  | nil =>
    change ConvergesTo (fun _ => (𝟘:F)) (eval (qconst 𝟘))
    rw [eval_const,ofQ_zero]
    exact omegaRealConverges_constant _
  | cons c n ih =>
    cases c
    change ConvergesTo _ (eval (qadd (weightPrefix (feed i) n) (feed i n)))
    rw [eval_add]
    exact TreeR.converges_add ih (signal_limit p d i n)

private theorem extract {m : TreeN} {x y : F} {e : QStar}
    (h : InBin m x e) (hc : RClose y x e) :
    ∃ r, ffDRPExactRealDrainSpec y m r := by
  let t : F := ofQ (natCast m)
  have hl := TreeR.add_le_add_right (-ofQ e) (TreeR.le_trans h.1 hc.2)
  rw [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at hl
  have hu := TreeR.add_lt_add_right (-t) (TreeR.lt_of_le_of_lt hc.1 h.2)
  rw [ofQ_add,ofQ_one,add_right_comm (ofQ (natCast m)) 𝟙,add_neg_cancel,zero_add] at hu
  have hn := TreeR.add_le_add_right (-t) hl
  change t+ -t ≤ _ at hn
  rw [add_neg_cancel] at hn
  refine ⟨y+ -t,?_,hn,hu⟩
  change t+(y+ -t) = _
  rw [add_comm y,← add_assoc,add_neg_cancel,zero_add]

theorem deep_counts (H : TreeN) :
    ∃ K, ∀ j, TreeN.PathLE K j → ∀ n, TreeN.PathLE n H → ∀ i,
      ∃ r, ffDRPExactRealDrainSpec (integrated p d i j (s n)) (run 𝟘 (feed i) (s n)).1 r := by
  obtain ⟨a,ha⟩ := all_contacts apparatus.out H
  let P := fun i (_ : Bool) n K => ∀ j, TreeN.PathLE K j →
    RClose (integrated p d i j (s n)) (eval (weightPrefix (feed i) (s n))) (eps a)
  obtain ⟨K,hK⟩ := common_precision P (fun _ _ _ _ _ h g k hk => g k (TreeN.le_trans h hk))
    (fun i _ n => integrated_limit p d i (s n) a) H
  exact ⟨K,fun j hj n hn i => extract (ha n hn i false _ (TOField.le_refl _))
    (hK n hn i false j hj)⟩

end CNNA.PaperELimit
