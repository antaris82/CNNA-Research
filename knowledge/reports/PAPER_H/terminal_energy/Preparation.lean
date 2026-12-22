import Phase3_0255.CR20b40093PrefixRadius
import Phase3_0255.CR20b40093RealAnalyzer

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.MemoryGeometry CNNA.MemoryLaw CNNA.OrbitShift

namespace CNNA.SourcePreparation

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Q" => r73HaarSqDist
local notation "R" => r173RotationNorm
local notation "I" => UnaryPath.iterate
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "P" => partialTrain p c b t weak
local notation "F" => MemoryLaw.drive p c b t weak
local notation "L" => CNNA.BlindPrefix.sample p c b t weak
local notation "M" => MemoryGeometry.ray p c b t
local notation "E" => MovingFrame.embed p c b t weak
local notation "J" => MovingFrame.member p c b t weak o

private theorem ray_member (d : Bool) : J (M d) := by
    cases d
    · refine ⟨𝟙,𝟘,?_⟩
      change cl104U p c.g.first c.k = r169Frame p (cl104U p c.g.first c.k) (spare p c) 𝟙 𝟘
      rw [r169Frame,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    · exact ⟨t*(cl104A b+cl104A b),t*(cl104Beta b*cl104Beta b),rfl⟩

def Recognized (d : Bool) (x : V p) : Prop := L x (s o) o = L (M d) (s o) o

theorem recognized_iff (d : Bool) (x : V p) (hx : J x) :
    Recognized p c b t weak d x ↔ x = M d := by
    constructor
    · exact fun h => CNNA.BlindPrefix.first_injective p c b t weak x (M d) hx (ray_member p c b t weak d) h
    · exact fun h => congrArg (fun z => L z (s o) o) h

theorem distinct_reads (ht : (𝟙+r)*t=𝟙) :
    L (M false) (s o) o ≠ L (M true) (s o) o := by
    intro h
    have he := (recognized_iff p c b t weak true (M false) (ray_member p c b t weak false)).1 h
    exact (BankPath.second_read_ne p c b t ht) (he ▸ spare_bank p c)

theorem protected_read (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool) (k : TreeN) :
    Recognized p c b t weak d x ↔ L x (k+s o) k = L (M d) (s o) o := by
    rw [CNNA.BlindPrefix.shifted p c b t weak ht]
    rfl

def residual (x : V p) (d : Bool) (m : TreeN) := D p x (P d m)

local notation "Y" => residual p c b t weak

theorem residual_read (x : V p) (d : Bool) (m n i : TreeN) :
    L (Y x d m) n i = ((L x n i).1 + -(L (P d m) n i).1,
                        (L x n i).2 + -(L (P d m) n i).2) := by
    have hh : D p x (P d m) = A p x (S p (-𝟙) (P d m)) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    simp only [residual,hh,CNNA.BlindPrefix.sample,PairedRadiation.atOut,
      cl104_iterate_add p F (linear_add p c b t weak),cl104_iterate_scale p F (linear_scale p c b t weak),
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

theorem residual_early (ht : (𝟙+r)*t=𝟙) (d : Bool) (m n i : TreeN)
    (hn : TreeN.PathLE n (m+i)) : L (Y (M d) d m) n i = (𝟘,𝟘) := by
    rw [residual_read, CNNA.PrefixRadius.center_early p c b t weak d ht m n i hn,
        add_neg_cancel,add_neg_cancel]

theorem residual_late (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool) (m n i : TreeN)
    (hn : TreeN.PathLT (m+i) n) : L (Y x d m) n i = L x n i := by
    rw [residual_read,CNNA.PrefixRadius.center_late p c b t weak d ht m n i hn]
    simp only [neg_zero,add_zero]

theorem residual_energy (ht : (𝟙+r)*t=𝟙) (d : Bool) (m : TreeN) :
    B p (Y (M d) d m) (Y (M d) d m) = cl104Pow r m * cl104Pow r m := by
    rw [residual, omegaHaarCompletion_pair_self]
    exact tail_energy p c b t weak ht d m

private theorem power_pos (m : TreeN) : 𝟘 < cl104Pow r m := by
    induction m with
    | nil => exact zero_lt_one
    | cons h m ih =>
      cases h
      change 𝟘 < cl104Pow r (s m)
      rw [cl104_pow_succ]
      exact TreeR.mul_pos (PaperFNativeSampling.native_outlet_survival_interval b).1 ih

theorem residual_positive (ht : (𝟙+r)*t=𝟙) (d : Bool) (m : TreeN) :
    𝟘 < B p (Y (M d) d m) (Y (M d) d m) := by
    rw [residual_energy p c b t weak ht]
    exact TreeR.mul_pos (power_pos b m) (power_pos b m)

theorem next_usable (ht : (𝟙+r)*t=𝟙) (d : Bool) (m : TreeN) :
    L (Y (M d) d m) (s m) o = L (M d) (s m) o ∧ L (Y (M d) d m) (s m) o ≠ (𝟘,𝟘) := by
    have hl := residual_late p c b t weak ht (M d) d m (s m) o (by rw [TreeN.add_zero]; exact TreeN.lt_succ_self m)
    refine ⟨hl,?_⟩
    rw [hl]
    intro hz
    exact CNNA.BlindPrefix.pulse_asymmetry p c b t weak ht d m (by rw [hz])

theorem exact_prefix_removal (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool) (m : TreeN)
    (hx : CNNA.PrefixRadius.Known p c b t weak d m x) (hu : B p x x = 𝟙) :
    B p (Y x d m) (Y x d m) = cl104Pow r m * cl104Pow r m ∧
      (∀ n, TreeN.PathLE n m → ∀ i, L (Y x d m) n i = (𝟘,𝟘)) ∧
      (∀ n i, TreeN.PathLT (m+i) n → L (Y x d m) n i = L x n i) := by
    refine ⟨?_,?_,fun n i hn => residual_late p c b t weak ht x d m n i hn⟩
    · rw [residual,omegaHaarCompletion_pair_self]
      exact CNNA.PrefixRadius.radius p c b t weak d ht m x hx hu
    · intro n hn i
      rw [residual_read,hx n hn i,CNNA.PrefixRadius.center_known p c b t weak d ht m n hn i,
          add_neg_cancel,add_neg_cancel]

theorem admitted_excludes_delayed_edit (ht : (𝟙+r)*t=𝟙) (d : Bool) (k : TreeN) :
    ∃ x : V p, ¬ J x ∧ B p x x = 𝟙 ∧ MovingSupport.Joint p c b t weak x ∧
      (∀ n, TreeN.PathLE n (s k) → ∀ i, L x n i = L (M d) n i) ∧
      (∀ n i, R (L x n i) = R (L (M d) n i)) ∧
      L x (s (s k)) o ≠ L (M d) (s (s k)) o := by
    obtain ⟨x,hx,hu,hne,hbefore,hpower,_,hlate⟩ := CNNA.BlindPrefix.ray_counterpart p c b t weak ht d (s k)
    have hp : ∀ n, TreeN.PathLE n (s k) → ∀ i, L x n i = L (M d) n i := by
      intro n hn i
      exact hbefore n i (TreeN.ne_of_lt
        (TreeN.lt_of_lt_of_le (TreeN.lt_succ_of_le hn) (TreeN.le_add (s (s k)) i)))
    refine ⟨x,?_,hu,hx,hp,hpower,hlate⟩
    intro hmem
    apply hne
    have hh := TreeN.le_add (s o) k
    rw [TreeN.succ_add,TreeN.zero_add] at hh
    exact (recognized_iff p c b t weak d x hmem).1 (hp (s o) hh o)

theorem recognized_with_use (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool)
    (hx : J x) (hread : Recognized p c b t weak d x) :
    (∀ k, L x (k+s o) k = L (M d) (s o) o) ∧
      (∀ m, B p (Y x d m) (Y x d m) = cl104Pow r m * cl104Pow r m ∧
          𝟘 < B p (Y x d m) (Y x d m) ∧ L (Y x d m) (s m) o = L x (s m) o ∧
          L (Y x d m) (s m) o ≠ (𝟘,𝟘)) := by
    have he := (recognized_iff p c b t weak d x hx).1 hread
    subst x
    exact ⟨fun k => (protected_read p c b t weak ht (M d) d k).1 rfl,
       fun m => ⟨residual_energy p c b t weak ht d m,
        residual_positive p c b t weak ht d m,(next_usable p c b t weak ht d m).1,
        (next_usable p c b t weak ht d m).2⟩⟩

theorem delayed_circular_excluded (ht : (𝟙+r)*t=𝟙) (k : TreeN) :
    ∃ x : Bool → CNNA.PhasePackets.Space p, x false ≠ x true ∧
      (∀ n, TreeN.PathLE n (s k) → ∀ i,
        CNNA.BlindCircular.view p c b t weak (x false) n i =
        CNNA.BlindCircular.view p c b t weak (x true) n i) ∧
      ¬ (∀ d, J (x d).1 ∧ J (x d).2) := by
    obtain ⟨x,_,hne,hp,_,_,_,_,_⟩ := CNNA.BlindCircular.twin_sources p c b t weak ht (s k) (s k) (TreeN.le_refl _)
    refine ⟨x,hne,hp,?_⟩
    intro hbank
    apply hne
    have hl := TreeN.le_add (s o) k
    rw [TreeN.succ_add,TreeN.zero_add] at hl
    have he := hp (s o) hl o
    exact Prod.ext (CNNA.BlindPrefix.first_injective p c b t weak _ _
      (hbank false).1 (hbank true).1 (congrArg Prod.fst he))
      (CNNA.BlindPrefix.first_injective p c b t weak _ _
      (hbank false).2 (hbank true).2 (congrArg Prod.snd he))

end CNNA.SourcePreparation

#print axioms CNNA.SourcePreparation.recognized_iff
#print axioms CNNA.SourcePreparation.distinct_reads
#print axioms CNNA.SourcePreparation.protected_read
#print axioms CNNA.SourcePreparation.residual_read
#print axioms CNNA.SourcePreparation.residual_early
#print axioms CNNA.SourcePreparation.residual_late
#print axioms CNNA.SourcePreparation.residual_energy
#print axioms CNNA.SourcePreparation.residual_positive
#print axioms CNNA.SourcePreparation.next_usable
#print axioms CNNA.SourcePreparation.exact_prefix_removal
#print axioms CNNA.SourcePreparation.admitted_excludes_delayed_edit
#print axioms CNNA.SourcePreparation.recognized_with_use
#print axioms CNNA.SourcePreparation.delayed_circular_excluded
