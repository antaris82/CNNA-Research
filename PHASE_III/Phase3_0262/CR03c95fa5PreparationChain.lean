import Phase3_0262.CR03c95fa5NativeRegister
import Phase3_0262.CR03c95fa5PreparedAnalyzer
import Phase3_0262.CR03c95fa5BankExtraction
import Phase3_0262.CR03c95fa5OperationalRegister
import Phase3_0262.CR03c95fa5FiniteRead

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.MemoryGeometry CNNA.FiniteRead

namespace CNNA.PreparationChain

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "I" => UnaryPath.iterate
local notation "R" => r173RotationNorm
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "L" => BlindPrefix.sample p c b t weak
local notation "M" => MemoryGeometry.ray p c b t
local notation "P" => r174PlaneProjection p (cl104U p c.g.first c.k) (spare p c)
local notation "Q" => r174PlaneComplement p (cl104U p c.g.first c.k) (spare p c)
local notation "Z" => ((𝟘,𝟘) : C)
local notation "O" => PairedRadiation.atOut p c
local notation "Y" => OperationalRegister.run p c b t weak

def run (x : V p) (k : TreeN) :=
    (Y (BankExtraction.swap p c (x,omegaHaarCompletion_zero p)).1 Z k,
     I F (s k) (BankExtraction.swap p c (x,omegaHaarCompletion_zero p)).2)

local notation "U" => run p c b t weak

theorem split (x : V p) (k : TreeN) :
    U x k = (Y (P x) Z k, I F (s k) (Q x)) := by
    rw [run,BankExtraction.clean]

theorem total (ht : (𝟙+r)*t=𝟙) (x : V p) (k : TreeN) :
    B p (U x k).2 (U x k).2 +
      (B p (U x k).1.1 (U x k).1.1 + R (U x k).1.2) = B p x x := by
    rw [split]
    change B p (I F (s k) (Q x)) (I F (s k) (Q x)) +
      (B p (Y (P x) Z k).1 (Y (P x) Z k).1 + R (Y (P x) Z k).2) = _
    rw [OperationalRegister.balance p c b t weak ht,cl104_iterate_pair p F
        (MemoryLaw.pair p c b t ht weak)]
    exact (BankExtraction.decomposition p c x x).symm

theorem identify (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool) (k : TreeN) :
    (U x k).1.2 = WeightedPair.shape b d ↔ P x = M d := by
    rw [split]
    exact OperationalRegister.identifies p c b t weak ht (P x)
        (BankExtraction.prepared p c b t weak x) d k

theorem read_before (x : V p) (k : TreeN) :
    (U x k).1.2 = L (P x) (s o) o := by
    rw [split]
    exact OperationalRegister.retained p c b t weak (P x) Z k

theorem later (ht : (𝟙+r)*t=𝟙) (x : V p) (k : TreeN) :
    O (U x (s k)).1.1 o = L (P x) (s (s k)) o := by
    rw [split]
    exact OperationalRegister.later p c b t weak ht (P x) Z k

theorem finite_preparation (ht : (𝟙+r)*t=𝟙) :
    ∃ n : TreeN, eps n < gap b ∧
    ∀ x : V p, (∃ d, P x = M d) →
      (∃ q, RClose (contrast (U x o).1.2) (ofQ q) (eps n)) ∧
      ∀ q, RClose (contrast (U x o).1.2) (ofQ q) (eps n) →
        P x = M (label q) ∧ ∀ k,
        (U x k).1.2 = WeightedPair.shape b (label q) ∧
        B p (U x k).1.1 (U x k).1.1 = r*r ∧ 𝟘 < r*r ∧
        O (U x (s k)).1.1 o = L (M (label q)) (s (s k)) o ∧
        O (U x (s k)).1.1 o ≠ Z := by
    obtain ⟨n,hn⟩ := TOField.exists_eps_lt (gap_pos b)
    refine ⟨n,hn,?_⟩
    rintro x ⟨d,hd⟩
    rw [read_before,hd]
    refine ⟨exists_rat_close _ n,?_⟩
    intro q hq
    rw [robust p c b t weak ht d _ q hn hq]
    refine ⟨rfl,?_⟩
    intro k
    refine ⟨(identify p c b t weak ht x d k).2 hd,?_⟩
    rw [split,split,hd]
    have h := OperationalRegister.ray_budget p c b t weak ht d k
    exact ⟨h.1,h.2.1,OperationalRegister.usable p c b t weak ht d k⟩

local notation "G" => MemoryLaw.inverse p c b t weak
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "W" => PairedRadiation.write p c
local notation "D" => SourcePreparation.residual p c b t weak

theorem single_train (d : Bool) :
    OrbitShift.partialTrain p c b t weak d (s o) = G (W o (WeightedPair.shape b d)) := by
    change G (A p (S p 𝟙 (W o (WeightedPair.shape b d))) (omegaHaarCompletion_zero p)) = _
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero]

theorem state_after (ht : (𝟙+r)*t=𝟙) (d : Bool) :
    F (D (M d) d (s o)) = OperationalRegister.replace p c (F (M d)) Z := by
    rw [SourcePreparation.residual,single_train]
    have h (x y : V p) : omegaHaarCompletion_difference p x y = A p x (S p (-𝟙) y) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    have hz : W o Z = omegaHaarCompletion_zero p := by
        simp only [PairedRadiation.write,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    rw [h,MemoryLaw.linear_add,MemoryLaw.linear_scale,(MemoryLaw.reversible p c b t ht weak _).2,
        OperationalRegister.replace,BankPath.fresh p c b t ht,hz,omegaHaarCompletion_add_zero]

theorem actual_body (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool) (hx : P x = M d) (k : TreeN) :
    (U x k).1.1 = I F (s k) (D (M d) d (s o)) := by
    rw [split,hx,OperationalRegister.run_eq,OrbitShift.shift p F k (D (M d) d (s o)),state_after p c b t weak ht]

theorem actual_frame (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool) (hx : P x = M d) (k : TreeN) :
    (U x (s (s k))).1.1 = PreparedAnalyzer.frame p c b t weak d (s o) k := by
    rw [actual_body p c b t weak ht x d hx,PreparedAnalyzer.frame,
       TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_zero]

def delayed (x : V p) (k : TreeN) := (U x (s (s k))).1.1

theorem delayed_iff (ht : (𝟙+r)*t=𝟙) (x y : V p)
    (hx : P x = M false) (hy : P y = M true) (q : K) (k : TreeN) :
    RealAnalyzer.energy p c (𝟙,𝟘) (𝟘,𝟙) q (delayed p c b t weak x k) k =
    RealAnalyzer.energy p c (𝟙,𝟘) (𝟘,𝟙) q (delayed p c b t weak y k) k ↔
      weak = false ∧ r = q + q := by
    rw [delayed,delayed,actual_frame p c b t weak ht x false hx,
        actual_frame p c b t weak ht y true hy]
    exact PreparedAnalyzer.power_equal_iff p c b t weak ht q (s o) k

theorem later_separation (ht : (𝟙+r)*t=𝟙) (x y : V p)
    (hx : P x = M false) (hy : P y = M true) (k : TreeN) :
    RealAnalyzer.selfPower p c (𝟙,𝟘) (𝟘,𝟙) (delayed p c b t weak x k) k ≠
    RealAnalyzer.selfPower p c (𝟙,𝟘) (𝟘,𝟙) (delayed p c b t weak y k) k := by
    rw [delayed,delayed,actual_frame p c b t weak ht x false hx,
        actual_frame p c b t weak ht y true hy]
    exact PreparedAnalyzer.self_separates p c b t weak ht (s o) k

def inside (x : V p) (n k : TreeN) := (U x (k+s (s n))).1.1

theorem actual_inside (ht : (𝟙+r)*t=𝟙) (x : V p) (d : Bool) (hx : P x = M d) (n k : TreeN) :
    inside p c b t weak x n k = PreparedAnalyzer.interior p c b t weak d (s o) n k := by
    rw [inside,actual_body p c b t weak ht x d hx,PreparedAnalyzer.interior,TreeN.add_succ k (s (s n))]

theorem interior_separation (ht : (𝟙+r)*t=𝟙) (x y : V p)
    (hx : P x = M false) (hy : P y = M true) (n k : TreeN) (hn : TreeN.PathLE (s o) n) :
    RealAnalyzer.selfPower p c (𝟙,𝟘) (𝟘,𝟙) (inside p c b t weak x n k) k ≠
    RealAnalyzer.selfPower p c (𝟙,𝟘) (𝟘,𝟙) (inside p c b t weak y n k) k := by
    rw [actual_inside p c b t weak ht x false hx,actual_inside p c b t weak ht y true hy]
    exact PreparedAnalyzer.interior_separates p c b t weak ht (s o) n k hn

def nativeRun (x : V p) (k : TreeN) := NativeRegister.recorded p c b t weak (P x) k
local notation "T" => nativeRun p c b t weak
local notation "H" => NativeRegister.saved p c

theorem packed (ht : (𝟙+r)*t=𝟙) (x : V p) (k : TreeN) :
    T x k = NativeRegister.pack p c (U x k).1 := by
    rw [split]
    exact (NativeRegister.realization p c b t weak ht (P x)
        (NativeRegister.clear_of_member p c b t weak _ (BankExtraction.prepared p c b t weak x)) k).1

theorem native_read (ht : (𝟙+r)*t=𝟙) (x : V p) (k : TreeN) :
    H (T x k) = L (P x) (s o) o :=
    NativeRegister.memory p c b t weak ht (P x)
        (NativeRegister.clear_of_member p c b t weak _ (BankExtraction.prepared p c b t weak x)) k

theorem native_outputs (ht : (𝟙+r)*t=𝟙) (x : V p) (k i : TreeN) :
    O (T x k) i = O (U x k).1.1 i := by
    rw [packed p c b t weak ht,NativeRegister.no_output]

theorem native_self (ht : (𝟙+r)*t=𝟙) (x : V p) (k j : TreeN) (u v : C) :
    RealAnalyzer.selfPower p c u v (T x k) j =
    RealAnalyzer.selfPower p c u v (U x k).1.1 j := by
    simp only [RealAnalyzer.selfPower,RealAnalyzer.trace,native_outputs p c b t weak ht]

theorem native_interior (ht : (𝟙+r)*t=𝟙) (x y : V p)
    (hx : P x = M false) (hy : P y = M true) (n k : TreeN) (hn : TreeN.PathLE (s o) n) :
    RealAnalyzer.selfPower p c (𝟙,𝟘) (𝟘,𝟙) (T x (k+s (s n))) k ≠
    RealAnalyzer.selfPower p c (𝟙,𝟘) (𝟘,𝟙) (T y (k+s (s n))) k := by
    rw [native_self p c b t weak ht,native_self p c b t weak ht]
    exact interior_separation p c b t weak ht x y hx hy n k hn

theorem native_finite (ht : (𝟙+r)*t=𝟙) :
    ∃ n : TreeN, eps n < gap b ∧
    ∀ x : V p, (∃ d, P x = M d) →
      (∃ q, RClose (contrast (H (T x o))) (ofQ q) (eps n)) ∧
      ∀ q, RClose (contrast (H (T x o))) (ofQ q) (eps n) →
        P x = M (label q) ∧ ∀ k,
        H (T x k) = WeightedPair.shape b (label q) ∧
        O (T x (s k)) o = L (M (label q)) (s (s k)) o ∧
        O (T x (s k)) o ≠ Z := by
    obtain ⟨n,hn⟩ := TOField.exists_eps_lt (gap_pos b)
    refine ⟨n,hn,?_⟩
    rintro x ⟨d,hd⟩
    rw [native_read p c b t weak ht,hd]
    refine ⟨exists_rat_close _ n,?_⟩
    intro q hq
    rw [robust p c b t weak ht d _ q hn hq]
    refine ⟨rfl,?_⟩
    intro k
    unfold nativeRun
    rw [hd]
    exact NativeRegister.usable_read p c b t weak ht d k

local notation "Aₙ" => BankExtraction.run p c b t weak
local notation "κ" => (cl104Beta b * cl104Beta b +
    (cl104A b * cl104Beta b)*(cl104A b * cl104Beta b))

theorem stored_budget (ht : (𝟙+r)*t=𝟙) (x : V p) (k n : TreeN) :
    κ * B p (Aₙ x n).1 (Aₙ x n).1 =
      (cl104Pow r n * cl104Pow r n) * R (H (T x k)) ∧
    (𝟘 < R (H (T x k)) ↔ 𝟘 < B p (Aₙ x n).1 (Aₙ x n).1) := by
    rw [native_read p c b t weak ht,← BankExtraction.actual p c b t weak,
        ← BankExtraction.record_exact p c b t weak]
    exact ⟨BankExtraction.early_budget p c b t weak ht x n,
        BankExtraction.early_positive_iff p c b t weak ht x n⟩

theorem same_active (ht : (𝟙+r)*t=𝟙) (x : V p) (n : TreeN) :
    P (T x n) = (Aₙ x (s n)).1 := by
    have h := NativeRegister.same_bank p c b t weak ht (P x)
        (NativeRegister.clear_of_member p c b t weak _ (BankExtraction.prepared p c b t weak x)) n
    rw [BankExtraction.run_split]
    change P (T x n) = P (I F (s n) (P x))
    have h₁ : B p (cl104U p c.g.first c.k) (T x n) =
        B p (cl104U p c.g.first c.k) (I F (s n) (P x)) := congrArg Prod.fst h
    have h₂ : B p (spare p c) (T x n) =
        B p (spare p c) (I F (s n) (P x)) := congrArg Prod.snd h
    unfold r174PlaneProjection
    rw [omegaHaarCompletion_pair_comm p (T x n) (cl104U p c.g.first c.k),
        omegaHaarCompletion_pair_comm p (T x n) (spare p c),h₁,h₂,
        omegaHaarCompletion_pair_comm p (cl104U p c.g.first c.k),
        omegaHaarCompletion_pair_comm p (spare p c)]
    rfl

theorem native_budget (ht : (𝟙+r)*t=𝟙) (x : V p) (n : TreeN) :
    κ * B p (P (T x n)) (P (T x n)) =
      (cl104Pow r (s n) * cl104Pow r (s n)) * R (H (T x o)) ∧
    (𝟘 < R (H (T x o)) ↔ 𝟘 < B p (P (T x n)) (P (T x n))) := by
    rw [same_active p c b t weak ht]
    exact stored_budget p c b t weak ht x o (s n)

end CNNA.PreparationChain
