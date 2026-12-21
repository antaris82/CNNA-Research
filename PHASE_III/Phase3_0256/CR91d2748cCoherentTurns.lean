import Phase3_0256.CR91d2748cMarkCoupling
import Phase3_0256.CR91d2748cStrongTurns
import Phase3_0256.CR91d2748cNormBarrier
import Phase3_0254.CR53d36368HelicityTest

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.MarkCoupling CNNA.PortHolonomy CNNA.OrbitShift CNNA.FiniteTurns

namespace CNNA.CoherentTurns

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "E" => omegaHaarCompletion_energy
local notation "Q" => r73HaarSqDist
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "bar" => r173RotationInv
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N)

theorem support {x : V p} (h : Mix p x) : ∃ l, r178FiniteSupported p l x := by
    induction h with
    | zero => exact ⟨[],fun _ _ => omegaHaarCompletion_pair_zero_left p _⟩
    | mark v i n =>
      exact ⟨_,p3bb_marking_member_support p v i (MarkSpan.mark i n) _
        ⟨𝟘,𝟙,(r169Frame_second p _ _).symm⟩⟩
    | sub _ _ ih ig =>
      obtain ⟨l,h⟩ := ih
      obtain ⟨r,g⟩ := ig
      refine ⟨appL l r,fun e he => ?_⟩
      have hh := h e (fun hi => he (inL_appL_left _ hi))
      have gg := g e (fun hi => he (inL_appL_right _ hi))
      rw [r164EdgeCoord] at hh gg ⊢
      rw [omegaHaarCompletion_pair_difference_left,hh,gg,neg_zero,add_zero]
    | scale a _ ih =>
      obtain ⟨l,h⟩ := ih
      refine ⟨l,fun e he => ?_⟩
      have hh := h e he
      rw [r164EdgeCoord] at hh ⊢
      rw [omegaHaarCompletion_pair_scale_left,hh,mul_zero]

theorem finite {g : V p → V p} (h : Circuit p g) :
    ∃ l, ∀ x, r178FiniteSupported p l (g x) := by
    induction h with
    | zero => exact ⟨[],fun _ _ _ => omegaHaarCompletion_pair_zero_left p _⟩
    | couple _ hv =>
      obtain ⟨l,h⟩ := support p hv
      refine ⟨l,fun x e he => ?_⟩
      have hh := h e he
      rw [r164EdgeCoord] at hh ⊢
      rw [rank,omegaHaarCompletion_pair_scale_left,hh,mul_zero]
    | add _ _ ih ig =>
      obtain ⟨l,h⟩ := ih
      obtain ⟨r,g⟩ := ig
      refine ⟨appL l r,fun x e he => ?_⟩
      have hh := h x e (fun hi => he (inL_appL_left _ hi))
      have gg := g x e (fun hi => he (inL_appL_right _ hi))
      rw [r164EdgeCoord] at hh gg ⊢
      rw [omegaHaarCompletion_pair_add_left,hh,gg,add_zero]

def applyTo (g : V p → V p) (x : V p) := A p x (g x)

theorem common {g : V p → V p} (h : Circuit p g) : NormBarrier.Common p (applyTo p g) := by
    obtain ⟨l,hl⟩ := finite p h
    refine ⟨l,fun x e he => ?_⟩
    have hh := hl x e he
    rw [r164EdgeCoord] at hh ⊢
    rw [omegaHaarCompletion_pair_difference_left,applyTo,omegaHaarCompletion_pair_add_left,
        hh,add_zero,add_neg_cancel]

variable (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "J" => MovingSupport.Joint p c b t weak
local notation "T" => translate p c b t weak
local notation "R" => turn p c b t weak
local notation "X" => Acts p c b t weak

def Target (q : C) (n k : TreeN) (g : V p → V p) : Prop :=
    Circuit p g ∧ ∀ x, Q p (R q n x) (applyTo p g x) ≤ tol k * E p x

def Windows (q : C) : Prop :=
    ∀ n k, ∃ g, Target p c b t weak q n k g ∧
        ∀ i j, TreeN.PathLE i n → TreeN.PathLE j n → ∀ w,
          Q p (T i j (P q w)) (applyTo p g (T i j w)) ≤ tol k * E p (T i j w)

theorem realize (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q) :
    Windows p c b t weak q := by
    intro n k
    obtain ⟨g,hg,h⟩ := window p c b t weak ht q hq n k
    refine ⟨g,⟨hg,h⟩,fun i j hi hj w => ?_⟩
    exact (orbit p c b t weak ht q i j n hi hj w) ▸ h (T i j w)

theorem marked (ht : (𝟙+r)*t=𝟙) (v : N) (k : TreeN) (m : r173Marking k) :
    ∃ (L D : V p) (H U : R165Endo p) (q u : C)
        (hq : r173RotationUnit q) (hu : r173RotationUnit u),
        r170OrthonormalFrame p L D ∧
        (∀ x, r171FrameMember p L D x ↔ r173MarkingMember p v k m x) ∧
        r173Holonomy p v k m H ∧ r173Holonomy p v k m U ∧
        LoopScreenBridge.Matches p L D H q hq ∧ LoopScreenBridge.Matches p L D U u hu ∧
        (q,u) ≠ (bar q,bar u) ∧
        (∀ f, Transfer p c b t weak L D H f (orient f q) ∧
              Transfer p c b t weak L D U f (orient f u) ∧
              Windows p c b t weak (orient f q) ∧ Windows p c b t weak (orient f u)) := by
    obtain ⟨L,D,H,U,q,u,hq,hu,hf,hm,hh,hg,ha,hb,hx,he,_⟩ :=
        HelicityTest.marked_comparison p c b t weak ht v k m
    exact ⟨L,D,H,U,q,u,hq,hu,hf,hm,hh,hg,ha,hb,he,fun f =>
        ⟨(hx f).1,(hx f).2,realize p c b t weak ht _ (orient_unit f q hq),
                           realize p c b t weak ht _ (orient_unit f u hu)⟩⟩

theorem obstruction (ht : (𝟙+r)*t=𝟙) (q : C)
    (h : ∀ ε : K, 𝟘 < ε → ∃ g, Circuit p g ∧
        ∀ x y, X q x y → B p x x = 𝟙 → Q p (applyTo p g x) y ≤ ε) : q = r173RotationOne := by
    apply (NormBarrier.uniform_iff p c b t weak ht q).mp
    intro e he
    obtain ⟨g,hg,h⟩ := h e he
    exact ⟨_,common p hg,h⟩

theorem via (x y z : V p) (k : TreeN) (hx : Q p x y ≤ tol (s (s k)))
    (hz : Q p y z ≤ tol (s (s k))) : Q p x z ≤ tol k :=
    TreeR.le_trans (p3j_sqdist_triangle_bound p x y z) (StrongTurns.combine _ _ _ hx hz)

theorem tail (x : V p) (k : TreeN) :
    ∃ i, ∀ n, TreeN.PathLE i n → tol n * E p x ≤ tol k := by
    obtain ⟨i,hi⟩ := MarkCoupling.shrink (E p x) k
    exact ⟨i,fun n hn => TreeR.le_trans (MarkCoupling.right_le
        (omegaHaarCompletion_energy_nonneg p x) (ofQ_le_ofQ (eps_le_eps hn))) hi⟩

theorem refine_transport (x : V p) (L : V p → V p) (hL : MarkDynamics.isom p L)
    (h : ∀ k, ∃ i, ∀ q : C, r173RotationUnit q → ∀ n m, TreeN.PathLE i n → TreeN.PathLE i m →
        Q p (R q n (L x)) (L (R q m x)) ≤ tol k) (k : TreeN) :
    ∃ j, ∀ q : C, r173RotationUnit q → ∀ n m, TreeN.PathLE j n → TreeN.PathLE j m →
        ∀ g h, Target p c b t weak q n n g → Target p c b t weak q m m h →
        Q p (applyTo p g (L x)) (L (applyTo p h x)) ≤ tol k := by
    obtain ⟨i,hi⟩ := h (s (s (s (s k))))
    obtain ⟨a,ha⟩ := tail p x (s (s (s (s k))))
    obtain ⟨d,hd⟩ := tail p x (s (s k))
    refine ⟨TreeN.maxN (TreeN.maxN i a) d,fun q hq n m hn hm g f hg hf => ?_⟩
    have h1 := TreeN.le_trans (TreeN.le_maxN_left _ _) hn
    have h2 := TreeN.le_trans (TreeN.le_maxN_left _ _) hm
    apply via p _ (R q n (L x))
    · rw [p3g_sqdist_symm]
      apply TreeR.le_trans (hg.2 _)
      rw [← omegaHaarCompletion_pair_self,hL,omegaHaarCompletion_pair_self]
      exact hd n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)
    · apply via p _ (L (R q m x))
      · exact hi q hq n m (TreeN.le_trans (TreeN.le_maxN_left _ _) h1)
            (TreeN.le_trans (TreeN.le_maxN_left _ _) h2)
      · rw [MarkDynamics.distance p L hL]
        exact TreeR.le_trans (hf.2 x) (ha m (TreeN.le_trans (TreeN.le_maxN_right _ _) h2))

theorem diagonal (ht : (𝟙+r)*t=𝟙) {x : V p} (hx : J x) (k : TreeN) :
    ∃ j, ∀ q : C, r173RotationUnit q → ∀ n m, TreeN.PathLE j n → TreeN.PathLE j m →
        ∀ g h, Target p c b t weak q n n g → Target p c b t weak q m m h →
        Q p (applyTo p g x) (applyTo p h x) ≤ tol k ∧
        Q p (applyTo p g (F x)) (F (applyTo p h x)) ≤ tol k ∧
        Q p (applyTo p g (G x)) (G (applyTo p h x)) ≤ tol k := by
    obtain ⟨i,hi⟩ := refine_transport p c b t weak x id (fun _ _ => rfl)
        (StrongTurns.uniform_cauchy p c b t weak ht hx) k
    obtain ⟨a,ha⟩ := refine_transport p c b t weak x F (MemoryLaw.pair p c b t ht weak)
        (StrongTurns.uniform_commute p c b t weak ht F (MemoryLaw.pair p c b t ht weak)
            (forward p c b t weak ht) hx) k
    obtain ⟨d,hd⟩ := refine_transport p c b t weak x G (backward_pair p c b t weak ht)
        (StrongTurns.uniform_commute p c b t weak ht G (backward_pair p c b t weak ht)
            (backward p c b t weak ht) hx) k
    refine ⟨TreeN.maxN (TreeN.maxN i a) d,fun q hq n m hn hm g f hg hf => ?_⟩
    have h1 := TreeN.le_trans (TreeN.le_maxN_left _ _) hn
    have h2 := TreeN.le_trans (TreeN.le_maxN_left _ _) hm
    exact ⟨hi q hq n m (TreeN.le_trans (TreeN.le_maxN_left _ _) h1)
            (TreeN.le_trans (TreeN.le_maxN_left _ _) h2) g f hg hf,
        ha q hq n m (TreeN.le_trans (TreeN.le_maxN_right _ _) h1)
            (TreeN.le_trans (TreeN.le_maxN_right _ _) h2) g f hg hf,
        hd q hq n m (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)
            (TreeN.le_trans (TreeN.le_maxN_right _ _) hm) g f hg hf⟩

end CNNA.CoherentTurns
