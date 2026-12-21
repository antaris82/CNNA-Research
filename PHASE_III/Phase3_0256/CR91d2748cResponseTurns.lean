import Phase3_0256.CR91d2748cIsometricTurns
import Phase3_0253.CR5901637bAncestorLink
import Phase3_0256.CR91d2748cTurnPackets
import Phase3_0256.CR91d2748cPortSpan

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.MarkCoupling CNNA.FiniteTurns CNNA.AncestorSynthesis
open CNNA.PairedRadiation CNNA.LoopCharacters CNNA.PhasePackets
open CNNA.OrbitShift CNNA.PortHolonomy

namespace CNNA.ResponseTurns

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "bar" => r173RotationInv
local notation "E" => r181ResponseEval
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N)

theorem sub {u x y : V p} (hx : linked p u x) (hy : linked p u y) :
    linked p u (D p x y) := by
    have e : D p x y = A p x (S p (-𝟙) y) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    rw [e]
    exact link_add p hx (link_scale p _ hy)

theorem dyad_rank {u x y : V p} (hu : B p u u = 𝟙)
    (hx : linked p u x) (hy : linked p u y) :
    ∃ T : R181ResponseExpr, ∀ z, E p T z = rank p x y z := by
    obtain ⟨T,hT⟩ := dyad p hu hy hx
    refine ⟨T,fun z => ?_⟩
    rw [hT,p3jrDyad,rank,omegaHaarCompletion_pair_comm]

theorem ambient {u x y : V p} (hu : B p u u = 𝟙) (hx : linked p u x)
    (hy : linked p u y) (q : C) :
    ∃ T : R181ResponseExpr, ∀ z, E p T z = r174AmbientRotation p x y q z := by
    have hv : linked p u (colA p x y q) :=
        sub p (link_add p (link_scale p _ hx) (link_scale p _ hy)) hx
    have hw : linked p u (colB p x y q) :=
        sub p (link_add p (link_scale p _ hx) (link_scale p _ hy)) hy
    obtain ⟨L,hL⟩ := dyad_rank p hu hx hv
    obtain ⟨J,hJ⟩ := dyad_rank p hu hy hw
    refine ⟨.sum .unit (.sum L J),fun z => ?_⟩
    change A p z (A p (E p L z) (E p J z)) = _
    rw [hL,hJ,MarkCoupling.update]

variable (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "R" => turn p c b t weak
local notation "T" => translate p c b t weak
local notation "U" => cl104U p c.g.first c.k
local notation "F" => step p c b t weak

theorem finite (links : ∀ i j w, linked p U (T i j w)) (q : C) (j m : TreeN) :
    ∃ L : R181ResponseExpr, ∀ x, E p L x = sweep p c b t weak q j m x := by
    induction m with
    | nil => exact ⟨.unit,fun _ => rfl⟩
    | cons hd m ih =>
      obtain ⟨L,hL⟩ := ih
      obtain ⟨J,hJ⟩ := ambient p (cl104_gUU p c.g.first c.k)
        (links m j (𝟙,𝟘)) (links m j (𝟘,𝟙)) q
      refine ⟨.product J L,fun x => ?_⟩
      change E p J (E p L x) = _
      rw [hL,hJ]
      rfl

theorem adjoint (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q)
    (n : TreeN) (L : R181ResponseExpr) (h : ∀ x, E p L x = R q n x) (x : V p) :
    E p (r181ResponseStar L) x = R (bar q) n x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    have e := FiniteTurns.inverse p c b t weak ht (bar q) (r173Rotation_inv_unit q hq) n x
    have f : bar (bar q)=q := by
        simp only [r173RotationInv,neg_neg]
    rw [f] at e
    rw [← r181ResponseStar_pair p L z x,h,← FiniteTurns.pair p c b t weak ht q hq n z
        (R (bar q) n x),e]

theorem exact_window (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q) (n : TreeN) :
    ∃ L : R181ResponseExpr, (∀ x, E p L x = R q n x) ∧
        (∀ x, E p (r181ResponseStar L) x = R (bar q) n x) ∧
        (∀ x, E p (r181ResponseStar L) (E p L x) = x) ∧
        (∀ x y, B p (E p L x) (E p L y) = B p x y) := by
    obtain ⟨L,hL⟩ := finite p c b t weak (PortSpan.linked_translate p c b t weak) q n (s (n+n))
    have h : ∀ x, E p L x = R q n x := hL
    have hh := adjoint p c b t weak ht q hq n L h
    refine ⟨L,h,hh,fun x => ?_,fun x y => ?_⟩
    · rw [hh,h,FiniteTurns.inverse p c b t weak ht q hq]
    · rw [h,h,FiniteTurns.pair p c b t weak ht q hq]

def action (L : R181ResponseExpr) (x : Space p) : Space p := (E p L x.1,E p L x.2)
local notation "X" => fun z d n => packet p c z (circular d) o (s n)

def ActsOn (L : R181ResponseExpr) (q : C) (n : TreeN) :=
    (∀ x y, B p (E p L x) (E p L y) = B p x y) ∧
    (∀ i j, TreeN.PathLE i n → TreeN.PathLE j n → ∀ w, E p L (T i j w) = T i j (P q w)) ∧
    ∀ z d, let x := (X) z d n
           action p L x = mulC p (orient d q) x ∧ action p L (F x) = F (action p L x)

theorem acts_on (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q) (n : TreeN)
    (L : R181ResponseExpr) (h : ∀ x, E p L x = R q (s n) x) :
    ActsOn p c b t weak L q n := by
    refine ⟨fun x y => ?_,fun i j hi hj w => ?_,fun z d => ?_⟩
    · rw [h,h,FiniteTurns.pair p c b t weak ht q hq]
    · rw [h,FiniteTurns.orbit p c b t weak ht q i j (s n)
            (TreeN.le_trans hi (TreeN.le_succ n)) (TreeN.le_trans hj (TreeN.le_succ n))]
    · have hJ : action p L = TurnPackets.twinTurn p c b t weak q (s n) := by
          funext x
          rw [action,TurnPackets.twinTurn,h,h]
      rw [hJ]
      exact TurnPackets.commute p c b t weak ht q hq z d n

def Realized (q : C) := ∀ n, ∃ L : R181ResponseExpr,
    ActsOn p c b t weak L q n ∧ ActsOn p c b t weak (r181ResponseStar L) (bar q) n ∧
    (∀ x, E p (r181ResponseStar L) (E p L x) = x) ∧
    IsometricTurns.Synth p (E p L)

theorem realized (ht : (𝟙+r)*t=𝟙) (q : C) (hq : r173RotationUnit q) :
    Realized p c b t weak q := by
    intro n
    obtain ⟨L,h,hJ,hi,_⟩ := exact_window p c b t weak ht q hq (s n)
    refine ⟨L,acts_on p c b t weak ht _ hq n L h,
      acts_on p c b t weak ht _ (r173Rotation_inv_unit q hq) n _ hJ,hi,?_⟩
    rw [funext h]
    exact IsometricTurns.realize p c b t weak ht q hq (s n)

theorem marked_pair (ht : (𝟙+r)*t=𝟙) (v : N) (k : TreeN) (m : r173Marking k) :
    ∃ (L J : V p) (H G : R165Endo p) (q u : C)
        (hq : r173RotationUnit q) (hu : r173RotationUnit u),
        r170OrthonormalFrame p L J ∧
        (∀ x, r171FrameMember p L J x ↔ r173MarkingMember p v k m x) ∧
        r173Holonomy p v k m H ∧ r173Holonomy p v k m G ∧
        LoopScreenBridge.Matches p L J H q hq ∧ LoopScreenBridge.Matches p L J G u hu ∧
        (q,u) ≠ (bar q,bar u) ∧
        (∀ f, Transfer p c b t weak L J H f (orient f q) ∧
              Transfer p c b t weak L J G f (orient f u) ∧
              Realized p c b t weak (orient f q) ∧ Realized p c b t weak (orient f u)) := by
    obtain ⟨L,J,H,G,q,u,hq,hu,hf,hm,hh,hg,ha,hb,hx,he,_⟩ :=
        HelicityTest.marked_comparison p c b t weak ht v k m
    exact ⟨L,J,H,G,q,u,hq,hu,hf,hm,hh,hg,ha,hb,he,fun f =>
        ⟨(hx f).1,(hx f).2,realized p c b t weak ht _ (orient_unit f q hq),
                           realized p c b t weak ht _ (orient_unit f u hu)⟩⟩

end CNNA.ResponseTurns
