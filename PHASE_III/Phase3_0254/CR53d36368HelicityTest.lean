import Phase3_0252.CRbb48f6c0LoopScreenBridge
import Phase3_0254.CR53d36368TimeDensity
import Phase3_0254.CR53d36368SingleOrbit
import Phase3_0254.CR53d36368PhasePackets
import Phase3_0254.CR53d36368PortHolonomy
import Phase3_0254.CR53d36368MovingFrame
import Phase3_0254.CR53d36368ContactSupport

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PairedRadiation CNNA.LoopCharacters CNNA.PhasePackets
open CNNA.PortHolonomy CNNA.MovingSupport CNNA.TimeDensity

namespace CNNA.HelicityTest

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "bar" => r173RotationInv
local notation "Z" => omegaHaarCompletion_zero
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "J" => Joint p c b t weak
local notation "T" => Acts p c b t weak

def diag (v w : K) (x : C) : C := (v*x.1,w*x.2)

theorem commutes (v w : K) (q : C) (hq : q.2 ≠ 𝟘) :
    (∀ x, diag v w (P q x) = P q (diag v w x)) ↔ v = w := by
    constructor
    · intro h
      have hh := congrArg Prod.snd (h r173RotationOne)
      simp only [diag,r173RotationMul,r173RotationOne,mul_one,mul_zero,add_zero] at hh
      rw [mul_comm w] at hh
      exact TreeR.mul_left_cancel_of_ne hq hh.symm
    · rintro rfl x
      apply Prod.ext <;> simp only [diag,r173RotationMul,left_distrib,mul_neg]
      all_goals rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,mul_comm v q.1,mul_comm v q.2]

theorem flip_commutes (ht : (𝟙+r)*t=𝟙) (z : C) (hz : r173RotationUnit z) (v w : K)
    (hv : Density p c b t true false z v) (hw : Density p c b t true true z w)
    (q : C) (hq : q.2 ≠ 𝟘) :
    (∀ x, diag v w (P q x) = P q (diag v w x)) ↔ z.1 = 𝟘 :=
    (commutes v w q hq).trans (equal_iff p c b t ht z hz v w hv hw)

theorem straight_commutes (ht : (𝟙+r)*t=𝟙) (z : C) (hz : r173RotationUnit z) (v w : K)
    (hv : Density p c b t false false z v) (hw : Density p c b t false true z w)
    (q : C) (hq : q.2 ≠ 𝟘) :
    ∀ x, diag v w (P q x) = P q (diag v w x) := by
    apply (commutes v w q hq).mpr
    apply unique p c b t ht false false z v w hv
    exact (identify p c b t ht false false z hz w).mpr
      ((identify p c b t ht false true z hz w).mp hw)

theorem joint_packet (ht : (𝟙+r)*t=𝟙) (z : C) (v : Plane) (j n : TreeN) :
    let x := packet p c z v j n
    J x.1 ∧ J x.2 := by
    have putJ (i : TreeN) (w : C) : J (write p c i w) :=
        (SingleOrbit.joint_iff p c b t weak _).mpr (OrbitShift.inside p c b t weak ht i o w)
    induction n generalizing j with
    | nil =>
      have hz : J (Z p) := by
        intro L hL h
        have h₀ := hL.scale 𝟘 _ (h false)
        rw [omegaHaarCompletion_scale_zero] at h₀
        exact h₀
      exact ⟨hz,hz⟩
    | cons d n ih =>
      have e := ih (s j)
      exact ⟨fun L hL h => hL.add _ _ (putJ j _ L hL h) (e.1 L hL h),
             fun L hL h => hL.add _ _ (putJ j _ L hL h) (e.2 L hL h)⟩

def marked (x : OmegaHaarNamedEnergyCompletion p) :=
    ∃ (v : N) (k : TreeN) (m : r173Marking k), r173MarkingMember p v k m x

theorem unmarked (ht : (𝟙+r)*t=𝟙) (x : Space p) (h : J x.1 ∧ J x.2)
    (hx : 𝟘 < mass p x) : ¬ (marked p x.1 ∧ marked p x.2) := by
    rintro ⟨⟨u,i,m,hu⟩,⟨v,j,n,hv⟩⟩
    rw [mass,joint_marked_zero p c b t ht weak _ h.1 u i m hu,
        joint_marked_zero p c b t ht weak _ h.2 v j n hv,
        omegaHaarCompletion_pair_zero_right,add_zero] at hx
    exact TreeR.lt_irrefl _ hx

def lifted (q : C) (x y : Space p) := T q x.1 y.1 ∧ T q x.2 y.2

theorem packet_character (q z : C) (minus : Bool) (j n : TreeN) :
    let x := packet p c z (circular minus) j n
    lifted p c b t weak q x (mulC p (orient minus q) x) := by
    induction n generalizing j with
    | nil =>
      simp only [packet,mulC,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
      exact ⟨.zero,.zero⟩
    | cons d n ih =>
      have eh := handed_phase minus z _ (circular_handed minus) n
      have he : rotate q (phase z (circular minus) n) =
          times (orient minus q) (phase z (circular minus) n) := by
        cases minus
        · exact plus_eigen _ _ eh
        · exact minus_eigen _ _ eh
      dsimp only [packet]
      rw [mulC_plus,mulC_put,← he]
      exact ⟨.add (.mode j o _) (ih (s j)).1,.add (.mode j o _) (ih (s j)).2⟩

def witnesses (z : C) (e : K) (n : TreeN) (minus : Bool) :=
    let x := packet p c z (circular minus) o (s n)
    near p c b t weak z e x ∧ J x.1 ∧ J x.2 ∧ ¬ (marked p x.1 ∧ marked p x.2) ∧
    𝟘 < size (observe p c x o) ∧ (∀ j, handed minus (observe p c x j)) ∧
    ∀ q, lifted p c b t weak q x (mulC p (orient minus q) x)

theorem simultaneous (ht : (𝟙+r)*t=𝟙) (z : C) (hz : r173RotationUnit z) (e : K) (he : 𝟘 < e) :
    ∃ n, ∀ minus, witnesses p c b t weak z e n minus := by
    obtain ⟨n,hn⟩ := both_characters p c b t weak z hz e he
    refine ⟨n,fun minus => ?_⟩
    obtain ⟨ha,hb,hc⟩ := hn minus
    have hj := joint_packet p c b t weak ht z (circular minus) o (s n)
    exact ⟨ha,hj.1,hj.2,unmarked p c b t weak ht _ hj ha.1,hb,hc,
        fun q => packet_character p c b t weak q z minus o (s n)⟩

theorem marked_comparison (ht : (𝟙+r)*t=𝟙) (v : N) (k : TreeN) (m : r173Marking k) :
    ∃ (L D : OmegaHaarNamedEnergyCompletion p) (H G : R165Endo p) (q u : C)
        (hq : r173RotationUnit q) (hu : r173RotationUnit u),
        r170OrthonormalFrame p L D ∧
        (∀ x, r171FrameMember p L D x ↔ r173MarkingMember p v k m x) ∧
        r173Holonomy p v k m H ∧ r173Holonomy p v k m G ∧
        LoopScreenBridge.Matches p L D H q hq ∧ LoopScreenBridge.Matches p L D G u hu ∧
        (∀ f, Transfer p c b t weak L D H f (orient f q) ∧
              Transfer p c b t weak L D G f (orient f u)) ∧
        (q,u) ≠ (bar q,bar u) ∧
        ∀ z, r173RotationUnit z → ∀ e, 𝟘 < e →
            ∃ n, ∀ minus, witnesses p c b t weak z e n minus := by
    obtain ⟨L,D,H,G,q,u,hf,hm,hH,hG,hq,hu,hi,hj,_,_,_,hne⟩ :=
        distinguished_characters p v k m
    exact ⟨L,D,H,G,q,u,hq,hu,hf,hm,hH,hG,
        LoopScreenBridge.implements_match p L D hf H q hq hi,
        LoopScreenBridge.implements_match p L D hf G u hu hj,
        fun f => ⟨PortHolonomy.transfer p c b t weak ht L D H q hq hi f,
                  PortHolonomy.transfer p c b t weak ht L D G u hu hj f⟩,
        hne,simultaneous p c b t weak ht⟩

end CNNA.HelicityTest
