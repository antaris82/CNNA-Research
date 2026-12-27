import CurrentTransport
import PacketCorrelation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.LoopCharacters CNNA.NullScreen
namespace CNNA.AxisCurrent

local notation "N" => OmegaNode TreeN.zero
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "R" => r173RotationNorm
local notation "J" => r173RotationInv
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "O" => ((𝟘,𝟘) : C)
local notation "V" => R175Coordinates
local notation "L" => Quat.hmulS (𝟙 : K)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open CNNA.PhasePackets CNNA.HelicityTest CNNA.PacketCorrelation
open CNNA.PaperFO6Concurrent (Ports)

theorem spin_screen (q : C) (hq : r173RotationUnit q) (x : Plane) :
    move (turn (P q q) (r173Rotation_mul_unit q q hq hq)) ray ray
        (turn_ray _ _) (point (amp x)) = point (amp (diagonal q x)) := by
    rw [turn_point,square_character]

theorem same_orientation (p : N) (c : Ports) (b : TreeN) (t : K) (weak d : Bool)
    (j n : TreeN) (q z : C) (hz : r173RotationUnit z) :
    let x := packet p c z (PhasePackets.circular d) j (s (s n))
    let scale := mass p x + -size (PhasePackets.circular d)
    (∀ u : C, covar p x (step p c b t weak x) = weight scale u ↔ u = z) ∧
        lifted p c b t weak (P q q) x (mulC p (PortHolonomy.orient d (P q q)) x) := by
    exact ⟨fun u => PacketCorrelation.decode p c b t weak z hz _ (circular_pos d) j n u,
        packet_character p c b t weak _ z d j _⟩

theorem central_witness (p : N) (b : TreeN) (c : Child (r248Arity b)) (ρ : R248Word b) :
    let F := p3fFrame4 p b c ρ
    let a : C := (𝟘,𝟙)
    let u := p3ea_writeH p F p3ea_oneH
    (∀ x, p3ebVisibleAct p b (c::ρ) ResponseSpinFixture.A
        (p3ebVisibleAct p b (c::ρ) ResponseSpinFixture.A x) = x) ∧
        p3ea_leftH p F (rotor a) (p3ea_leftH p F (rotor a) u) ≠ u := by
    dsimp only
    constructor
    · intro x
      rw [p3eb_visible_act_mul]
      rfl
    · have h : rotor (𝟘,𝟙) = p3ebHamiltonLift (true,false,false) := by
          unfold rotor encode
          rw [neg_zero]
          rfl
      rw [h,p3ea_leftH_mul,← p3eb_hamilton_lift_mul]
      have k := p3ed_left_distinguishes_center p b c ρ
      have e : p3ea_leftH p (p3fFrame4 p b c ρ) (p3ebHamiltonLift ResponseSpinFixture.one)
          (p3ea_writeH p (p3fFrame4 p b c ρ) p3ea_oneH) =
          p3ea_writeH p (p3fFrame4 p b c ρ) p3ea_oneH := by
          rw [p3ea_leftH,p3ea_read_writeH,p3ea_oneH,Quat.hmulS_one_right]
          rfl
      rw [e] at k
      exact k

theorem real_split (x : C) :
    let y := current (realPair x)
    y.y1+y.y2 = RelativeClock.ahead x ∧ y.y1+ -y.y2 = RelativeClock.behind x ∧
        y.y3 = ModeClock.compareRate x ∧ y.y4 = 𝟘 := by
    have e := components [x]
    change Cliff.addV4 (current (realPair x)) ⟨𝟘,𝟘,𝟘,𝟘⟩ = _ at e
    simp only [Cliff.addV4,ModeClock.total,add_zero] at e
    change current (realPair x) = ⟨R x,ModeClock.current x,ModeClock.compareRate x,𝟘⟩ at e
    dsimp only
    rw [e]
    exact ⟨(RelativeClock.readings x).1.symm,(RelativeClock.readings x).2.symm,rfl,rfl⟩

theorem null_clock_lift (x : C) (ht : 𝟘 < ModeClock.compareRate x) :
    ∃ g : ResponseCone.Boost,
        (frame g).run ray = Cliff.smulV4 g.u ray ∧
        (frame g).run opposite = Cliff.smulV4 g.v opposite ∧
        g.u*ModeClock.compareRate x = RelativeClock.ahead x ∧
        g.v*ModeClock.compareRate x = RelativeClock.behind x ∧
        ∀ y, current (squeeze g y) = (frame g).run (current y) := by
    obtain ⟨g,hl,hr⟩ := RelativeClock.native_boost x ht
    exact ⟨g,(ray_factors g).1,(ray_factors g).2,hl,hr,squeeze_action g⟩

end CNNA.AxisCurrent
