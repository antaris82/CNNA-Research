import Phase3_0266.ContactOrientation
import Phase3_0266.RobustPairBudget

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27
open CNNA.SixArm (Site)
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit)
open CNNA.OmegaCellTreeN (quarter)
open CNNA.LoadedContact (pilot)

namespace CNNA.IntrinsicContact

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "L" => mode p c.g.first c.l
local notation "J" => ffLateralOut p c.g.second o
local notation "K" => cl104U p c.g.first c.k
local notation "I" => slot p c.toPorts
local notation "H" => ClosedReturn.bank p c.toPorts
local notation "C" => Radiative.contact p c
local notation "R" => r174AmbientRotation p (L o) K

theorem prepared_difference (q : V p) (r u t : F) :
    D p (prepared p c q r u t) (prepared p c q r u (-t)) = S p (t+t) J := by
    apply omegaHaarCompletion_pair_ext p
    intro v
    simp only [prepared,Radiative.arrived,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
    let X := PE.var o
    let Y := PE.var (s o)
    let Z := PE.var (s (s o))
    let W := PE.var (s (s (s o)))
    exact fast_sound (lookup [B p v (LoadedContact.loaded p c r u),t,B p v J,B p v q])
       (show fastCheck ((X+Y*Z+W)+ -(X+(-Y)*Z+W)) ((Y+Y)*Z) = true from by decide +kernel)

private theorem expansion (x : V p) (r v : F) (hr : B p (L o) x = r) (hb : H x = 𝟘)
    (q : r173RotationCoord) (hq : r173RotationMul q (r,𝟘) = (𝟘,v)) :
    R q x = A p (D p x (S p r (L o))) (S p v K) := by
    have hl := (omegaHaarCompletion_pair_comm p x (L o)).trans hr
    have hk : B p x K = 𝟘 := (omegaHaarCompletion_pair_comm p x K).trans hb
    have h₁ := congrArg Prod.fst hq
    have h₂ := congrArg Prod.snd hq
    change q.1*r + -(q.2*𝟘) = 𝟘 at h₁
    change q.2*r+q.1*𝟘 = v at h₂
    unfold r174AmbientRotation r174PlaneComplement r174PlaneProjection r173RotationAction
    rw [hl,hk]
    dsimp only
    rw [h₁,h₂]
    unfold r169Frame
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,
      omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem contact_expansions (q : V p) (hq : Exterior p c q) (r u t : F) (ht : u*t = 𝟙) :
    let x := prepared p c q r u t
    let y := prepared p c q r u (-t)
    C x = A p (D p x (S p r (L o))) (S p r K) ∧
    C y = A p (D p y (S p r (L o))) (S p (-r) K) := by
    obtain ⟨hl,hp,hi,hb⟩ := prepared_reads p c q hq r u t
    obtain ⟨hl',hp',hi',hb'⟩ := prepared_reads p c q hq r u (-t)
    obtain ⟨ha,hb'',_,_⟩ := signed_read p c q hq r u t ht
    have read₁ := Radiative.read p c (prepared p c q r u t)
    have read₂ := Radiative.read p c (prepared p c q r u (-t))
    rw [ha,hl,hb] at read₁
    rw [hb'',hl',hb'] at read₂
    dsimp only
    exact ⟨expansion p c _ r r hl hb _ read₁.symm,expansion p c _ r (-r) hl' hb' _ read₂.symm⟩

theorem contact_difference (q : V p) (hq : Exterior p c q) (r u t : F) (ht : u*t = 𝟙) :
    D p (C (prepared p c q r u t)) (C (prepared p c q r u (-t))) =
        A p (S p (t+t) J) (S p (r+r) K) := by
    obtain ⟨he,hf⟩ := contact_expansions p c q hq r u t ht
    rw [he,hf]
    apply omegaHaarCompletion_pair_ext p
    intro v
    have h := congrArg (B p v) (prepared_difference p c q r u t)
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right] at h
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right]
    let X := PE.var o
    let Y := PE.var (s o)
    let Z := PE.var (s (s o))
    let W := PE.var (s (s (s o)))
    let U := PE.var (s (s (s (s o))))
    have hh := fast_sound
      (lookup [B p v (prepared p c q r u t), B p v (prepared p c q r u (-t)),r,B p v (L o),B p v K])
      (show fastCheck ((X+ -(Z*W)+Z*U) + -(Y+ -(Z*W)+(-Z)*U))
        ((X+ -Y)+(Z+Z)*U) = true from by decide +kernel)
    change B p v (prepared p c q r u t) + -(r * B p v (L o)) + r * B p v K +
      -(B p v (prepared p c q r u (-t)) + -(r * B p v (L o)) + (-r) * B p v K) =
      (B p v (prepared p c q r u t) + - B p v (prepared p c q r u (-t))) + (r+r)*B p v K at hh
    rw [h] at hh
    exact hh

theorem signed_distances (q : V p) (hq : Exterior p c q) (r u t : F) (ht : u*t = 𝟙) :
    let x := prepared p c q r u t
    let y := prepared p c q r u (-t)
    E p (D p x y) = (t+t)*(t+t) ∧
    E p (D p (C x) (C y)) = (t+t)*(t+t)+(r+r)*(r+r) := by
    dsimp only
    rw [prepared_difference,contact_difference p c q hq r u t ht]
    have hj : B p J J = 𝟙 := cl104_gVV p c.g.second o
    have hk : B p K K = 𝟙 := cl104_gUU p c.g.first c.k
    have ho : B p K J = 𝟘 := cl104_gUV p c.g.second c.k c.lo o
    constructor
    · rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_scale_left,
          omegaHaarCompletion_pair_scale_right,hj,mul_one]
    · change E p (r169Frame p J K (t+t) (r+r)) = _
      rw [← omegaHaarCompletion_pair_self,r169Frame_pair p J K 𝟙 𝟙 hj hk ho,one_mul,one_mul]

theorem selected_common_impossible (q : V p) (hq : Exterior p c q) (r u t : F) (ht : u*t = 𝟙)
    (hr : 𝟘 < (r+r)*(r+r)) (U : V p → V p) (hu : ∀ a b, B p (U a) (U b) = B p a b) :
    ¬ (U (prepared p c q r u t) = C (prepared p c q r u t) ∧
       U (prepared p c q r u (-t)) = C (prepared p c q r u (-t))) := by
    intro he
    obtain ⟨ha,hb⟩ := signed_distances p c q hq r u t ht
    have h := IsometricLimit.distance p U hu (prepared p c q r u t) (prepared p c q r u (-t))
    rw [he.1,he.2,ha,hb] at h
    have hh := TreeR.add_lt_add_right ((t+t)*(t+t)) hr
    rw [zero_add,add_comm ((r+r)*(r+r)) ((t+t)*(t+t)),h] at hh
    exact TreeR.lt_irrefl _ hh

theorem unsigned_selector_impossible (q : V p) (hq : Exterior p c q) (r u t : F) (ht : u*t = 𝟙)
    (hr : 𝟘 < (r+r)*(r+r)) (f : (F × F × F × F) → V p → V p)
    (hf : ∀ z a b, B p (f z a) (f z b) = B p a b) :
    ¬ (∀ v, f (unsigned p c (prepared p c q r u v)) (prepared p c q r u v) = C (prepared p c q r u v)) := by
    intro h
    have hp := h t
    have hn := h (-t)
    rw [← unsigned_same p c q hq r u t] at hn
    exact selected_common_impossible p c q hq r u t ht hr _ (hf _) ⟨hp,hn⟩

end CNNA.IntrinsicContact
