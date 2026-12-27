import Phase3_0266.SectorExecution
import Phase3_0191.GenesisFoilCellMixing

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.ClosedReturn
open CNNA.SixArm (Site)
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit denominator recip recip_spec)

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
local notation "two" => (𝟙+𝟙 : F)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "L" => mode p c.g.first c.l
local notation "P" => L (s (s o))
local notation "J" => ffLateralOut p c.g.second o
local notation "K" => cl104U p c.g.first c.k
local notation "I" => slot p c.toPorts
local notation "H" => ClosedReturn.bank p c.toPorts
local notation "C" => Radiative.contact p c
local notation "R" => r174AmbientRotation p (L o) K
local notation "Q" => ffOutletRankReflection p

def rankNormal (v : F) : V p :=
    ffFoilCellMixNormal p c.g.first.node c.g.first.arity c.l c.k o o 𝟙 v

def gatePlus : V p := ffFoilCellMixNormal p c.g.first.node c.g.first.arity c.l c.g.secondOut (s (s o)) o 𝟙 𝟙

def gateMinus : V p := ffFoilCellMixNormal p c.g.first.node c.g.first.arity c.l c.g.secondOut (s (s o)) o 𝟙 (-𝟙)

theorem actual_plus : gatePlus p c = plusProbe p c := by
    change A p (S p 𝟙 P) (S p 𝟙 J) = A p P J
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_one]

theorem actual_minus : gateMinus p c = minusProbe p c := by
    change A p (S p 𝟙 P) (S p (-𝟙) J) = D p P J
    apply omegaHaarCompletion_pair_ext p
    intro v
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,one_mul,neg_mul,one_mul]

theorem actual_contrast (x : V p) :
    B p (gatePlus p c) x * B p (gatePlus p c) x +
      -(B p (gateMinus p c) x * B p (gateMinus p c) x) = (two*two)*LoadedContact.control p c x := by
    rw [actual_plus,actual_minus]
    exact mixed_control p c x

theorem rank_normal_pair (v : F) (x : V p) : B p (rankNormal p c v) x = B p (L o) x+v*B p K x := by
    change B p (A p (S p 𝟙 (L o)) (S p v K)) x = _
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,one_mul]

theorem rank_normal_norm (v : F) : B p (rankNormal p c v) (rankNormal p c v) = denominator v := by
    unfold rankNormal
    rw [ff_foil_cell_mix_normal_pair p c.g.first.node c.g.first.arity c.l c.k
      (fun h => c.sep (congrArg Child.idx h.symm)),one_mul]
    rfl

def rankWord (v : F) (x : V p) := Q (two*recip v) (rankNormal p c v) (Q two (L o) x)

theorem rank_word_common (v : F) : Common p (rankWord p c v) := by
    intro x y
    unfold rankWord
    rw [ff_outlet_rank_pair p (two*recip v) (rankNormal p c v) _ _ ?_,
      ff_outlet_rank_pair p two (L o) x y ?_]
    · rw [CNNA.LoadedContact.same,mul_one]
    · rw [rank_normal_norm,mul_assoc,mul_comm (recip v),recip_spec,mul_one]

private theorem polynomial (m a b l k v z : F) (hz : (𝟙+v*v)*z = 𝟙) :
    (m + -((two*a)*l)) + -(((two*z)*(-a+v*b))*(l+v*k)) =
      m + -(a*l+b*k) + (((𝟙+ -(v*v))*z)*a + -(((v+v)*z)*b))*l +
        (((v+v)*z)*a + ((𝟙+ -(v*v))*z)*b)*k := by
    let M := PE.var o
    let X := PE.var (s o)
    let Y := PE.var (s (s o))
    let PL := PE.var (s (s (s o)))
    let PK := PE.var (s (s (s (s o))))
    let PV := PE.var (s (s (s (s (s o)))))
    let Z := PE.var (s (s (s (s (s (s o))))))
    let T := PE.one+PE.one
    let Fst := (PE.one+ -(PV*PV))*Z
    let Snd := (PV+PV)*Z
    have h := fast_sound (lookup [m,a,b,l,k,v,z]) (show fastCheck
        (M + -((T*X)*PL) + -(((T*Z)*(-X+PV*Y))*(PL+PV*PK)))
        (M + -(X*PL+Y*PK) + (Fst*X + -(Snd*Y))*PL + (Snd*X+Fst*Y)*PK +
        (((PE.one+PV*PV)*Z + -PE.one)*(X*PL+ -(Y*PK)))) = true from by decide +kernel)
    change (m + -((two*a)*l)) + -(((two*z)*(-a+v*b))*(l+v*k)) =
      m + -(a*l+b*k) + (((𝟙+ -(v*v))*z)*a + -(((v+v)*z)*b))*l +
        (((v+v)*z)*a + ((𝟙+ -(v*v))*z)*b)*k +
        (((𝟙+v*v)*z + -𝟙)*(a*l + -(b*k))) at h
    rw [hz,add_neg_cancel,zero_mul,add_zero] at h
    exact h

theorem rank_intertwine (v : F) (x : V p) : rankWord p c v x = R (turn v) x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    let y := Q two (L o) x
    have hL : B p (L o) y = -(B p (L o) x) := by
        unfold y
        apply ff_outlet_rank_flip
        rw [CNNA.LoadedContact.same,mul_one]
    have hK : B p K y = B p K x := by
        unfold y ffOutletRankReflection
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
          Radiative.bank_orth,mul_zero,neg_zero,add_zero]
    have hZ : B p z y = B p z x + -((two*B p (L o) x)*B p z (L o)) := by
        unfold y ffOutletRankReflection
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
    change B p z (Q (two*recip v) (rankNormal p c v) y) = _
    unfold ffOutletRankReflection
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      rank_normal_pair,hL,hK,hZ,omegaHaarCompletion_pair_comm p z (rankNormal p c v),rank_normal_pair,
      omegaHaarCompletion_pair_comm p (L o) z,omegaHaarCompletion_pair_comm p K z]
    unfold r174AmbientRotation r174PlaneComplement r174PlaneProjection r173RotationAction
    dsimp only
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
      r169Frame_pair_right,r169Frame_pair_right,omegaHaarCompletion_pair_comm p x (L o),
      omegaHaarCompletion_pair_comm p x K]
    unfold turn
    dsimp only
    rw [← add_assoc]
    exact polynomial (B p z x) (B p (L o) x) (B p K x) (B p z (L o)) (B p z K) v (recip v) (recip_spec v)

def selectedRankContact (x : V p) := rankWord p c (LoadedContact.control p c x) x

theorem selected_rank_intertwine (x : V p) : selectedRankContact p c x = Radiative.contact p c x :=
    rank_intertwine p c _ x

theorem reverse_rank_intertwine (x : V p) : rankWord p c (-(LoadedContact.control p c x)) x = Radiative.undoContact p c x := by
    rw [rank_intertwine,turn_opposite,Radiative.undoContact]

end CNNA.IntrinsicContact
