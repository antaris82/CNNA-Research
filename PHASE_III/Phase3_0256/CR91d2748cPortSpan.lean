import Phase3_0253.CR5901637bAncestorLink
import Phase3_0254.CR53d36368OrbitShift

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.AncestorSynthesis
open CNNA.MemoryGeometry

namespace CNNA.PortSpan

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "L" => ffLateralLimit
local notation "C" => r173RotationCoord
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

inductive Span (p v : N) (d : TreeN) : V p → Prop where
    | atom (e : Child (r248Arity d)) (n : TreeN) :
        Span p v d (ffBufferMode p v d (ffBufferWord d e n))
    | add {x y : V p} : Span p v d x → Span p v d y → Span p v d (A p x y)
    | scale (a : K) {x : V p} : Span p v d x → Span p v d (S p a x)

variable (p : N)

theorem reflect {v : N} {d : TreeN} {x y : V p} (a : K) (hx : Span p v d x)
    (hy : Span p v d y) : Span p v d (ffOutletRankReflection p a x y) := by
    have hh : ffOutletRankReflection p a x y = A p y (S p (-(a*B p x y)) x) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [ffOutletRankReflection,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,neg_mul]
    rw [hh]
    exact .add hy (.scale _ hx)

theorem cell {v : N} {d : TreeN} (e f : Child (r248Arity d)) (i j : TreeN)
    (a b : K) {x : V p} (hx : Span p v d x) :
    Span p v d (ffFoilCellReflect p v d e f i j a b x) :=
    reflect p _ (.add (.scale a (.atom e i)) (.scale b (.atom f j))) hx

section Transport

variable (f : FFLateralSite)
local notation "P" => Span p f.node f.arity

theorem on_out (r : Bool) (n : TreeN) : P (L p f r (ffLateralOut p f n)) := by
    cases r with
    | false =>
        rw [(ff_lateral_limit_arrows p f n).2.1]
        exact .atom f.out (s n)
    | true =>
        cases n with
        | nil =>
            change P (L p f true (ffLateralOut p f o))
            rw [(ff_lateral_limit_arrows p f o).2.2.2.1]
            exact .atom f.inlet o
        | cons h n =>
            cases h
            change P (L p f true (ffLateralOut p f (s n)))
            rw [(ff_lateral_limit_arrows p f n).2.2.2.2.1]
            exact .atom f.out n

theorem on_in (r : Bool) (n : TreeN) : P (L p f r (ffLateralIn p f n)) := by
    cases r with
    | true =>
        rw [(ff_lateral_limit_arrows p f n).2.2.2.2.2]
        exact .atom f.inlet (s n)
    | false =>
        cases n with
        | nil =>
            change P (L p f false (ffLateralIn p f o))
            rw [(ff_lateral_limit_arrows p f o).1]
            exact .atom f.out o
        | cons h n =>
            cases h
            change P (L p f false (ffLateralIn p f (s n)))
            rw [(ff_lateral_limit_arrows p f n).2.2.1]
            exact .atom f.inlet n

theorem lateral (r : Bool) {x : V p} (hx : P x) : P (L p f r x) := by
    induction hx with
    | atom e n =>
        rcases Decidable.em (e.idx = f.out.idx) with ho|ho
        · rw [Child.ext ho]
          exact on_out p f r n
        rcases Decidable.em (e.idx = f.inlet.idx) with hi|hi
        · rw [Child.ext hi]
          exact on_in p f r n
        have h := ff_lateral_other_cut_fixed p f r e ho hi (mode p f e n)
        have he : omegaHaarCompletion_reminimize p (ffBufferRead f.node f.arity e)
            (mode p f e n) = mode p f e n := ff_buffer_read_same p f.node f.arity e n
        rw [he] at h
        change P (L p f r (mode p f e n))
        rw [h]
        exact .atom e n
    | add _ _ h₁ h₂ =>
        rw [ff_lateral_limit_add]
        exact .add h₁ h₂
    | scale a _ h =>
        rw [ff_lateral_limit_scale]
        exact .scale a h

theorem outlet (k : Child (r248Arity f.arity)) (b : TreeN) {x : V p} (hx : P x) :
    P (ewBridgeOutletStep p f k b x) :=
    lateral p f false (cell p k f.out o o _ _ (cell p k f.out o o 𝟘 𝟙 hx))

theorem outlet_back (k : Child (r248Arity f.arity)) (b : TreeN) {x : V p} (hx : P x) :
    P (ewBridgeOutletInv p f k b x) :=
    cell p k f.out o o 𝟘 𝟙 (cell p k f.out o o _ _ (lateral p f true hx))

end Transport

variable (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "g" => c.g.first
local notation "P" => Span p c.g.first.node c.g.first.arity
local notation "U" => cl104U p g c.k

theorem bank {x : V p} (hx : P x) : linked p U x := by
    induction hx with
    | atom e n => exact AncestorLink.bank_link p c e n
    | add _ _ h₁ h₂ => exact link_add p h₁ h₂
    | scale a _ h => exact link_scale p a h

theorem open_port (i : TreeN) (w : C) : P (write p c i w) :=
    .add (.scale w.1 (.atom c.g.first.out (s i))) (.scale w.2 (.atom c.g.secondOut (s i)))

theorem leaking {x : V p} (hx : P x) : P (leak p c b x) :=
    reflect p 𝟙 (.add (.scale _ (.atom c.k (s o)))
      (.add (.scale _ (.atom c.g.first.out (s o))) (.scale _ (.atom c.g.secondOut (s o))))) hx

theorem select {x : V p} (hx : P x) : P (MemoryLaw.select p c b t weak x) := by
    cases weak
    · exact hx
    · exact reflect p t (.add (.scale _ (.atom c.k o)) (.scale _ (.atom c.k (s o)))) hx

theorem forward {x : V p} (hx : P x) : P (MemoryLaw.drive p c b t weak x) :=
    select p c b t weak (leaking p c b (outlet p c.g.second c.k b (outlet p g c.k b hx)))

theorem backward {x : V p} (hx : P x) : P (MemoryLaw.inverse p c b t weak x) :=
    outlet_back p g c.k b (outlet_back p c.g.second c.k b (leaking p c b (select p c b t weak hx)))

theorem translate (i j : TreeN) (w : C) : P (OrbitShift.translate p c b t weak i j w) := by
    induction j with
    | nil => exact open_port p c i w
    | cons h j ih =>
        cases h
        exact backward p c b t weak ih

theorem linked_translate (i j : TreeN) (w : C) :
    linked p U (OrbitShift.translate p c b t weak i j w) :=
    bank p c (translate p c b t weak i j w)

end CNNA.PortSpan
