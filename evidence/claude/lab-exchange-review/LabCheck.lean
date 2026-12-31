import Lab
import Phase3_0175.GenesisExteriorOutlet
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open Energy
namespace CNNA.LabCheck
open CNNA.AutoPhase CNNA.Lab
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i2" => s (s o)
local notation "k" => s (s (s (s i2)))
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "W" => ffDRPProtectedRound
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "T" => ffDRPTrain
local notation "Ref" => omegaHaarCompletion_reflection
variable (p : N)

/-- Reflection about any region disjoint from the input channel is minus the identity there. -/
theorem anyDisjointCut (q : OmegaHaarAnchorIndex) (h : R251EdgeDisjoint q feed) (x : H p)
    (hx : P p feed x = x) : Ref p q x = S p (-𝟙) x := by
  have z : P p q x = Z p := by
    rw [← hx]
    exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ h
  unfold omegaHaarCompletion_reflection
  rw [z,omegaHaarCompletion_scale_zeroVector]
  apply omegaHaarCompletion_pair_ext p
  intro v
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,zero_add,
    omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

/-- A product of two such reflections leaves the input channel unchanged. -/
theorem twoReflections (q r : OmegaHaarAnchorIndex) (hq : R251EdgeDisjoint q feed)
    (hr : R251EdgeDisjoint r feed) (x : H p) (hx : P p feed x = x) :
    Ref p r (Ref p q x) = x := by
  have hy : P p feed (S p (-𝟙) x) = S p (-𝟙) x := by
    rw [omegaHaarCompletion_reminimize_scale,hx]
  rw [anyDisjointCut p q hq x hx,anyDisjointCut p r hr _ hy]
  apply omegaHaarCompletion_pair_ext p
  intro v
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    neg_mul,one_mul,neg_mul,one_mul,neg_neg]

/-- One step without sign change, for an arbitrary remaining input. -/
theorem plainStep (x t y z m : R) (xs : List R) (v : R × R) (old : List (R × R))
    (fs ys : List R) :
    dynamics p feed (frame p x m (y::z::xs) v old (code t fs) ys) =
    frame p z (leftOver x t y) xs (produced x t y) (v::old) fs (code m ys) := by
  let r := body p x (y::z::xs) (bank v) old
  have h : bare p r := bodyBare p _ _ _ _
  obtain ⟨f,d,a⟩ := unpack p _ (cellQuiet p r h m) (code t fs) ys
  unfold dynamics frame
  dsimp only [r] at f d a ⊢
  rw [a,f,d,mouthExact,residueExact p _ (bodyBare p _ _ _ _),
    (exchange p _ (bodyBare p _ _ _ _).2 m t).2,takeSeven,unchanged,putSeven,advance]
  rfl

def alternating (t : R) : Nat → List R
  | 0 => []
  | n+1 => code t (alternating (-t) n)

def runPlain : Nat → H p → H p
  | 0, w => w
  | n+1, w => runPlain n (dynamics p feed w)

/-- Uniform input with a sign-changing step and alternating input with a constant step
give the same cell, records, visible input and output channel after every step. -/
theorem sameHistory (n r : Nat) (m t : R) (v : R × R) (old : List (R × R)) (ys : List R) :
    ∃ (x' m' t' : R) (xs' : List R) (v' : R × R) (old' : List (R × R)) (ys' : List R),
      run p n (frame p (port (n+r)) m (pulses (n+r)) v old (uniform t (n+r)) ys) =
        frame p x' m' xs' v' old' (uniform t' r) ys' ∧
      runPlain p n (frame p (port (n+r)) m (pulses (n+r)) v old (alternating t (n+r)) ys) =
        frame p x' m' xs' v' old' (alternating t' r) ys' := by
  induction n generalizing m t v old ys with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨_,_,_,_,_,_,_,rfl,rfl⟩
  | succ n ih =>
    rw [Nat.succ_add]
    dsimp only [pulses,port]
    rw [run,runPlain,tick,alternating,plainStep]
    exact ih _ _ _ _ _
/-- Seven input modes of amplitude 1/8. They carry the norm of the internal vector. -/
def packetIn : H p := T p rail o (code 𝟙 [])

theorem packetScale (t : R) : T p rail o (code t []) = S p t (packetIn p) := by
  apply omegaHaarCompletion_pair_ext p
  intro v
  unfold packetIn
  simp only [code,Lab.seven,ffDRPTrain,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_zero_right,add_zero,mul_one,left_distrib]
  simp only [mul_comm eighth t,mul_assoc]

theorem norms : B p (packetIn p) (packetIn p) = B p (V p) (V p) := by
  rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
  have h := trainCost p o 𝟙 []
  have z : E p (T p rail o []) = 𝟘 := by
    rw [← omegaHaarCompletion_pair_self,ffDRPTrain,omegaHaarCompletion_pair_zero_right]
  rw [z,add_zero,weight,one_mul,one_mul] at h
  exact h

theorem apart : B p (packetIn p) (V p) = 𝟘 := by
  have q := wideQuiet p _ (internal p).1
  unfold packetIn
  rw [← feedFixed p o (code 𝟙 []),omegaHaarCompletion_reminimize_selfAdjoint,q.2.1,
    omegaHaarCompletion_pair_zero_right]

def gain : R := ofQ (inv normQ)
def difference : H p := D p (V p) (packetIn p)
/-- One rank-one reflection on the whole space. -/
def swap (x : H p) : H p := ffOutletRankReflection p gain (difference p) x

theorem unitGain : gain * B p (V p) (V p) = 𝟙 := by
  rw [unitV,gain,← ofQ_mul,mul_comm,mul_inv_cancel normQ normNe,ofQ_one]

theorem swapNorm : gain * B p (difference p) (difference p) = 𝟙+𝟙 :=
  ff_outlet_matched_reflection p gain (V p) (packetIn p) (unitGain p) (norms p) (apart p)

theorem swapIsometry (x y : H p) : B p (swap p x) (swap p y) = B p x y :=
  ff_outlet_rank_pair p gain (difference p) x y (swapNorm p)

theorem swapInternal : swap p (V p) = packetIn p :=
  ff_outlet_matched_swap p gain (V p) (packetIn p) (unitGain p) (apart p)

theorem swapPacket : swap p (packetIn p) = V p := by
  rw [← swapInternal]
  exact ff_outlet_rank_involutive p gain (difference p) (V p) (swapNorm p)

/-- The global reflection exchanges the two amplitudes and leaves the orthogonal rest unchanged. -/
theorem swapAmplitudes (m t : R) (x : H p) (h1 : B p (V p) x = 𝟘) (h2 : B p (packetIn p) x = 𝟘) :
    swap p (A p x (A p (S p m (V p)) (S p t (packetIn p)))) =
      A p x (A p (S p m (packetIn p)) (S p t (V p))) := by
  have hx : swap p x = x := by
    apply ff_outlet_rank_pass
    unfold difference
    rw [omegaHaarCompletion_pair_difference_left,h1,h2,neg_zero,add_zero]
  have a (u v : H p) : swap p (A p u v) = A p (swap p u) (swap p v) :=
    ff_outlet_rank_add p gain (difference p) u v
  have b (c : R) (u : H p) : swap p (S p c u) = S p c (swap p u) :=
    ff_outlet_rank_scale p gain c (difference p) u
  rw [a,a,b,b,hx,swapInternal,swapPacket]

/-- The reflection with the opposite overall sign acts only on its own region. -/
theorem localForm (q : OmegaHaarAnchorIndex) (h : R251EdgeDisjoint q feed) (x : H p)
    (hx : P p feed x = x) : S p (-𝟙) (Ref p q x) = x := by
  rw [anyDisjointCut p q h x hx]
  apply omegaHaarCompletion_pair_ext p
  intro v
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    neg_mul,one_mul,neg_mul,one_mul,neg_neg]

/-- Both descriptions agree on the registers, the output channel and the apparatus. -/
theorem sameReadings (n r : Nat) (m t : R) (v : R × R) (old : List (R × R)) (ys : List R) :
    let x := run p n (frame p (port (n+r)) m (pulses (n+r)) v old (uniform t (n+r)) ys)
    let y := runPlain p n (frame p (port (n+r)) m (pulses (n+r)) v old (alternating t (n+r)) ys)
    (∀ b, P p (ffDRPRegisterCut site b) x = P p (ffDRPRegisterCut site b) y) ∧
    P p drain x = P p drain y ∧ active p x = active p y := by
  obtain ⟨x',m',t',xs',v',old',ys',hx,hy⟩ := sameHistory p n r m t v old ys
  dsimp only
  rw [hx,hy]
  have a := unpack p _ (cellQuiet p _ (bodyBare p x' xs' (bank v') old') m') (uniform t' r) ys'
  have b := unpack p _ (cellQuiet p _ (bodyBare p x' xs' (bank v') old') m') (alternating t' r) ys'
  exact ⟨fun c => (recordProjection p x' m' xs' v' old' _ ys' c).trans
      (recordProjection p x' m' xs' v' old' _ ys' c).symm,
    a.2.1.trans b.2.1.symm,a.2.2.trans b.2.2.symm⟩

end CNNA.LabCheck
