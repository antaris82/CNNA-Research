import Phase3_0251.CR270e0dabChannelDuality

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent
namespace CNNA.PairedRadiation

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g
local notation "Y" => ffLateralOut p h
local notation "U" => cl104U p g c.k
local notation "T" => run p c b

def atOut (z : V p) (j : TreeN) : F × F := (B p (X (s j)) z,B p (Y (s j)) z)
def atIn (z : V p) (j : TreeN) : F × F :=
    (B p (ffLateralIn p g j) z,B p (ffLateralIn p h j) z)
def write (j : TreeN) (a : F × F) := A p (S p a.1 (X (s j))) (S p a.2 (Y (s j)))

theorem cross (i j : TreeN) : B p (X i) (Y j) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondOut
        (fun e => c.g.outOut (congrArg Child.idx e)) i j

theorem rev_cross (i j : TreeN) : B p (Y i) (X j) = 𝟘 :=
    (omegaHaarCompletion_pair_comm _ _ _).trans (cross p c j i)

theorem read_write (j : TreeN) (a : F × F) : atOut p c (write p c j a) j = a := by
    simp only [atOut,write,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gVV,cross,rev_cross,mul_zero,mul_one,zero_add,add_zero]

theorem read_other {i j : TreeN} (hn : i ≠ j) (a : F × F) :
    atOut p c (write p c j a) i = (𝟘,𝟘) := by
    have hh : s i ≠ s j := fun e => hn (TreeN.succ_injective e)
    simp only [atOut,write,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gVVne p g _ _ hh,cl104_gVVne p h _ _ hh,cross,rev_cross,mul_zero,add_zero]

theorem read_pair (i : TreeN) (a : F × F) (z : V p) :
    B p (write p c i a) z = a.1*(atOut p c z i).1 + a.2*(atOut p c z i).2 := by
    rw [write,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left]
    rfl

theorem gram (j : TreeN) (a d : F × F) :
    B p (write p c j a) (write p c j d) = a.1*d.1 + a.2*d.2 := by
    rw [read_pair,read_write]

theorem cross_time {i j : TreeN} (hn : i ≠ j) (a d : F × F) :
    B p (write p c i a) (write p c j d) = 𝟘 := by
    rw [read_pair,read_other p c hn]
    dsimp only
    rw [mul_zero,mul_zero,add_zero]

theorem out_stream (z : V p) (j : TreeN) :
    atOut p c (T z) (s j) = atOut p c z j :=
    Prod.ext (retained p c b z j).1 (retained p c b z j).2

theorem in_stream (z : V p) (j : TreeN) :
    atIn p c (T z) j = atIn p c z (s j) := by
    let x := ewBridgeOutletStep p g c.k b z
    have h₁ := cl104_step_pair p g c.k c.ko b (ffLateralIn p g (s j)) z
    have h₂ := cl104_step_pair p h c.k c.lo b (ffLateralIn p h (s j)) x
    rw [cl104_step_ws p g c.k c.ki] at h₁
    rw [cl104_step_ws p h c.k c.li] at h₂
    exact Prod.ext ((cross_read p h c.k c.lo b x c.g.first.inlet c.g.inOut c.g.inIn c.ki j).trans h₁)
        (h₂.trans (cross_read p g c.k c.ko b z c.g.secondIn (Ne.symm c.g.outIn)
            (Ne.symm c.g.inIn) c.li (s j)))

theorem linear_step (t : F) (z w : V p) :
    T (A p z (S p t w)) = A p (T z) (S p t (T w)) := by
    unfold run
    rw [cl104_step_add p g c.k,cl104_step_scale p g c.k,
        cl104_step_add p h c.k,cl104_step_scale p h c.k]

theorem step_write (j : TreeN) (a : F × F) :
    T (write p c j a) = write p c (s j) a := by
    have h₁ : T (X (s j)) = X (s (s j)) := by
        apply RetentionFeedback.unit_on_axis p _ _ (cl104_gVV p g _)
        · rw [preserved_pair,cl104_gVV]
        · exact (retained p c b (X (s j)) j).1.trans (cl104_gVV p g _)
    have h₂ : T (Y (s j)) = Y (s (s j)) := by
        apply RetentionFeedback.unit_on_axis p _ _ (cl104_gVV p h _)
        · rw [preserved_pair,cl104_gVV]
        · exact (retained p c b (Y (s j)) j).2.trans (cl104_gVV p h _)
    have hs : T (S p a.1 (X (s j))) = S p a.1 (T (X (s j))) := by
        unfold run
        rw [cl104_step_scale p g c.k,cl104_step_scale p h c.k]
    rw [write,linear_step,hs,h₁,h₂]
    rfl

def trace (z : V p) (j : TreeN) : MaxwellChannel.PairSample :=
    ⟨(atOut p c z j).1,(atOut p c z j).2,(atIn p c z j).1,(atIn p c z j).2⟩

theorem dual_flight (z : V p) (j : TreeN) :
    let a := fun i => MaxwellChannel.turn (trace p c z i)
    let d := fun i => MaxwellChannel.turn (trace p c (T z) i)
    (d (s j)).ry = (a j).ry ∧ (d (s j)).rz = (a j).rz ∧
    (d j).ly = (a (s j)).ly ∧ (d j).lz = (a (s j)).lz := by
    dsimp only [MaxwellChannel.turn,trace]
    rw [out_stream,in_stream]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem transverse_null (z : V p) (hz : clean p c z) (j : TreeN) :
    let a := trace p c z j
    let e := MaxwellChannel.fieldE a
    let m := MaxwellChannel.fieldB a
    e.1*m.1 + e.2*m.2 = 𝟘 ∧ e.1*e.1 + e.2*e.2 = m.1*m.1 + m.2*m.2 ∧
    e.1*m.2 + -(e.2*m.1) = e.1*e.1 + e.2*e.2 := by
    have hi : atIn p c z j = (𝟘,𝟘) := Prod.ext (hz j).1 (hz j).2
    dsimp only [trace,MaxwellChannel.fieldE,MaxwellChannel.fieldB]
    rw [hi]
    dsimp only
    let x := (atOut p c z j).1
    let y := (atOut p c z j).2
    rw [neg_zero,add_zero,add_zero,mul_neg,mul_comm y x,add_comm (-(x*y)),
        add_neg_cancel,neg_mul_neg,mul_neg,neg_neg,add_comm (y*y)]
    exact ⟨rfl,rfl,rfl⟩

end CNNA.PairedRadiation
