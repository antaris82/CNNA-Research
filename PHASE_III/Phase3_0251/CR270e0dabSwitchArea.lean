import Phase3_0251.CR270e0dabHaarFlight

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

local notation "a" => cl104A b
local notation "q" => cl104Beta b

def swap : Ports :=
    ⟨⟨h,c.g.first.out,c.g.first.inlet,c.g.first.separate,
        Ne.symm c.g.outOut,Ne.symm c.g.inOut,Ne.symm c.g.outIn,Ne.symm c.g.inIn⟩,
        c.k,c.lo,c.li,c.ko,c.ki⟩

local notation "R" => run p (swap c) b

def wedge (v w : F × F) := v.1*w.2 + -(v.2*w.1)

theorem swap_empty (z : V p) (hz : emptySlots p c z) : emptySlots p (swap c) z :=
    ⟨hz.2,hz.1⟩

theorem swap_clean (z : V p) (hz : clean p c z) : clean p (swap c) z :=
    fun j => ⟨(hz j).2,(hz j).1⟩

theorem forward (z : V p) (hz : emptySlots p c z) :
    atOut p c (T z) o = (q * B p U z,a * (q * B p U z)) ∧ B p U (T z) = a*(a*B p U z) := by
    have hh := step p c b z
    dsimp only at hh
    simp only [hz.1,hz.2,mul_zero,neg_zero,add_zero] at hh
    exact ⟨Prod.ext hh.1 (hh.2.1.trans (mul_left_comm _ _ _)),hh.2.2⟩

theorem backward (z : V p) (hz : emptySlots p c z) :
    atOut p c (R z) o = (a * (q * B p U z),q * B p U z) ∧ B p U (R z) = a*(a*B p U z) := by
    have hh := forward p (swap c) b z (swap_empty p c z hz)
    exact ⟨Prod.ext (congrArg Prod.snd hh.1) (congrArg Prod.fst hh.1),hh.2⟩

theorem swap_out_stream (z : V p) (j : TreeN) :
    atOut p c (R z) (s j) = atOut p c z j :=
    Prod.ext (retained p (swap c) b z j).2 (retained p (swap c) b z j).1

theorem bank_empty : emptySlots p c U :=
    ⟨cl104_gVU p g c.k c.ko _,cl104_gVU p h c.k c.lo _⟩

theorem bank_clean : clean p c U :=
    fun _ => ⟨cl104_gWU p g c.k c.ki _,cl104_gWU p h c.k c.li _⟩

theorem constant_order (z : V p) (hz : clean p c z) (he : emptySlots p c z) (i j : TreeN) :
    wedge (atOut p c (path p c b z i) o) (atOut p c (path p c b z j) o) = 𝟘 := by
    have u := clean_line p c b z hz he i
    have v := clean_line p c b z hz he j
    dsimp only at u v
    unfold wedge
    rw [u,v,mul_left_comm,← mul_assoc,add_neg_cancel]

theorem cross_formula (x y : F) :
    wedge (x,a*x) (a*y,y) = q*q*(x*y) := by
    have hh : q*q = 𝟙 + -(a*a) := by
        rw [← cl104_beta_sq b,add_assoc,add_neg_cancel,add_zero]
    unfold wedge
    dsimp only
    rw [hh,right_distrib,one_mul,neg_mul,mul_assoc a x,mul_left_comm x,← mul_assoc]

theorem flip_wedge (v w : F × F) : wedge w v = -(wedge v w) := by
    unfold wedge
    rw [neg_add,neg_neg,mul_comm w.1,mul_comm w.2,add_comm]

theorem switched_pair (z : V p) (hz : clean p c z) (he : emptySlots p c z) :
    let x := q*B p U z
    let y := q*(a*(a*B p U z))
    atOut p c (R (T z)) (s o) = (x,a*x) ∧ atOut p c (R (T z)) o = (a*y,y) ∧
    atOut p c (T (R z)) (s o) = (a*x,x) ∧ atOut p c (T (R z)) o = (y,a*y) ∧
    B p U (R (T z)) = B p U (T (R z)) := by
    have ef := (advance_clean p c b z hz).2
    have er := (advance_clean p (swap c) b z (swap_clean p c z hz)).2
    have er' : emptySlots p c (R z) := ⟨er.2,er.1⟩
    dsimp only
    rw [swap_out_stream,out_stream,(forward p c b z he).1,(backward p c b z he).1,
        (forward p c b _ er').1,(backward p c b _ ef).1,(forward p c b _ er').2,
        (backward p c b _ ef).2,(backward p c b z he).2,(forward p c b z he).2]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def area (z : V p) := wedge (atOut p c z (s o)) (atOut p c z o)

theorem opposite_areas (z : V p) (hz : clean p c z) (he : emptySlots p c z) :
    area p c (R (T z)) = q*q*((q*B p U z)*(q*(a*(a*B p U z)))) ∧
    area p c (T (R z)) = -(area p c (R (T z))) := by
    obtain ⟨u,v,w,t,_⟩ := switched_pair p c b z hz he
    unfold area
    rw [u,v,w,t,flip_wedge (q * (a * (a * B p U z)),a * (q * (a * (a * B p U z)))),
        cross_formula,cross_formula,mul_comm (q * (a * (a * B p U z))) (q * B p U z)]
    exact ⟨rfl,rfl⟩

theorem switched_bank :
    area p c (R (T U)) = (a*(q*q))*(a*(q*q)) ∧ 𝟘 < area p c (R (T U)) ∧
    area p c (T (R U)) = -(area p c (R (T U))) ∧
    B p (R (T U)) (R (T U)) = 𝟙 ∧ B p (T (R U)) (T (R U)) = 𝟙 := by
    obtain ⟨hu,hv⟩ := opposite_areas p c b U (bank_clean p c) (bank_empty p c)
    rw [cl104_gUU,mul_one,mul_one] at hu
    have eq : q*q*(q*(q*(a*a))) = a*(q*q)*(a*(q*q)) := by
        let i := PE.var o
        let j := PE.var (s o)
        exact polyCheck_sound (lookup [a,q]) (show polyCheck
            (j*j*(j*(j*(i*i)))) (i*(j*j)*(i*(j*j))) = true from by decide +kernel)
    rw [eq] at hu
    refine ⟨hu,?_,hv,?_,?_⟩
    · rw [hu]
      exact TreeR.mul_pos (SourceRecordBirth.theta_pos b) (SourceRecordBirth.theta_pos b)
    · rw [preserved_pair,preserved_pair,cl104_gUU]
    · rw [preserved_pair,preserved_pair,cl104_gUU]

end CNNA.PairedRadiation
