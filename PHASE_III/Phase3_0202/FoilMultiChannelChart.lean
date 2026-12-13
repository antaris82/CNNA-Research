import Phase3_0191.GenesisFoilCellMixing
import Phase3_0200.FoilNativeFlow

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "T" => omegaRealTwo

structure FFMCGram (p : N) (u v w : H p) : Prop where
    uu : B p u u = 𝟙
    vv : B p v v = 𝟙
    ww : B p w w = 𝟙
    uv : B p u v = 𝟘
    vw : B p v w = 𝟘
    wu : B p w u = 𝟘

def ffMCArm (p v : N) (k : TreeN) (c : Child (r248Arity k)) : H p :=
    ffBufferMode p v k (ffBufferWord k c o)

def ffMCChart (p : N) (u v w : H p) (a b c : F) : H p :=
    A p (S p a u) (A p (S p b v) (S p c w))

local notation "C" => ffMCChart
local notation "M" => ffMCArm

theorem ff_mc_arm_gram (p v : N) (k : TreeN) (i j l : Child (r248Arity k))
    (hij : i.idx ≠ j.idx) (hjl : j.idx ≠ l.idx) (hli : l.idx ≠ i.idx) :
    FFMCGram p (M p v k i) (M p v k j) (M p v k l) := by
    exact ⟨(ff_buffer_arm_gram p v k i).1 o, (ff_buffer_arm_gram p v k j).1 o,
        (ff_buffer_arm_gram p v k l).1 o,
        ff_buffer_arms_orthogonal p v k i j (fun h => hij (congrArg Child.idx h)) o o,
        ff_buffer_arms_orthogonal p v k j l (fun h => hjl (congrArg Child.idx h)) o o,
        ff_buffer_arms_orthogonal p v k l i (fun h => hli (congrArg Child.idx h)) o o⟩

theorem ff_mc_gram_cycle (p : N) (u v w : H p) (h : FFMCGram p u v w) :
    FFMCGram p v w u := ⟨h.vv,h.ww,h.uu,h.vw,h.wu,h.uv⟩

theorem ff_mc_chart_pair_right (p : N) (u v w z : H p) (a b c : F) :
    B p z (C p u v w a b c) = a*B p z u+(b*B p z v+c*B p z w) := by
    unfold ffMCChart
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]

theorem ff_mc_chart_cycle (p : N) (u v w : H p) (a b c : F) :
    C p u v w a b c = C p v w u b c a := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [ff_mc_chart_pair_right,ff_mc_chart_pair_right]
    rw [add_comm (a*B p z u),add_assoc]

theorem ff_mc_chart_reads (p : N) (u v w : H p) (h : FFMCGram p u v w) (a b c : F) :
    B p u (C p u v w a b c) = a ∧
      B p v (C p u v w a b c) = b ∧ B p w (C p u v w a b c) = c := by
    have hvu : B p v u = 𝟘 := by rw [omegaHaarCompletion_pair_comm,h.uv]
    have hwv : B p w v = 𝟘 := by rw [omegaHaarCompletion_pair_comm,h.vw]
    have huw : B p u w = 𝟘 := by rw [omegaHaarCompletion_pair_comm,h.wu]
    refine ⟨?_,?_,?_⟩ <;>
        simp only [ff_mc_chart_pair_right,h.uu,h.vv,h.ww,h.uv,h.vw,h.wu,hvu,hwv,huw,
            mul_one,mul_zero,zero_add,add_zero]

theorem ff_mc_chart_pair (p : N) (u v w : H p) (h : FFMCGram p u v w) (a b c d e f : F) :
    B p (C p u v w a b c) (C p u v w d e f) = a*d+(b*e+c*f) := by
    have hr := ff_mc_chart_reads p u v w h d e f
    change B p (A p (S p a u) (A p (S p b v) (S p c w))) (C p u v w d e f) = _
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left]
    change a*B p u (C p u v w d e f)+(b*B p v (C p u v w d e f)+c*B p w (C p u v w d e f)) = _
    rw [hr.1,hr.2.1,hr.2.2]

theorem ff_mc_arm_chart_reads (p v : N) (k : TreeN) (i j l : Child (r248Arity k))
    (hij : i.idx ≠ j.idx) (hjl : j.idx ≠ l.idx) (hli : l.idx ≠ i.idx) (a b c : F) :
    let x := C p (M p v k i) (M p v k j) (M p v k l) a b c
    P p (ffBufferRead v k i) x = S p a (M p v k i) ∧
    P p (ffBufferRead v k j) x = S p b (M p v k j) ∧
    P p (ffBufferRead v k l) x = S p c (M p v k l) := by
    dsimp only
    unfold ffMCChart ffMCArm
    constructor
    · simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          ff_buffer_read_same,ff_buffer_read_cross p v k i j hij,
          ff_buffer_read_cross p v k i l (Ne.symm hli),omegaHaarCompletion_scale_zeroVector,
          omegaHaarCompletion_add_zero]
    · constructor
      · simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            ff_buffer_read_same,ff_buffer_read_cross p v k j i (Ne.symm hij),
            ff_buffer_read_cross p v k j l hjl,omegaHaarCompletion_scale_zeroVector,
            omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]
      · simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            ff_buffer_read_same,ff_buffer_read_cross p v k l i hli,
            ff_buffer_read_cross p v k l j (Ne.symm hjl),omegaHaarCompletion_scale_zeroVector,
            omegaHaarCompletion_zero_add]

def ffMCHalf (k : TreeN) : F × F :=
    (-(ffFoilAdjacentCoord k).1,(ffFoilAdjacentCoord k).2)

theorem ff_mc_half_unit (k : TreeN) (i : Child (r248Arity k)) :
    (ffMCHalf k).1*(ffMCHalf k).1+(ffMCHalf k).2*(ffMCHalf k).2 = 𝟙 := by
    change (-(ffFoilAdjacentCoord k).1)*(-(ffFoilAdjacentCoord k).1)+
        (ffFoilAdjacentCoord k).2*(ffFoilAdjacentCoord k).2 = 𝟙
    rw [neg_mul_neg]
    exact r240_mode_coord_unit (TreeR.ofQ (ffGapAdjacent k)) (ffFoilAdjacentNormalizer k)
        (ff_foil_adjacent_normalizes k i)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_mc_arm_gram
#print axioms LocalStar.Rootless.ff_mc_gram_cycle
#print axioms LocalStar.Rootless.ff_mc_chart_pair_right
#print axioms LocalStar.Rootless.ff_mc_chart_cycle
#print axioms LocalStar.Rootless.ff_mc_chart_reads
#print axioms LocalStar.Rootless.ff_mc_chart_pair
#print axioms LocalStar.Rootless.ff_mc_arm_chart_reads
#print axioms LocalStar.Rootless.ff_mc_half_unit
