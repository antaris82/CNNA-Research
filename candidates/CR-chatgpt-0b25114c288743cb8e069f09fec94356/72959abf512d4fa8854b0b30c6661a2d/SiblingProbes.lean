import SkewOrder

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open LocalStar.Rootless.StarResonance LocalStar.Rootless.Interleave

namespace CNNA.StarTriangle

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "F" => TreeR QStar
variable (p : OmegaNode o) (i : Child (r248Arity o))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "J" => childMirror p o k
local notation "R" => lost p i
local notation "L" => reading p i
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

local notation "X" => a p i
local notation "Y" => b p i
local notation "T" => c p i
local notation "A" => omegaHaarCompletion_add p
local notation "S" => omegaHaarCompletion_scale p
local notation "r" => HaarScreen.root

open StarCompression
variable (j : Child (r248Arity o))
local notation "W" => ReverseRead.witness p i
local notation "W'" => ReverseRead.witness p j
local notation "R'" => lost p j
local notation "t" => omegaRealTwo
local notation "I" => ffMCSibV p o i
local notation "I'" => ffMCSibV p o j
local notation "m" => StarSampling.seven
local notation "proj" => omegaHaarCompletion_reminimize p

def oddParent := D Y T
def oddChild := D (V X) (V (V X))
def evenChild := A X (A (V X) (V (V X)))
local notation "P" => oddParent p i

theorem wide_static (hji : j ≠ i) (x : H) :
    proj (r249Base (v p j) m) (V x) = proj (r249Base (v p j) m) x := by
    have hd : proj (r249Base (v p j) m) (D1 p i (secondMirror p i x)) = Z :=
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
          (p3gp_sibling_disjoint p m k j.idx i.idx (fun he => hji (Child.ext he)))
    have he : proj (r249Base (v p j) m) (E1 p i x) = Z := by
        rw [← e1_support p i x]
        exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
          (p3gp_sibling_disjoint p m m j.idx i.idx (fun eq => hji (Child.ext eq)))
    rw [second_formula,omegaHaarCompletion_reminimize_difference,
        omegaHaarCompletion_reminimize_scale,hd,omegaHaarCompletion_scale_zeroVector,
        secondMirror,omegaHaarCompletion_reminimize_difference,
        omegaHaarCompletion_reminimize_scale,he,omegaHaarCompletion_scale_zeroVector]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_zero_right,zero_add,zero_add,neg_neg]

theorem other_hidden (hji : j ≠ i) (x : H) : B R' (V x) = B R' x := by
    have he : E1 p j R' = R' := by
        rw [E1,lost,omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,collected]
    have h := e1_support p j R'
    rw [he] at h
    rw [← h,omegaHaarCompletion_reminimize_selfAdjoint,wide_static p i j hji,
        omegaHaarCompletion_reminimize_selfAdjoint]

theorem other_visible (hji : j ≠ i) (x : H) : B W' (V x) = B W' x := by
    have g (y : H) : B W' y = B W' (D1 p j y) := by
        have h : B (D1 p j W') y = B W' (D1 p j y) :=
            omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
        rwa [ReverseRead.picked] at h
    rw [g (V x),sibling_turn p i j hji,g x]

theorem opposite_probe (hji : j ≠ i) (z w : H) (h : B I z = B I' w) :
    B w (D0 p R) = -(B z (D0 p R)) := by
    have e : B (G z) I = B w I := by
        rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_comm p z,h,
            ff_ew_sibling_binary_visible_neg p i j (Ne.symm hji),
            omegaHaarCompletion_pair_scale_left,neg_mul,one_mul,neg_neg,
            omegaHaarCompletion_pair_comm]
    have g := root_pair p i _ _ e
    rwa [omegaHaarCompletion_pair_neg_left,eq_comm] at g

theorem parent_visible (w : H) :
    B w (U R) = t * -(B w (D0 p R)) + B w R := by
    change B w (omegaHaarCompletion_reflection p (r249Base p o) (J R)) = _
    rw [mirror_lost,omegaHaarCompletion_pair_reflection_right,
        omegaHaarCompletion_reminimize_neg,omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_neg_right,neg_neg]
    rfl

theorem fixed_witness : J W = W := by
    have hf := shared_fixed p i _ (ReverseRead.picked p i)
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold E0 at hf
    rw [child_read,hf,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

theorem visible_hidden : B W' R = 𝟘 := by
    have e := star_pair p o k W' R
    have g : E0 p W' = W' := shared_fixed p j _ (ReverseRead.picked p j)
    change B (E0 p W') R = B W' (E0 p R) at e
    rwa [g,Interleave.hidden,omegaHaarCompletion_pair_zero_right] at e

theorem sibling_axis (hji : j ≠ i) : B W' X = -(out + out) := by
    have hh (l : Child (r248Arity o)) :
        B (ffMCSibV p o l) (ReverseRead.witness p l) = ofQ (r248CEnergy o k) := by
        rw [← ff_ew_sibling_eta_eval]
        exact StarOverlap.cross_old p o k (TreeN.zero_le _) l old (TreeN.zero_lt_succ _)
    have h := opposite_probe p i j hji W W' ((hh i).trans (hh j).symm)
    have ha : B W' (U R) = -out := by
        rw [← witness_one p i,parent_visible,parent_visible,h,visible_hidden,visible_hidden,
            add_zero,add_zero,neg_neg,mul_neg,neg_neg]
    have he := child_self p o k W' (U (U R))
    rw [fixed_witness,mirror_two,omegaHaarCompletion_pair_neg_right] at he
    rw [a,omegaHaarCompletion_pair_difference_right,he,neg_neg,ha,neg_add]

theorem hidden_parent (w : H) (hw : J w = G w) :
    B w P = t * (t * -(B w (D0 p R))) := by
    have he := child_self p o k w (U (U R))
    rw [hw,mirror_two,omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_neg_left] at he
    have hg := congrArg Neg.neg he
    rw [neg_neg,neg_neg] at hg
    rw [oddParent,b,c,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        hg,neg_add,neg_neg,add_comm (-B w R) (B w (U R)),parent_visible,
        add_assoc (t * -(B w (D0 p R))) (B w R) (-(B w R)),add_neg_cancel,add_zero,omegaRealTwo_mul_eq_add,omegaRealTwo_mul_eq_add]

theorem opposite_parent (hji : j ≠ i) : B R' P = -(B R P) := by
    have he := opposite_probe p i j hji R R' ((coupling p i).trans (coupling p j).symm)
    rw [hidden_parent p i _ (mirror_lost p j),hidden_parent p i _ (mirror_lost p i),
        he,neg_neg,mul_neg,mul_neg,neg_neg]

end CNNA.StarTriangle
