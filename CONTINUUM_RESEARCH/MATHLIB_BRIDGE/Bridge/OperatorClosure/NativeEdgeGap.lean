import Rootless_Global.G724HaarCenterCorrectedDuality
import Rootless_Global.G593HaarFiniteEdgeProjection
-- CL-19 (claim 9725807db8e846a5911af0ba1c602a6e): accepted candidate NativeEdgeGap.lean, body verbatim; integrated as comparison module Bridge.OperatorClosure.NativeEdgeGap.
-- No import line was renamed; all other lines are unchanged.

open CSR CRing TField TOField TreeR ListOps LocalStar.Rootless

namespace LocalStar.Rootless.CL19

abbrev Node := OmegaNode TreeN.zero
abbrev Edge := OmegaOrientedEdge TreeN.zero
abbrev Vec (p : Node) := OmegaHaarNamedEnergyCompletion p
abbrev Sc := TreeR QStar

local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "e" => r163EdgeUnit

def binary (o : Node) : OmegaHaarAnchorIndex := ⟨o,TreeN.zero⟩
def ternary (o : Node) : OmegaHaarAnchorIndex := ⟨o,TreeN.one⟩
def region (o : Node) : R185Region := r185ConeRegion (binary o)
def complement (o : Node) : R185Region := r186RegionComplement (region o)
def regionUnion (o : Node) : R185Region := fun a => region o a ∨ complement o a

def leftEdge (o : Node) : Edge := (o,TreeN.zero)
def middleEdge (o : Node) : Edge := (o,TreeN.one)
def rightEdge (o : Node) : Edge := (o,TreeN.succ TreeN.one)

private def left2 : Child (TreeN.succ TreeN.one) := Child.first (TreeN.zero_lt_succ _)
private def middle2 : Child (TreeN.succ TreeN.one) := ⟨TreeN.one,TreeN.lt_succ_self _⟩
private def left3 : Child (TreeN.succ (TreeN.succ TreeN.one)) := Child.first (TreeN.zero_lt_succ _)
private def middle3 : Child (TreeN.succ (TreeN.succ TreeN.one)) :=
    ⟨TreeN.one,TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)⟩
private def right3 : Child (TreeN.succ (TreeN.succ TreeN.one)) :=
    ⟨TreeN.succ TreeN.one,TreeN.lt_succ_self _⟩

def thirdCount : QStar := natCast (TreeN.succ (TreeN.succ TreeN.one))
def offdiag : QStar := (𝟙 + -inv thirdCount) * (𝟘 + -inv thirdCount)
def gap : QStar := offdiag * offdiag + offdiag * offdiag

private def count3 : TreeN := TreeN.succ (TreeN.succ TreeN.one)
private def count9 : TreeN := count3 * count3
private def count81 : TreeN := count9 * count9
private def count8 : TreeN := (TreeN.succ TreeN.one) * ((TreeN.succ TreeN.one) * (TreeN.succ TreeN.one))

def eightOver81 : QStar := natCast count8 * inv (natCast count81)

theorem gap_fraction : gap = eightOver81 := by
    let w := inv thirdCount
    let two : QStar := natCast (TreeN.succ TreeN.one)
    have h2 : two = 𝟙 + 𝟙 := by
        change 𝟙 + (𝟙 + 𝟘) = 𝟙 + 𝟙
        rw [CSR.add_zero]
    have h3 : thirdCount = 𝟙 + two := rfl
    have hn : thirdCount ≠ 𝟘 := natCast_succ_ne_zero (TreeN.succ TreeN.one)
    have hsplit : 𝟙 + -w = two * w := by
        calc
            _ = thirdCount * w + -w := by rw [mul_inv_cancel' hn]
            _ = (w + two*w) + -w := by rw [h3,right_distrib,CSR.one_mul]
            _ = two*w := by rw [CSR.add_comm w,CSR.add_assoc,CRing.add_neg_cancel,CSR.add_zero]
    have hoff : offdiag = -(two*(w*w)) := by
        change (𝟙 + -w) * (𝟘 + -w) = _
        rw [hsplit,CSR.zero_add,CRing.mul_neg,CSR.mul_assoc]
    have hp : natCast count8 = two * (two*two) := by
        unfold count8
        rw [natCast_mul,natCast_mul]
    have hq : natCast count81 = (thirdCount*thirdCount)*(thirdCount*thirdCount) := by
        unfold count81 count9
        rw [natCast_mul,natCast_mul]
        rfl
    have hh : offdiag*offdiag = (two*two)*((w*w)*(w*w)) := by
        rw [hoff,CRing.neg_mul_neg,CSR.mul_mul_mul_comm]
    have hadd : two*two + two*two = two*(two*two) := by
        calc
            _ = 𝟙*(two*two) + 𝟙*(two*two) := by rw [CSR.one_mul]
            _ = _ := by rw [← CSR.right_distrib,← h2]
    unfold gap eightOver81
    rw [hh,hp,hq,inv_mul_distrib (mul_ne_zero' hn hn) (mul_ne_zero' hn hn),inv_mul_distrib hn hn,
        ← CSR.right_distrib,hadd]

theorem ternary_pair (p o : Node) :
    B p (e p (leftEdge o)) (P p (ternary o) (e p (rightEdge o))) = TreeR.ofQ offdiag ∧
    B p (e p (middleEdge o)) (P p (ternary o) (e p (rightEdge o))) = TreeR.ofQ offdiag := by
    have hl : right3.idx ≠ left3.idx := fun h => TreeN.succ_ne_zero _ h
    have hm : right3.idx ≠ middle3.idx := fun h => by
        change TreeN.succ TreeN.one = TreeN.one at h
        have ht := TreeN.lt_succ_self TreeN.one
        rw [h] at ht
        exact TreeN.lt_irrefl _ ht
    have h₀ := r183RootProjectorEntry p o TreeN.one left3 right3
    have h₁ := r183RootProjectorEntry p o TreeN.one middle3 right3
    rw [pt_ne (fun h => hl h.symm)] at h₀
    rw [pt_ne (fun h => hm h.symm)] at h₁
    exact ⟨h₀,h₁⟩

private theorem omitRight (o : Node) (a : OmegaHaarAnchorIndex) (ha : region o a) :
    r185OmitRegion (rightEdge o) a :=
    r185OmitRegion_down _ a (binary o) ha (r183RootEdge_omitted o TreeN.zero _ (TreeN.lt_irrefl _))

theorem union_pair_zero (p o : Node) (A : R181ResponseAlgebra p)
    (hA : r185RegionAlgebra p (regionUnion o) A) :
    B p (e p (leftEdge o)) (r181AlgebraRep p A (e p (rightEdge o))) = 𝟘 ∧
    B p (e p (middleEdge o)) (r181AlgebraRep p A (e p (rightEdge o))) = 𝟘 := by
    have hl : rightEdge o ≠ leftEdge o := fun h => TreeN.succ_ne_zero _ (congrArg Prod.snd h)
    have hm : rightEdge o ≠ middleEdge o := fun h => by
        have he : TreeN.succ TreeN.one = TreeN.one := congrArg Prod.snd h
        have ht := TreeN.lt_succ_self TreeN.one
        rw [he] at ht
        exact TreeN.lt_irrefl _ ht
    refine ⟨r187UnionAlgebra_cross_zero p (region o) _ _ hl (omitRight o) ?_ A hA,
        r187UnionAlgebra_cross_zero p (region o) _ _ hm (omitRight o) ?_ A hA⟩
    · exact fun a ha => r186Complement_omits_rootEdge (binary o) left2 a ha
    · exact fun a ha => r186Complement_omits_rootEdge (binary o) middle2 a ha

theorem finite_two_pythagoras (p : Node) (a b : Edge) (hab : a ≠ b) (U : Vec p) :
    let V := r164EdgeProjection p [a,b] U
    E p U = (r164EdgeCoord p U a * r164EdgeCoord p U a +
        r164EdgeCoord p U b * r164EdgeCoord p U b) + E p (D p U V) := by
    let V := r164EdgeProjection p [a,b] U
    let q := r164EdgeCoord p U a * r164EdgeCoord p U a +
        r164EdgeCoord p U b * r164EdgeCoord p U b
    change E p U = q + E p (D p U V)
    have hF : NodupL [a,b] := ⟨fun h => hab (h.resolve_right (fun k => k)),fun h => h.elim,trivial⟩
    have hQV : B p U V = q := by
        unfold V r164EdgeProjection
        rw [r164EdgeSum_pair_right]
        change _ + (_ + 𝟘) = q
        rw [CSR.add_zero]
    have hVV : B p V V = q := by
        change B p (r164EdgeProjection p [a,b] U) V = q
        rw [r164EdgeProjection_selfAdjoint,show r164EdgeProjection p [a,b] V = V from
          r164EdgeProjection_idem p _ hF U,hQV]
    have hVU : B p V U = q := (omegaHaarCompletion_pair_comm _ _ _).trans hQV
    rw [← omegaHaarCompletion_pair_self p U,← omegaHaarCompletion_pair_self p (D p U V),
        omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        hQV,hVU,hVV,CRing.add_neg_cancel,CRing.neg_zero,CSR.add_zero,CSR.add_comm q,
        LocalStar.sub_add_cancel']

theorem finite_two_bound (p : Node) (a b : Edge) (hab : a ≠ b) (U : Vec p) :
    r164EdgeCoord p U a * r164EdgeCoord p U a +
        r164EdgeCoord p U b * r164EdgeCoord p U b ≤ E p U := by
    rw [TreeR.le_def,finite_two_pythagoras p a b hab U,
        CSR.add_comm _ (E p (D p U (r164EdgeProjection p [a,b] U))),CSR.add_assoc,
        CRing.add_neg_cancel,CSR.add_zero]
    exact (TreeR.nonneg_iff _).1 (omegaHaarCompletion_energy_nonneg p _)

theorem native_union_gap (p o : Node) (A : R181ResponseAlgebra p)
    (hA : r185RegionAlgebra p (regionUnion o) A) :
    TreeR.ofQ gap ≤ E p (D p (P p (ternary o) (e p (rightEdge o)))
        (r181AlgebraRep p A (e p (rightEdge o)))) := by
    have hlm : leftEdge o ≠ middleEdge o := fun h => TreeN.succ_ne_zero TreeN.zero (congrArg Prod.snd h).symm
    let x := P p (ternary o) (e p (rightEdge o))
    let y := r181AlgebraRep p A (e p (rightEdge o))
    have h := finite_two_bound p (leftEdge o) (middleEdge o) hlm (D p x y)
    obtain ⟨h0,h1⟩ := ternary_pair p o
    obtain ⟨g0,g1⟩ := union_pair_zero p o A hA
    have coord (a : Edge) (hx : B p (e p a) x = TreeR.ofQ offdiag)
        (hy : B p (e p a) y = 𝟘) : r164EdgeCoord p (D p x y) a = TreeR.ofQ offdiag := by
        unfold r164EdgeCoord
        rw [omegaHaarCompletion_pair_comm,omegaHaarCompletion_pair_difference_right,hx,hy,
            CRing.neg_zero,CSR.add_zero]
    rw [coord _ h0 g0,coord _ h1 g1,← TreeR.ofQ_mul,← TreeR.ofQ_add] at h
    exact h

theorem native_union_eight_over_81 (p o : Node) (A : R181ResponseAlgebra p)
    (hA : r185RegionAlgebra p (regionUnion o) A) :
    TreeR.ofQ eightOver81 ≤ E p (D p (P p (ternary o) (e p (rightEdge o)))
        (r181AlgebraRep p A (e p (rightEdge o)))) := by
    rw [← gap_fraction]
    exact native_union_gap p o A hA

theorem native_relative_member (p o : Node) :
    r186RelativeCommutant p (region o) (r181AlgebraClass p (.sector (ternary o))) :=
    r187Supersector_commutes p (binary o) (ternary o)
        ⟨TreeN.zero_le _,OmegaSelectedWordReach.origin⟩

end LocalStar.Rootless.CL19

#print axioms LocalStar.Rootless.CL19.ternary_pair
#print axioms LocalStar.Rootless.CL19.union_pair_zero
#print axioms LocalStar.Rootless.CL19.finite_two_pythagoras
#print axioms LocalStar.Rootless.CL19.finite_two_bound
#print axioms LocalStar.Rootless.CL19.native_union_gap
#print axioms LocalStar.Rootless.CL19.native_relative_member

#print axioms LocalStar.Rootless.CL19.gap_fraction
#print axioms LocalStar.Rootless.CL19.native_union_eight_over_81
