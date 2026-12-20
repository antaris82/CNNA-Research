import Phase3_0220.CL218StarCompression
import Phase3_0219.CL217VisibleStride

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.StarStride
open PolyId StarCompression VisibleStride

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "t" => omegaRealTwo
local notation "J" k => Child (r248Arity k)

def orbit (p : N) (k m n : TreeN) (x : H p) : H p :=
    UnaryPath.iterate (turn p k m) n x

theorem recurrence (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f : (J k) → F) (x : H p) :
    B p (visible p k f) (turn p k m (turn p k m x)) =
        (t*slope (ofQ (gain k m))) * B p (visible p k f) (turn p k m x) +
        -B p (visible p k f) x := by
    have hd : B p (detail p k m f) x =
        ofQ (gain k m) * B p (visible p k f) x + -B p (visible p k f) (star p k m x) := by
        unfold detail
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,star_pair]
    have he : B p (detail p k m f) (star p k m x) =
        (ofQ (gain k m) + -𝟙) * B p (visible p k f) (star p k m x) := by
        rw [← star_pair,star_detail,omegaHaarCompletion_pair_scale_left,star_pair]
    rw [turn_visible,pullback,turn_visible,turn_detail p k m hkm,he,hd]
    let r := PE.one + PE.one
    let l := PE.var o
    let y := PE.var TreeN.one
    let a := PE.var TreeN.two
    have h : polyCheck
      (r*(l*(r*a + -y) + -(-(r*((l + -PE.one)*a) + -(l*y + -a)))) + -(r*a + -y))
      ((r*(r*l + -PE.one))*(r*a + -y) + -y) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [ofQ (gain k m),B p (visible p k f) x,
        B p (visible p k f) (star p k m x)]) h

private theorem sequence_pair (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m)
    (f : (J k) → F) (x : H p) (h0 : B p (visible p k f) x = 𝟘) (n : TreeN) :
    let a := B p (visible p k f) (turn p k m x)
    let r := coeffPair (t * slope (ofQ (gain k m))) n
    B p (visible p k f) (orbit p k m n x) = r.1 * a ∧
        B p (visible p k f) (orbit p k m (s n) x) = r.2 * a := by
    let a := B p (visible p k f) (turn p k m x)
    let u := t*slope (ofQ (gain k m))
    induction n with
    | nil =>
      change B p (visible p k f) x = 𝟘 * a ∧ a = 𝟙 * a
      rw [h0,zero_mul,one_mul]
      exact ⟨rfl,rfl⟩
    | cons i n ih =>
      cases i
      let r := coeffPair u n
      refine ⟨ih.2,?_⟩
      change B p (visible p k f) (turn p k m (turn p k m (orbit p k m n x))) =
          (u*r.2 + -r.1)*a
      have hb : B p (visible p k f) (turn p k m (orbit p k m n x)) = r.2*a := ih.2
      have ha : B p (visible p k f) (orbit p k m n x) = r.1*a := ih.1
      rw [recurrence p k m hkm,hb,ha,right_distrib,neg_mul,mul_assoc u r.2]

theorem visible_response (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m)
    (f : (J k) → F) (n : TreeN) :
    B p (visible p k f) (orbit p k m (s n) (detail p k m f)) =
        coeff (t*slope (ofQ (gain k m))) n *
          (t * -B p (detail p k m f) (detail p k m f)) := by
    have hr := (sequence_pair p k m hkm f (detail p k m f) (detail_cross p k m hkm f f) n).2
    rw [hr,turn_visible,exchange p k m hkm,detail_cross p k m hkm,neg_zero,add_zero]
    rfl

theorem zero_response (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m)
    (f : (J k) → F) (n : TreeN) :
    B p (visible p k f) (orbit p k m (s n) (Z p)) = 𝟘 := by
    have hr := (sequence_pair p k m hkm f (Z p) (omegaHaarCompletion_pair_zero_right p _) n).2
    rw [hr,turn_visible,← star_pair,omegaHaarCompletion_pair_zero_right,
      omegaHaarCompletion_pair_zero_right,mul_zero,neg_zero,add_zero,mul_zero]

private theorem two_ne_zero : t ≠ 𝟘 := by
    have hg := TOField.add_lt_add_left (𝟙 : QStar) TOField.zero_lt_one
    rw [add_zero] at hg
    intro h
    exact LocalStar.ne_zero_of_pos (TOField.lt_trans TOField.zero_lt_one hg)
        (ofQ_injective (by rw [ofQ_add,ofQ_one,ofQ_zero]; exact h))

theorem obstruction (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (n : TreeN)
    (hc : coeff (t*slope (ofQ (gain k m))) n ≠ 𝟘) :
    ¬ ∃ L : H p → H p, ∀ x, P p (r249Base p k) (orbit p k m (s n) x) = L (P p (r249Base p k) x) := by
    rintro ⟨L,hL⟩
    obtain ⟨f,hf⟩ := witness p k
    have hv (x : H p) : B p (visible p k f) (orbit p k m (s n) x) =
        B p (visible p k f) (L (P p (r249Base p k) x)) := by
        rw [← hL,← omegaHaarCompletion_reminimize_selfAdjoint,visible_fixed]
    have hx := hv (detail p k m f)
    have hle := TreeN.le_of_lt hkm
    rw [visible_response p k m hle,detail_zero p k m hle,
        ← omegaHaarCompletion_reminimize_zero p (r249Base p k),← hv (Z p),zero_response p k m hle] at hx
    have hd : -B p (detail p k m f) (detail p k m f) ≠ 𝟘 := by
        intro he
        exact detail_nonzero p k m hkm f hf (by rw [← neg_neg (B p _ _),he,neg_zero])
    exact TreeR.mul_ne_zero' hc (TreeR.mul_ne_zero' two_ne_zero hd) hx

end LocalStar.Rootless.StarStride
