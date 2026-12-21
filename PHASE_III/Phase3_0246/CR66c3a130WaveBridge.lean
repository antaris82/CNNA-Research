import Phase3_0163.GenesisResponseGapSelection
import Phase3_0099.ActionContinuant
import Phase3_0190.GenesisFoilAngleCayley
import Phase3_0098.WaveVariation

open CSR CRing TField TOField
namespace LocalStar.Rootless.ResponseWave

local notation "twoQ" => (𝟙 + 𝟙 : QStar)

def rate (l : QStar) : QStar := l * (𝟙 + -l)

def phase (l : QStar) : QStar := (l + l) + -𝟙

theorem step_ne_zero {k l : QStar} (hk : k*l = 𝟙) : k ≠ 𝟘 := by
    intro he
    rw [he, zero_mul] at hk
    exact zero_ne_one hk

theorem denominator {k l : QStar} (hk : k*l = 𝟙) : 𝟙 + k*k*rate l ≠ 𝟘 := by
    rw [rate, ff_foil_angle_cayley_den k l hk]
    exact step_ne_zero hk

theorem phase_numerator {k l : QStar} (hk : k*l = 𝟙) :
    𝟙 + -(k*k*rate l) = k * phase l := by
    have hc : cnnaWaveA k (rate l) = phase l := (ff_foil_angle_cayley_coefficients k l hk).1
    rw [← hc]
    unfold cnnaWaveA rate
    rw [ff_foil_angle_cayley_den k l hk, mul_left_comm k,
        TField.mul_inv_cancel' (step_ne_zero hk), mul_one]

def perturbed (k r x p d : QStar) : QStar :=
    let y := cnnaWaveMode k r x p
    let z := cnnaWaveMode k r y.1 y.2
    p3cvWaveAction k r x (y.1+d) + p3cvWaveAction k r (y.1+d) z.1

theorem stationary_remainder (k r x p d : QStar) (h : 𝟙+k*k*r ≠ 𝟘) :
    perturbed k r x p d = perturbed k r x p 𝟘 + twoQ*((𝟙 + -(k*k*r))*(d*d)) := by
    let y := cnnaWaveMode k r x p
    let z := cnnaWaveMode k r y.1 y.2
    have h₁ := p3cv_wave_action_expansion k r x y.1 𝟘 d
    have h₂ := p3cv_wave_action_expansion k r y.1 z.1 d 𝟘
    rw [add_zero] at h₁ h₂
    have h₃ : p3cvWaveVariation k r x y.1 𝟘 d + p3cvWaveVariation k r y.1 z.1 d 𝟘 = 𝟘 :=
        p3cv_wave_two_step_stationary k r x p d h
    change p3cvWaveAction k r x (y.1+d) + p3cvWaveAction k r (y.1+d) z.1 =
        (p3cvWaveAction k r x (y.1+𝟘) + p3cvWaveAction k r (y.1+𝟘) z.1) + _
    rw [add_zero, h₁, h₂, add_add_add_comm,
        add_add_add_comm (p3cvWaveAction k r x y.1) (p3cvWaveVariation k r x y.1 𝟘 d),
        h₃, add_zero]
    apply congrArg (fun t => p3cvWaveAction k r x y.1 + p3cvWaveAction k r y.1 z.1 + t)
    unfold p3cvWaveAction
    rw [neg_zero, add_zero, zero_add, zero_add, neg_mul_neg, right_distrib, one_mul,
        right_distrib, one_mul, neg_mul]

def curvature (k r x p : QStar) : QStar :=
    inv k * (perturbed k r x p 𝟙 + -perturbed k r x p 𝟘)

theorem curvature_eq (k l x p : QStar) (hk : k*l = 𝟙) :
    curvature k (rate l) x p = twoQ * phase l := by
    unfold curvature
    rw [stationary_remainder k _ x p 𝟙 (denominator hk), phase_numerator hk,
        one_mul, mul_one, add_right_comm, add_neg_cancel, zero_add, mul_left_comm (inv k),
        ← mul_assoc (inv k), TField.inv_mul_cancel' (step_ne_zero hk), one_mul]

theorem same_curvature_iff (k l k' l' x p x' p' : QStar)
    (hk : k*l = 𝟙) (hk' : k'*l' = 𝟙) :
    curvature k (rate l) x p = curvature k' (rate l') x' p' ↔ l=l' := by
    rw [curvature_eq k l x p hk, curvature_eq k' l' x' p' hk']
    constructor
    · intro he
      have ha := TField.mul_left_cancel' two_ne_zero' he
      have hd : l+l=l'+l' := CRing.add_right_cancel ha
      rw [← two_mul' l, ← two_mul' l'] at hd
      exact TField.mul_left_cancel' two_ne_zero' hd
    · intro he
      rw [he]

theorem energy_symplectic (k l x p y s : QStar) (hk : k*l = 𝟙) :
    let a := cnnaWaveMode k (rate l) x p
    let b := cnnaWaveMode k (rate l) y s
    a.2*a.2 + rate l*(a.1*a.1) = p*p + rate l*(x*x) ∧
        a.1*b.2 + -(b.1*a.2) = x*s + -(y*p) :=
    ⟨cnnaWaveMode_energy k _ x p (denominator hk),
     cnnaWaveMode_symplectic k _ x p y s (denominator hk)⟩


open PolyId

private def A := PE.var TreeN.zero
private def B := PE.var TreeN.one
private def R := PE.var TreeN.two
private def X := PE.var (TreeN.succ TreeN.two)
private def P := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def Y := A*X+B*P
private def Q := A*P + -(R*B*X)

private theorem positionCert :
    polyCheck (A*Y+B*Q) ((A+A)*Y + -((A*A+R*(B*B))*X)) = true := by decide +kernel

private theorem momentumCert :
    polyCheck (A*Q + -(R*B*Y)) ((A+A)*Q + -((A*A+R*(B*B))*P)) = true := by decide +kernel

theorem two_step_from_action (k l x p : QStar) (hk : k*l = 𝟙) :
    let y := cnnaWaveMode k (rate l) x p
    let z := cnnaWaveMode k (rate l) y.1 y.2
    z.1 = curvature k (rate l) x p * y.1 + -x ∧
    z.2 = curvature k (rate l) x p * y.2 + -p := by
    let r := rate l
    let a := cnnaWaveA k r
    let b := cnnaWaveB k r
    let y := cnnaWaveMode k r x p
    let z := cnnaWaveMode k r y.1 y.2
    have hu : a*a + r*(b*b) = 𝟙 := cnnaWaveCayley_unit k _ (denominator hk)
    have hc : curvature k (rate l) x p = a+a := by
        rw [curvature_eq k l x p hk, two_mul']
        have ha : a = phase l := (ff_foil_angle_cayley_coefficients k l hk).1
        rw [ha]
    have hx : z.1 = (a+a)*y.1 + -((a*a+r*(b*b))*x) :=
        polyCheck_sound (lookup [a,b,r,x,p]) positionCert
    have hp : z.2 = (a+a)*y.2 + -((a*a+r*(b*b))*p) :=
        polyCheck_sound (lookup [a,b,r,x,p]) momentumCert
    rw [hu, one_mul] at hx hp
    rw [hc]
    exact ⟨hx,hp⟩

theorem pulse_position (k l p : QStar) (hk : k*l = 𝟙) :
    let y := cnnaWaveMode k (rate l) 𝟘 p
    (cnnaWaveMode k (rate l) y.1 y.2).1 = curvature k (rate l) 𝟘 p * (twoQ*p) := by
    let y := cnnaWaveMode k (rate l) 𝟘 p
    have hy : y.1 = twoQ*p := by
        change cnnaWaveA k (rate l)*𝟘 + cnnaWaveB k (rate l)*p = _
        rw [mul_zero, zero_add]
        exact congrArg (fun x => x*p) (ff_foil_angle_cayley_coefficients k l hk).2
    have hz := (two_step_from_action k l 𝟘 p hk).1
    change (cnnaWaveMode k (rate l) y.1 y.2).1 = curvature k (rate l) 𝟘 p*y.1 + -𝟘 at hz
    rw [neg_zero, add_zero] at hz
    exact hz.trans (congrArg (fun x => curvature k (rate l) 𝟘 p*x) hy)

theorem pulse_refocus_iff (k l p : QStar) (hk : k*l = 𝟙) (hp : p ≠ 𝟘) :
    let y := cnnaWaveMode k (rate l) 𝟘 p
    (cnnaWaveMode k (rate l) y.1 y.2).1 = 𝟘 ↔ l+l = 𝟙 := by
    dsimp only
    rw [pulse_position k l p hk, curvature_eq k l 𝟘 p hk]
    constructor
    · intro he
      rw [mul_comm _ (twoQ*p)] at he
      have ha := TField.eq_zero_of_mul_eq_zero_left (TField.mul_ne_zero' two_ne_zero' hp) he
      exact CRing.eq_of_add_neg_eq_zero (TField.eq_zero_of_mul_eq_zero_left two_ne_zero' ha)
    · intro he
      rw [phase, he, add_neg_cancel, mul_zero, zero_mul]

theorem resonance_reversal (k l x p : QStar) (hk : k*l = 𝟙) (hl : l+l = 𝟙) :
    let y := cnnaWaveMode k (rate l) x p
    cnnaWaveMode k (rate l) y.1 y.2 = (-x,-p) := by
    obtain ⟨hx,hp⟩ := two_step_from_action k l x p hk
    rw [curvature_eq k l x p hk, phase, hl, add_neg_cancel, mul_zero, zero_mul, zero_add] at hx hp
    exact Prod.ext hx hp

theorem flat_iff_resonance (k l x p : QStar) (hk : k*l = 𝟙) :
    (∀ d, perturbed k (rate l) x p d = perturbed k (rate l) x p 𝟘) ↔ l+l = 𝟙 := by
    constructor
    · intro he
      have hc := (curvature_eq k l x p hk).symm
      unfold curvature at hc
      rw [he 𝟙, add_neg_cancel, mul_zero] at hc
      exact CRing.eq_of_add_neg_eq_zero (TField.eq_zero_of_mul_eq_zero_left two_ne_zero' hc)
    · intro he d
      rw [stationary_remainder k _ x p d (denominator hk), phase_numerator hk,
          phase, he, add_neg_cancel, mul_zero, zero_mul, mul_zero, add_zero]

theorem same_curvature_iff_step (k l k' l' x p x' p' : QStar)
    (hk : k*l = 𝟙) (hk' : k'*l' = 𝟙) :
    curvature k (rate l) x p = curvature k' (rate l') x' p' ↔ k=k' := by
    rw [same_curvature_iff k l k' l' x p x' p' hk hk']
    constructor
    · intro he
      rw [← he] at hk'
      have hn := step_ne_zero (show l*k = 𝟙 by rw [mul_comm, hk])
      apply TField.mul_left_cancel' hn
      rw [mul_comm l k, mul_comm l k', hk, hk']
    · intro he
      rw [← he] at hk'
      exact TField.mul_left_cancel' (step_ne_zero hk) (hk.trans hk'.symm)


private theorem scaled_action (k r x y : QStar) (hk : k ≠ 𝟘) :
    (twoQ*twoQ)*cnnaModeAction k r x y = inv k * p3cvWaveAction k r x y := by
    unfold cnnaModeAction p3cvWaveAction
    dsimp only
    rw [← mul_assoc, TField.mul_inv_cancel' (TField.mul_ne_zero' two_ne_zero' two_ne_zero'),
        one_mul, left_distrib (inv k), mul_neg, ← mul_assoc (inv k),
        ← mul_assoc (inv k), ← mul_assoc (inv k), ← mul_assoc (inv k) k k, TField.inv_mul_cancel' hk, one_mul]

def action (k r x p d : QStar) : QStar :=
    let y := cnnaWaveMode k r x p
    let z := cnnaWaveMode k r y.1 y.2
    cnnaModeAction k r x (y.1+d) + cnnaModeAction k r (y.1+d) z.1

theorem action_gap (k l x p d : QStar) (hk : k*l = 𝟙) :
    let r := rate l
    (twoQ*twoQ)*(action k r x p d + -action k r x p 𝟘) =
        curvature k r x p * (d*d) := by
    dsimp only
    have hu (e : QStar) : (twoQ*twoQ)*action k (rate l) x p e = inv k*perturbed k (rate l) x p e := by
        unfold action perturbed
        dsimp only
        rw [left_distrib, scaled_action _ _ _ _ (step_ne_zero hk),
            scaled_action _ _ _ _ (step_ne_zero hk), left_distrib (inv k)]
    rw [left_distrib, mul_neg, hu d, hu 𝟘, ← mul_neg, ← left_distrib,
        stationary_remainder k _ x p d (denominator hk), add_right_comm, add_neg_cancel, zero_add,
        phase_numerator hk, mul_left_comm (inv k), ← mul_assoc (inv k), ← mul_assoc (inv k),
        TField.inv_mul_cancel' (step_ne_zero hk), one_mul, curvature_eq _ _ _ _ hk, mul_assoc]

theorem pulse_action (k l x p : QStar) (hk : k*l = 𝟙) :
    let r := rate l
    (p3ctWaveIterate k r TreeN.two (𝟘,p)).1*p =
        twoQ*((twoQ*twoQ)*(action k r x p p + -action k r x p 𝟘)) := by
    let y := cnnaWaveMode k (rate l) 𝟘 p
    change (cnnaWaveMode k (rate l) y.1 y.2).1*p = _
    rw [pulse_position k l p hk, action_gap k l x p p hk,
        curvature_eq k l x p hk, curvature_eq k l 𝟘 p hk, mul_assoc, mul_assoc, mul_assoc twoQ p p, mul_left_comm (phase l) twoQ,
        mul_assoc twoQ (phase l)]

theorem embedded_timing_iff (o : CNNAWaveTransportContext) (k l k' l' r s x p : QStar)
    (hk : k*l = 𝟙) (hk' : k'*l' = 𝟙) (hr : r*r = rate l) (hs : s*s = rate l')
    (hs0 : s ≠ 𝟘)
    (hne : omegaHaarCompletion_pair o.p (o.sourceEmbed r (x,p)) (o.sourceEmbed r (x,p)) ≠ 𝟘) :
    let z := CNNAWaveTransportContext.phaseAcross r s x p
    o.transport (o.sourceEmbed r (cnnaWaveMode k (rate l) x p)) =
        o.targetEmbed s (cnnaWaveMode k' (rate l') z.1 z.2) ↔
    curvature k (rate l) x p = curvature k' (rate l') z.1 z.2 ∧ r=s := by
    have ht := o.transport_embedded_wave_iff k k' r s x p hs0 hne
    dsimp only at ht ⊢
    rw [same_curvature_iff_step _ _ _ _ _ _ _ _ hk hk', ← hr, ← hs, ht]
    constructor
    · intro he
      have h₁ : 𝟙+k*k*(r*r) = k := by rw [hr, rate, ff_foil_angle_cayley_den k l hk]
      have h₂ : 𝟙+k'*k'*(s*s) = k' := by rw [hs, rate, ff_foil_angle_cayley_den k' l' hk']
      rw [mul_mul_mul_comm k k r r, he, mul_mul_mul_comm k' s k' s, h₂] at h₁
      rw [h₁] at he
      exact ⟨h₁.symm, TField.mul_left_cancel' (step_ne_zero hk) he⟩
    · intro h
      rw [h.1,h.2]


section Native

open TreeR

local notation "Node" => OmegaNode TreeN.zero
local notation "Carrier" => OmegaHaarNamedEnergyCompletion
local notation "Anchor" => OmegaHaarAnchorIndex
local notation "Pair" => omegaHaarCompletion_pair
local notation "Step" => omegaHaarCompletion_responseStep
local notation "Gen" => omegaHaarCompletion_commutator
local notation "Scale" => omegaHaarCompletion_scale

def state (o : Node) (a d : Anchor) (v : Carrier o) (x p : QStar) : Carrier o :=
    omegaHaarCompletion_add o (Scale o (ofQ p) v) (Scale o (ofQ x) (Gen o a d v))

private def L := PE.var TreeN.zero
private def U := PE.var TreeN.one
private def V := PE.var TreeN.two
private def T := PE.one + PE.one
private def C := (L+L) + -PE.one
private def G := -(V + -(L*U))
private def D := -((PE.one + -L)*V)
private def M := -((PE.one + -L)*(L*U))

private theorem carrierCert :
    polyCheck (P*((T*T)*(L*U) + (-(T*U) + (-(T*V) + U))) +
        X*((T*T)*M + (-(T*PE.zero) + (-(T*D) + G))))
      ((C*P + -(L*(PE.one + -L)*T*X))*U + (C*X+T*P)*G) = true := by decide +kernel

theorem response_step (o : Node) (a d : Anchor) (v : Carrier o) (k l x p : QStar)
    (hv : OmegaHaarAngleMode o a d (ofQ l) v) (hk : k*l = 𝟙) :
    let z := cnnaWaveMode k (rate l) x p
    Step o a d (state o a d v x p) = state o a d v z.1 z.2 := by
    dsimp only
    rw [rate, ff_foil_angle_wave_step k l x p hk]
    apply omegaHaarCompletion_pair_ext o
    intro w
    unfold state
    rw [← omegaHaarCompletion_responseStep_reverseAdjoint o d a w,
        omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_responseStep_reverseAdjoint,
        omegaHaarCompletion_responseStep_reverseAdjoint]
    simp only [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_responseStep_pair_expand, omegaHaarAngleMode_commutator o a d _ v hv,
        omegaHaarCompletion_reminimize_neg, omegaHaarAngleTransverse_projector_zero o a d _ v hv,
        omegaHaarAngleTransverse_projector, omegaHaarCompletion_reminimize_scale,
        omegaHaarAngleMode_product o a d _ v hv, hv.1,
        omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_zero_right,
        ofQ_add, ofQ_mul, ofQ_neg, ofQ_one, neg_zero]
    unfold omegaHaarAngleTransverse
    simp only [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right]
    exact polyCheck_sound (lookup [ofQ l, Pair o w v,
        Pair o w (omegaHaarCompletion_reminimize o d v), ofQ x, ofQ p]) carrierCert


theorem response_orbit (o : Node) (a d : Anchor) (v : Carrier o) (k l x p : QStar)
    (hv : OmegaHaarAngleMode o a d (ofQ l) v) (hk : k*l = 𝟙) (n : TreeN) :
    let z := p3ctWaveIterate k (rate l) n (x,p)
    omegaHaarCompletion_responseIterate o a d n (state o a d v x p) = state o a d v z.1 z.2 := by
    induction n with
    | nil => rfl
    | cons c n ih =>
        cases c
        let z := p3ctWaveIterate k (rate l) n (x,p)
        change Step o a d (omegaHaarCompletion_responseIterate o a d n (state o a d v x p)) =
            state o a d v (cnnaWaveMode k (rate l) z.1 z.2).1 (cnnaWaveMode k (rate l) z.1 z.2).2
        dsimp only at ih
        rw [ih]
        exact response_step o a d v k l z.1 z.2 hv hk

theorem state_energy (o : Node) (a d : Anchor) (v : Carrier o) (l x p : QStar)
    (hv : OmegaHaarAngleMode o a d (ofQ l) v) :
    omegaHaarCompletion_energy o (state o a d v x p) =
        ofQ (p3ctModeEnergy (rate l) (x,p)) * omegaHaarCompletion_energy o v := by
    have hg : Pair o (Gen o a d v) (Gen o a d v) =
            ofQ (rate l) * omegaHaarCompletion_energy o v := by
        rw [omegaHaarCompletion_pair_self, omegaHaarCompletion_commutator_square_energy,
            omegaHaarAngleMode_commutator_square o a d _ v hv, omegaHaarCompletion_pair_scale_right,
            neg_mul, neg_neg, omegaHaarCompletion_pair_self, rate, ofQ_mul, ofQ_add, ofQ_one, ofQ_neg,
            mul_comm (ofQ l)]
    have hb : Pair o v (Gen o a d v) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm, omegaHaarCompletion_commutator_diagonal_zero]
    rw [← omegaHaarCompletion_pair_self o (state o a d v x p)]
    unfold state p3ctModeEnergy
    simp only [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right, hb, hg,
        omegaHaarCompletion_commutator_diagonal_zero, omegaHaarCompletion_pair_self o v,
        ofQ_add, ofQ_mul, mul_zero, zero_add, add_zero]
    rw [right_distrib, mul_assoc (ofQ p), mul_assoc (ofQ (rate l)),
        mul_assoc (ofQ x), mul_left_comm (ofQ (rate l)) (ofQ x),
        mul_left_comm (ofQ (rate l)) (ofQ x)]

theorem adjacent_orbit (o : Node) (b : TreeN) (c : Child (r248Arity b)) (x p : QStar) (n : TreeN) :
    let a := r249Base o b
    let d := r249Deep o b (TreeN.succ b) [c]
    let v := r249Eta o b [c]
    let l := ffGapAdjacent b
    let z := p3ctWaveIterate (inv l) (rate l) n (x,p)
    omegaHaarCompletion_responseIterate o a d n (state o a d v x p) = state o a d v z.1 z.2 ∧
        omegaHaarCompletion_energy o (state o a d v z.1 z.2) = ofQ (p3ctModeEnergy (rate l) (x,p)) := by
    have hk : inv (ffGapAdjacent b)*ffGapAdjacent b = 𝟙 :=
        TField.inv_mul_cancel' (LocalStar.ne_zero_of_pos (p3cy_adjacent_angle_strict b c).1)
    have h := response_orbit o _ _ _ _ (ffGapAdjacent b) x p (p3cy_adjacent_angle_mode o b c) hk n
    dsimp only at h ⊢
    refine ⟨h, ?_⟩
    rw [← h, omegaHaarCompletion_responseIterate_energy, state_energy _ _ _ _ (ffGapAdjacent b) x p
        (p3cy_adjacent_angle_mode o b c), p3cy_adjacent_angle_unit, mul_one]

end Native

theorem adjacent_below_resonance (b : TreeN) :
    ffGapAdjacent b + ffGapAdjacent b < 𝟙 := by
    have hq : twoQ ≤ r249P b := by
        change twoQ ≤ natCast (TreeN.succ (TreeN.succ b))
        have hle : TreeN.PathLE (TreeN.succ (TreeN.succ TreeN.zero)) (TreeN.succ (TreeN.succ b)) :=
            TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le b))
        have he : natCast (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) = twoQ := by
            rw [← natCast_one, ← natCast_add]
            rfl
        rw [← he]
        exact natCast_le hle
    have hq1 : (𝟙 : QStar) < r249P b := lt_of_lt_of_le (lt_add_of_pos_right zero_lt_one) hq
    have hq0 := lt_trans zero_lt_one hq1
    have hn := ne_zero_of_pos hq0
    have hi := inv_pos hq0
    have hlt : inv (r249P b) < 𝟙 := by
        have hle := inv_le_inv zero_lt_one (le_of_lt hq1)
        rw [inv_one] at hle
        apply lt_of_le_of_ne hle
        intro he
        have hh := TField.mul_inv_cancel' hn
        rw [he, mul_one] at hh
        exact ne_of_lt hq1 hh.symm
    have ht : 𝟘 < twoQ := lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one)
    have h₁ := mul_le_mul_of_nonneg_left (le_of_lt ht) (ff_gap_adjacent_le_inv_square b)
    have h₂ := mul_le_mul_of_nonneg_right (le_of_lt (mul_pos hi hi)) hq
    rw [← mul_assoc (r249P b), TField.mul_inv_cancel' hn, one_mul] at h₂
    rw [two_mul'] at h₁
    exact lt_of_le_of_lt (le_trans h₁ h₂) hlt

theorem adjacent_calibrated (b : TreeN) : inv (ffGapAdjacent b) * ffGapAdjacent b = 𝟙 :=
    TField.inv_mul_cancel' (ne_zero_of_pos (p3cy_adjacent_angle_strict b
        ⟨TreeN.zero, TreeN.zero_lt_succ _⟩).1)

theorem adjacent_no_refocus (b : TreeN) (p : QStar) (hp : p ≠ 𝟘) :
    (p3ctWaveIterate (inv (ffGapAdjacent b)) (rate (ffGapAdjacent b)) TreeN.two (𝟘,p)).1 ≠ 𝟘 := by
    intro he
    have hh := pulse_refocus_iff _ _ p (adjacent_calibrated b) hp
    dsimp only at hh
    exact ne_of_lt (adjacent_below_resonance b) (hh.mp he)

theorem adjacent_action_maximum (b : TreeN) (x p d : QStar) (hd : d ≠ 𝟘) :
    let l := ffGapAdjacent b
    action (inv l) (rate l) x p d < action (inv l) (rate l) x p 𝟘 := by
    dsimp only
    have hh := action_gap _ _ x p d (adjacent_calibrated b)
    dsimp only at hh
    rw [curvature_eq _ _ x p (adjacent_calibrated b)] at hh
    have ht : 𝟘 < twoQ := lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one)
    have ha : phase (ffGapAdjacent b) < 𝟘 := by
        have h := add_lt_add_right (-𝟙) (adjacent_below_resonance b)
        rwa [add_neg_cancel] at h
    have hb := neg_lt_neg ha
    rw [neg_zero] at hb
    have hneg := neg_lt_neg (mul_pos (mul_pos ht hb) (mul_self_pos hd))
    rw [mul_neg, neg_mul, neg_neg, neg_zero] at hneg
    intro he
    have hpos := add_le_add_right (-(action (inv (ffGapAdjacent b)) (rate (ffGapAdjacent b)) x p 𝟘)) he
    rw [add_neg_cancel] at hpos
    have hn := mul_nonneg (le_of_lt (mul_pos ht ht)) hpos
    rw [hh] at hn
    exact hneg hn


section Readout

open TreeR

theorem transverse_read (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (v : OmegaHaarNamedEnergyCompletion o) (l x p : QStar)
    (hv : OmegaHaarAngleMode o a d (ofQ l) v) :
    omegaHaarCompletion_pair o (omegaHaarCompletion_commutator o a d v) (state o a d v x p) =
        ofQ (x*rate l)*omegaHaarCompletion_energy o v := by
    unfold state
    rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_commutator_diagonal_zero, mul_zero, zero_add, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_self, omegaHaarCompletion_commutator_square_energy,
        omegaHaarAngleMode_commutator_square o a d _ v hv, omegaHaarCompletion_pair_scale_right,
        neg_mul, neg_neg, omegaHaarCompletion_pair_self, rate, ofQ_mul, ofQ_mul, ofQ_add, ofQ_neg,
        ofQ_one, mul_comm (ofQ l), mul_assoc (ofQ x)]

theorem adjacent_action_read (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (p : QStar) :
    let a := r249Base o b
    let d := r249Deep o b (TreeN.succ b) [c]
    let v := r249Eta o b [c]
    let l := ffGapAdjacent b
    let k := inv l
    let y := omegaHaarCompletion_responseIterate o a d TreeN.two (state o a d v 𝟘 p)
    ofQ p * omegaHaarCompletion_pair o (omegaHaarCompletion_commutator o a d v) y =
        ofQ (twoQ*((twoQ*twoQ)*(action k (rate l) 𝟘 p p + -action k (rate l) 𝟘 p 𝟘)) * rate l) := by
    have h := (adjacent_orbit o b c 𝟘 p TreeN.two).1
    have hp := pulse_action _ _ 𝟘 p (adjacent_calibrated b)
    dsimp only at h hp ⊢
    rw [h, transverse_read o _ _ _ (ffGapAdjacent b) _ _ (p3cy_adjacent_angle_mode o b c),
        p3cy_adjacent_angle_unit, mul_one, ← ofQ_mul, ← mul_assoc, mul_comm p, hp]

theorem adjacent_read_nonzero (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (p : QStar) (hp : p ≠ 𝟘) :
    let a := r249Base o b
    let d := r249Deep o b (TreeN.succ b) [c]
    let v := r249Eta o b [c]
    let y := omegaHaarCompletion_responseIterate o a d TreeN.two (state o a d v 𝟘 p)
    omegaHaarCompletion_pair o (omegaHaarCompletion_commutator o a d v) y ≠ 𝟘 := by
    have h := (adjacent_orbit o b c 𝟘 p TreeN.two).1
    have hl : (𝟘 : QStar) < ffGapAdjacent b ∧ ffGapAdjacent b < 𝟙 := p3cy_adjacent_angle_strict b c
    have hr : (𝟘 : QStar) < 𝟙 + -ffGapAdjacent b := by
        have h₁ := TOField.add_lt_add_right (-ffGapAdjacent b) hl.2
        rwa [add_neg_cancel] at h₁
    have hn : rate (ffGapAdjacent b) ≠ 𝟘 := LocalStar.ne_zero_of_pos (TOField.mul_pos hl.1 hr)
    dsimp only at h ⊢
    rw [h, transverse_read o _ _ _ (ffGapAdjacent b) _ _ (p3cy_adjacent_angle_mode o b c),
        p3cy_adjacent_angle_unit, mul_one, ← ofQ_zero]
    intro he
    exact TField.mul_ne_zero' (adjacent_no_refocus b p hp) hn (ofQ_injective he)

end Readout

end LocalStar.Rootless.ResponseWave

namespace LocalStar.Rootless.ResponseWave
open TreeR

theorem reverse_pulse (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (v : OmegaHaarNamedEnergyCompletion o) (l p : QStar)
    (hv : OmegaHaarAngleMode o a d (ofQ l) v) (n : TreeN) :
    omegaHaarCompletion_responseIterate o d a n (state o a d v 𝟘 p) =
        omegaHaarCompletion_reflection o a (omegaHaarCompletion_responseIterate o a d n (state o a d v 𝟘 p)) := by
    induction n with
    | nil =>
        change state o a d v 𝟘 p = omegaHaarCompletion_reflection o a (state o a d v 𝟘 p)
        rw [state, ofQ_zero, omegaHaarCompletion_scale_zero, omegaHaarCompletion_add_zero]
        exact (omegaHaarAngleMode_reflection o a d (ofQ l) _
            (p3cy_angle_mode_scale o a d (ofQ l) (ofQ p) v hv)).symm
    | cons c n ih =>
        cases c
        change omegaHaarCompletion_responseStep o d a
            (omegaHaarCompletion_responseIterate o d a n (state o a d v 𝟘 p)) =
            omegaHaarCompletion_reflection o a (omegaHaarCompletion_responseStep o a d
            (omegaHaarCompletion_responseIterate o a d n (state o a d v 𝟘 p)))
        rw [ih]
        unfold omegaHaarCompletion_responseStep
        rw [omegaHaarCompletion_reflection_involution, omegaHaarCompletion_reflection_involution]

theorem reverse_transverse (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (v : OmegaHaarNamedEnergyCompletion o) (l p : QStar)
    (hv : OmegaHaarAngleMode o a d (ofQ l) v) (n : TreeN) :
    omegaHaarCompletion_pair o (omegaHaarCompletion_commutator o a d v)
        (omegaHaarCompletion_responseIterate o d a n (state o a d v 𝟘 p)) =
    -omegaHaarCompletion_pair o (omegaHaarCompletion_commutator o a d v)
        (omegaHaarCompletion_responseIterate o a d n (state o a d v 𝟘 p)) := by
    have h := omegaHaarSpectralComplex_reflection_mode o a d 𝟙 (ofQ l) v hv
    unfold omegaHaarSpectralComplex at h
    rw [omegaHaarCompletion_scale_one] at h
    rw [reverse_pulse o a d v l p hv, ← omegaHaarCompletion_reflection_selfAdjoint, h,
        omegaHaarCompletion_pair_neg_left]

end LocalStar.Rootless.ResponseWave
