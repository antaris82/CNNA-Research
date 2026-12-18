import Phase3_0212.CL112Hull
import Phase3_0167.GenesisRegionalFeedback
-- CL-112 (claim 309f06209b0b496791b4d615b33cea0a): accepted candidate file candidates/CL-112/309f06209b0b496791b4d615b33cea0a/CL112Channel.lean, body verbatim; integrated as native module Phase3_0212.CL112Channel; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "V" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "M" => V → V → QStar

def gf112Sign (x : Bool) : QStar := if x then -𝟙 else 𝟙

def gf112Keep (x y : Bool) : QStar := if x = y then 𝟙 else 𝟘

private theorem gf112_poly_eq (c : QStar) : (𝟙+c)+(𝟙+ -c) = 𝟙+𝟙 := by
    let x := PE.var TreeN.zero
    have hc : polyCheck ((PE.one+x)+(PE.one+ -x)) (PE.one+PE.one) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c]) hc

private theorem gf112_poly_ne (c : QStar) : (𝟙+c)+ -(𝟙+ -c) = c+c := by
    let x := PE.var TreeN.zero
    have hc : polyCheck ((PE.one+x)+ -(PE.one+ -x)) (x+x) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c]) hc

theorem gf112_sign_mix_twice (c : QStar) (x y : Bool) :
    (𝟙+c)+(𝟙+ -c)*gf112Sign x*gf112Sign y =
        (if x = y then 𝟙 else c)+(if x = y then 𝟙 else c) := by
    cases x <;> cases y <;>
      simp only [gf112Sign,ite_true,ite_false,Bool.false_eq_true,
        Bool.true_eq_false,mul_one,mul_neg,neg_neg,
        gf112_poly_eq,gf112_poly_ne]

theorem gf112_cut_mix (c : QStar) (x y : Bool) :
    c + (𝟙 + -c) * gf112Keep x y = if x = y then 𝟙 else c := by
    by_cases h : x = y
    · rw [gf112Keep, ite_eq_left h, ite_eq_left h, mul_one, add_comm c,
        add_assoc, neg_add_cancel, add_zero]
    · rw [gf112Keep, ite_eq_right h, ite_eq_right h, mul_zero, add_zero]

private theorem gf112_factor_side (c : QStar) (x y : V) (e : E) :
    gf112Factor c x y e = if gf112Side e x = gf112Side e y then 𝟙 else c := by
    unfold gf112Factor gf112Apart
    by_cases h : gf112Side e x = gf112Side e y
    · rw [ite_eq_left h, decide_eq_false (fun hn => hn h)]
      rfl
    · rw [ite_eq_right h, decide_eq_true h]
      rfl

def gf112CutChannel (c : QStar) (e : E) (u : M) : M :=
    fun x y => gf112Factor c x y e * u x y

theorem gf112_cut_channel_instrument (c : QStar) (e : E) (u : M) (x y : V) :
    gf112CutChannel c e u x y =
        c*u x y + (𝟙 + -c)*(gf112Keep (gf112Side e x) (gf112Side e y) * u x y) := by
    unfold gf112CutChannel
    rw [gf112_factor_side, ← gf112_cut_mix, right_distrib, mul_assoc]

theorem gf112_cut_channel_signs (c : QStar) (e : E) (u : M) (x y : V) :
    let k := gf112CutChannel c e u x y
    (𝟙+𝟙)*k = ((𝟙+c)+(𝟙+ -c)*gf112Sign (gf112Side e x)*gf112Sign (gf112Side e y))*u x y := by
    dsimp only
    unfold gf112CutChannel
    rw [gf112_sign_mix_twice, gf112_factor_side, right_distrib (𝟙 : QStar),
        one_mul, right_distrib]

def gf112HullChannel (a : V) (B : List V) (c : QStar) (u : M) : M :=
    fun x y => gf112Product c x y (omegaComputedTerminalHullEdges a B) * u x y

theorem gf112_diagonal_fixed (a : V) (B : List V) (ha : InL a B)
    (c : QStar) (u : M) (x : V) (hx : InL x B) :
    gf112HullChannel a B c u x x = u x x := by
    unfold gf112HullChannel
    rw [gf112_hull_product c a B ha x x hx hx, omegaComputedDistance_self_zero]
    exact one_mul _

theorem gf112_trace_fixed (a : V) (B : List V) (ha : InL a B)
    (c : QStar) (u : M) :
    sumL B (fun x => gf112HullChannel a B c u x x) = sumL B (fun x => u x x) :=
    sumL_congr (fun x hx => gf112_diagonal_fixed a B ha c u x hx)

theorem gf112_pow_mul (a b : QStar) (n : TreeN) :
    gf112Pow (a*b) n = gf112Pow a n * gf112Pow b n := by
    induction n with
    | nil => exact (one_mul _).symm
    | cons u n ih =>
        cases u
        change gf112Pow (a*b) (TreeN.succ n) =
            gf112Pow a (TreeN.succ n) * gf112Pow b (TreeN.succ n)
        rw [gf112_pow_succ, gf112_pow_succ, gf112_pow_succ, ih, mul_mul_mul_comm]

theorem gf112_channel_mul (a : V) (B : List V) (ha : InL a B)
    (c d : QStar) (u : M) (x y : V) (hx : InL x B) (hy : InL y B) :
    gf112HullChannel a B c (gf112HullChannel a B d u) x y =
        gf112HullChannel a B (c*d) u x y := by
    unfold gf112HullChannel
    simp only [gf112_hull_product _ a B ha x y hx hy, gf112_pow_mul, mul_assoc]

theorem gf112_channel_full (a : V) (B : List V) (ha : InL a B)
    (u : M) (x y : V) (hx : InL x B) (hy : InL y B) :
    gf112HullChannel a B 𝟘 u x y = if x = y then u x y else 𝟘 := by
    unfold gf112HullChannel
    rw [gf112_full_dephase a B ha x y hx hy]
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left h, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]

def gf112CutRead (e : E) (b : Bool) (x : V) : QStar :=
    gf112Keep (gf112Side e x) b

theorem gf112_cut_read_resolution (e : E) (x : V) :
    gf112CutRead e false x + gf112CutRead e true x = 𝟙 := by
    unfold gf112CutRead gf112Keep
    cases hb : gf112Side e x
    · rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, add_zero]
    · rw [ite_eq_right (Ne.symm Bool.false_ne_true), ite_eq_left rfl, zero_add]

theorem gf112_cut_read_disjoint (e : E) (x : V) :
    gf112CutRead e false x * gf112CutRead e true x = 𝟘 := by
    unfold gf112CutRead gf112Keep
    cases hb : gf112Side e x
    · rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_zero]
    · rw [ite_eq_right (Ne.symm Bool.false_ne_true), ite_eq_left rfl, zero_mul]

theorem gf112_cut_distinguishes (e : E) (x y : V)
    (h : omegaEdgeSeparatesTerminals e.1 e.2 x y) :
    gf112CutRead e (gf112Side e x) x = 𝟙 ∧
        gf112CutRead e (gf112Side e x) y = 𝟘 := by
    unfold gf112CutRead gf112Keep
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm ((gf112_side_diff_iff e x y).mpr h))]
    exact ⟨rfl,rfl⟩

theorem gf112_half_sign_blind (e : E) (x : V) :
    inv (𝟙+𝟙) * (gf112Sign (gf112Side e x) * gf112Sign (gf112Side e x)) =
        inv ((𝟙 : QStar)+𝟙) := by
    unfold gf112Sign
    cases hb : gf112Side e x
    · rw [ite_eq_right Bool.false_ne_true, one_mul, mul_one]
    · rw [ite_eq_left rfl, neg_mul_neg, one_mul, mul_one]

end LocalStar.Rootless
