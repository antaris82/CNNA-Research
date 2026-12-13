import Phase3_0154.ExteriorPacketEntry
import Phase3_0154.ExteriorPackets

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground PolyId
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "G" => omegaHaarCompletion_neg
local notation "B" => omegaHaarCompletion_rebase
local notation "ip" => omegaHaarCompletion_pair
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "q" => fun o => r249Base o TreeN.zero
local notation "l" => fun o => r249Deep o TreeN.zero TreeN.two [c₀,c₀]
local notation "r" => fun o => r249Deep o TreeN.zero TreeN.two [c₀,c₁]
local notation "L" => fun o => r249Profile o TreeN.zero TreeN.two (TreeN.zero_le _) [c₀,c₀]
local notation "U" => fun o => r249Profile o TreeN.zero TreeN.two (TreeN.zero_le _) [c₀,c₁]
local notation "k" => (r248CEnergy TreeN.zero TreeN.two)
local notation "h2" => (inv (𝟙+𝟙) : QStar)
local notation "twoQ" => (𝟙+𝟙 : QStar)
local notation "nt" => (TreeR.ofQ (-twoQ))

def ffEnterTwo (o : N) : List OmegaHaarAnchorIndex := [l o,r o]

private theorem ff_reflect_from_row (o : N) (a : OmegaHaarAnchorIndex) (x y : H o)
    (h : P o a x=y) : R o a x = D o (S o omegaRealTwo y) x := by
    exact congrArg (fun z => D o (S o omegaRealTwo z) x) h

private theorem ff_reflect_dark (o : N) (a : OmegaHaarAnchorIndex) (x : H o)
    (h : P o a x=Z o) : R o a x = G o x :=
    r234_reflection_zero_mode o a x h

private theorem ff_two_entry_columns (o : N) :
    p3exRunCuts o (ffEnterTwo o) (e o [c₀]) = A o (e o [c₀]) (S o nt (L o)) ∧
    p3exRunCuts o (ffEnterTwo o) (e o [c₁]) = A o (e o [c₁]) (S o nt (U o)) := by
    obtain ⟨_,hl,hlr,_,_⟩ := p3ex_quat_left_rows o
    obtain ⟨_,hrl,hr,hrL,_⟩ := p3ex_quat_right_rows o
    constructor
    · change R o (r o) (R o (l o) (e o [c₀])) = _
      rw [ff_reflect_from_row o _ _ _ hl]
      apply omegaHaarCompletion_pair_ext o
      intro w
      rw [omegaHaarCompletion_pair_reflection_right]
      simp only [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hrL,hrl,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_add_right,TreeR.ofQ_neg,omegaRealTwo,mul_zero,neg_zero,zero_add]
      rw [neg_sub',TreeR.ofQ_add,TreeR.ofQ_one,neg_mul]
    · change R o (r o) (R o (l o) (e o [c₁])) = _
      rw [ff_reflect_dark o _ _ hlr]
      apply omegaHaarCompletion_pair_ext o
      intro w
      rw [omegaHaarCompletion_pair_reflection_right]
      simp only [omegaHaarCompletion_reminimize_neg,hr,omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        TreeR.ofQ_neg,omegaRealTwo,mul_neg,neg_neg]
      rw [TreeR.ofQ_add,TreeR.ofQ_one,neg_mul,add_comm]

def ffEntryResidual (o : N) (x : H o) : H o := D o x (P o (q o) x)

private theorem ff_residual_pair (o : N) (x y : H o) :
    ip o (ffEntryResidual o x) y = ip o x y + -ip o x (P o (q o) y) := by
    rw [ffEntryResidual,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_reminimize_selfAdjoint]

private theorem ff_residual_annihilates (o : N) (x y : H o)
    (hy : P o (q o) y=y) : ip o (ffEntryResidual o x) y = 𝟘 := by
    rw [ff_residual_pair,hy,add_neg_cancel]

private theorem ff_real_pair_left_read (o : N) (y : H o) :
    ip o (L o) y = ip o (L o) (P o (l o) y) := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,r249_profile_fixed]

private theorem ff_real_pair_right_read (o : N) (y : H o) :
    ip o (U o) y = ip o (U o) (P o (r o) y) := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,r249_profile_fixed]

private theorem ff_qeq {x y : QStar} (h : @decide (x=y) (decEqK x y) = true) : x=y :=
    of_decide_eq_true (inst := decEqK _ _) h

private def ffDiag : QStar := k + -((k*h2)*(h2*k)+k*k)

private def ffCross : QStar := -((k*(-h2))*(h2*k))

private theorem ff_gramDiagR :
    k + -((k*(-h2))*((-h2)*k)+k*k) = ffDiag := by
    unfold ffDiag
    rw [mul_neg,neg_mul,neg_mul,mul_neg,neg_neg]

private theorem ff_gramCrossR :
    -((k*h2)*((-h2)*k)) = ffCross := by
    unfold ffCross
    simp only [neg_mul,mul_neg,neg_neg]

private theorem ff_left_residual_rows (o : N) :
    ip o (ffEntryResidual o (L o)) (L o) = TreeR.ofQ (ffDiag) ∧
    ip o (ffEntryResidual o (L o)) (U o) = TreeR.ofQ (ffCross) := by
    obtain ⟨q0,q1,q2,_,q4⟩ := p3ex_quat_left_rows o
    obtain ⟨pl,pr⟩ := p3ex_base_rows o
    have selfL := r249_profile_self o TreeN.zero TreeN.two (TreeN.zero_le _) [c₀,c₀]
    constructor
    · rw [ff_residual_pair,pl,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        ff_real_pair_left_read o (e o []),q0,ff_real_pair_left_read o (e o [c₀]),q1,
        omegaHaarCompletion_pair_scale_right,selfL,
        ← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_add,← TreeR.ofQ_neg,
        ← TreeR.ofQ_add,ffDiag]
    · rw [ff_residual_pair,pr,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        ff_real_pair_left_read o (U o),q4,
        ff_real_pair_left_read o (e o []),q0,ff_real_pair_left_read o (e o [c₁]),q2,
        omegaHaarCompletion_pair_scale_right,selfL,omegaHaarCompletion_pair_zero_right,
        mul_zero,add_zero,zero_add,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_neg,ffCross]

private theorem ff_right_residual_rows (o : N) :
    ip o (ffEntryResidual o (U o)) (L o) = TreeR.ofQ (ffCross) ∧
    ip o (ffEntryResidual o (U o)) (U o) = TreeR.ofQ (ffDiag) := by
    obtain ⟨q0,q1,q2,q3,_⟩ := p3ex_quat_right_rows o
    obtain ⟨pl,pr⟩ := p3ex_base_rows o
    have selfR := r249_profile_self o TreeN.zero TreeN.two (TreeN.zero_le _) [c₀,c₁]
    constructor
    · rw [ff_residual_pair,pl,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        ff_real_pair_right_read o (L o),q3,
        ff_real_pair_right_read o (e o []),q0,ff_real_pair_right_read o (e o [c₀]),q1,
        omegaHaarCompletion_pair_scale_right,selfR,omegaHaarCompletion_pair_zero_right,
        mul_zero,add_zero,zero_add,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_neg,ff_gramCrossR]
    · rw [ff_residual_pair,pr,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        ff_real_pair_right_read o (e o []),q0,ff_real_pair_right_read o (e o [c₁]),q2,
        omegaHaarCompletion_pair_scale_right,selfR,
        ← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_add,← TreeR.ofQ_neg,
        ← TreeR.ofQ_add,ff_gramDiagR]

private theorem ff_scaled_diag_poly (n t u h : QStar) :
    (((n*t)*(n*t))*(u+-(((u*h)*(h*u))+(u*u)))) = (((((n*u)*n)*t)*t)+-(((((n*u)*(n*u))*(t*h))*(t*h))+(((n*u)*(n*u))*(t*t)))) := by
    have hc : polyCheck ((((PE.var TreeN.zero) * (PE.var (TreeN.succ TreeN.zero))) * ((PE.var TreeN.zero) * (PE.var (TreeN.succ TreeN.zero)))) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + (-((((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) + ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))))) ((((((PE.var TreeN.zero) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) * (PE.var TreeN.zero)) * (PE.var (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ TreeN.zero))) + (-((((((PE.var TreeN.zero) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) * ((PE.var TreeN.zero) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) * ((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) * ((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) + ((((PE.var TreeN.zero) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) * ((PE.var TreeN.zero) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) * ((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ TreeN.zero))))))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [n,t,u,h]) hc

private theorem ff_scaled_cross_poly (n t u h : QStar) :
    (((n*t)*(n*t))*(-((u*(-h))*(h*u)))) = ((((n*u)*(n*u))*(t*h))*(t*h)) := by
    have hc : polyCheck ((((PE.var TreeN.zero) * (PE.var (TreeN.succ TreeN.zero))) * ((PE.var TreeN.zero) * (PE.var (TreeN.succ TreeN.zero)))) * (-(((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))) (((((PE.var TreeN.zero) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) * ((PE.var TreeN.zero) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) * ((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) * ((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [n,t,u,h]) hc

private theorem ff_linear_row_poly (p a b t d c : TreeR QStar) :
    (p*((a*(t*d))+(b*(t*c)))) = ((a*(p*(t*d)))+(b*(p*(t*c)))) := by
    have hc : polyCheck ((PE.var TreeN.zero) * (((PE.var (TreeN.succ TreeN.zero)) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) + ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) (((PE.var (TreeN.succ TreeN.zero)) * ((PE.var TreeN.zero) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) + ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * ((PE.var TreeN.zero) * ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) * (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [p,a,b,t,d,c]) hc

private theorem ff_elim_row_poly (a b n : TreeR QStar) :
    ((n*((a*n)+b))+-((b*n)+a)) = ((a*(n*n))+-a) := by
    have hc : polyCheck (((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (((PE.var TreeN.zero) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) + (PE.var (TreeN.succ TreeN.zero)))) + (-(((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) + (PE.var TreeN.zero)))) (((PE.var TreeN.zero) * ((PE.var (TreeN.succ (TreeN.succ TreeN.zero))) * (PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) + (-(PE.var TreeN.zero))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,n]) hc

private theorem ff_elim_finish_poly (a n : TreeR QStar) :
    ((a*(n*n))+-a) = (a*((n*n)+-𝟙)) := by
    have hc : polyCheck (((PE.var TreeN.zero) * ((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ TreeN.zero)))) + (-(PE.var TreeN.zero))) ((PE.var TreeN.zero) * (((PE.var (TreeN.succ TreeN.zero)) * (PE.var (TreeN.succ TreeN.zero))) + (-PE.one))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,n]) hc


local notation "sixQ" => ((twoQ+𝟙)*twoQ)
local notation "denQ" => ((sixQ*twoQ)*(sixQ*twoQ))
local notation "nineteenQ" => (((sixQ*twoQ)*twoQ)+ -(𝟙+(twoQ*twoQ)))

private theorem ff_two_ne_zero : twoQ ≠ 𝟘 := by
    have hh : twoQ = (natCast TreeN.two : QStar) := ff_qeq rfl
    rw [hh]
    exact TField.natCast_succ_ne_zero TreeN.one

private theorem ff_six_times_k : sixQ*k=𝟙 := by
    have hs : sixQ = (natCast (TreeN.succ (TreeN.succ (TreeN.succ
        (TreeN.succ (TreeN.succ TreeN.one))))):QStar) := ff_qeq rfl
    rw [p3ex_quaternary_profile_energy, ← hs]
    exact mul_inv_cancel' ffSix_ne_zero

private theorem ff_scaleDiag : denQ*ffDiag = nineteenQ := by
    rw [ffDiag,ff_scaled_diag_poly,ff_six_times_k,mul_inv_cancel' ff_two_ne_zero,one_mul,one_mul,one_mul,one_mul,one_mul]

private theorem ff_scaleCross : denQ*ffCross = 𝟙 := by
    rw [ffCross,ff_scaled_cross_poly,ff_six_times_k,mul_inv_cancel' ff_two_ne_zero,mul_one,mul_one,mul_one]

private def ffRescale : TreeR QStar := TreeR.ofQ (denQ * inv (-twoQ))

private theorem ff_negTwo_ne_zero : -twoQ ≠ (𝟘 : QStar) := by
    intro hz
    have h := congrArg (fun z : QStar => -z) hz
    rw [neg_neg,neg_zero] at h
    exact ff_two_ne_zero h

private theorem ff_rescale_unfold (g : QStar) :
    ffRescale * (nt * TreeR.ofQ g) = TreeR.ofQ (denQ*g) := by
    rw [ffRescale,← TreeR.ofQ_mul,← TreeR.ofQ_mul,mul_assoc,mul_assoc,← mul_assoc (inv (-twoQ)) (-twoQ),
        inv_mul_cancel' ff_negTwo_ne_zero,one_mul,← mul_assoc]

def ffEnterPacket (o : N) (a b : TreeR QStar) : H o :=
    A o (S o a (e o [c₀])) (S o b (e o [c₁]))

theorem ff_two_entry_reads (o : N) (a b : TreeR QStar) :
    let y := p3exRunCuts o (ffEnterTwo o) (ffEnterPacket o a b)
    ffRescale * ip o (ffEntryResidual o (L o)) y = a*(TreeR.ofQ nineteenQ)+b ∧
    ffRescale * ip o (ffEntryResidual o (U o)) y = b*(TreeR.ofQ nineteenQ)+a := by
    obtain ⟨hl,hr⟩ := ff_two_entry_columns o
    obtain ⟨gll,glr⟩ := ff_left_residual_rows o
    obtain ⟨grl,grr⟩ := ff_right_residual_rows o
    have hc (z : H o) (w : R248Word TreeN.zero) :
        ip o (ffEntryResidual o z) (e o w) = 𝟘 :=
      ff_residual_annihilates o z _ (p3da_binary_mode_fixed o w)
    dsimp only [ffEnterPacket]
    rw [ff_run_add,ff_run_scale,ff_run_scale,hl,hr]
    constructor
    · simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hc,zero_add,gll,glr]
      rw [ff_linear_row_poly,ff_rescale_unfold,ff_rescale_unfold,ff_scaleDiag,ff_scaleCross,
        TreeR.ofQ_one,mul_one]
    · simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hc,zero_add,grl,grr]
      rw [ff_linear_row_poly,ff_rescale_unfold,ff_rescale_unfold,ff_scaleDiag,ff_scaleCross,
        TreeR.ofQ_one,mul_one,add_comm]

private def ffEntryDet : QStar := (nineteenQ*nineteenQ)+ -𝟙
set_option maxRecDepth 4096 in
private theorem ff_entry_det_ne_zero : ffEntryDet ≠ 𝟘 := by
    exact of_decide_eq_false (inst := decEqK _ _) rfl

private theorem ff_det_embed :
    (TreeR.ofQ nineteenQ * TreeR.ofQ nineteenQ) + -(𝟙 : TreeR QStar) =
      TreeR.ofQ ffEntryDet := by
    rw [ffEntryDet,← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_mul,← TreeR.ofQ_add]

def ffLeftEntryRead (o : N) (y : H o) : TreeR QStar :=
    ffRescale * ip o (ffEntryResidual o (L o)) y

def ffRightEntryRead (o : N) (y : H o) : TreeR QStar :=
    ffRescale * ip o (ffEntryResidual o (U o)) y

def ffDecodeEntry (o : N) (y : H o) : TreeR QStar × TreeR QStar :=
    let a := ffLeftEntryRead o y
    let b := ffRightEntryRead o y
    let d := TreeR.ofQ (inv ffEntryDet)
    let n := TreeR.ofQ nineteenQ
    (d*(n*a+ -b),d*(n*b+ -a))

private theorem ff_decode_row (a b : TreeR QStar) :
    TreeR.ofQ (inv ffEntryDet) *
      (TreeR.ofQ nineteenQ * (a*TreeR.ofQ nineteenQ+b) + -(b*TreeR.ofQ nineteenQ+a)) = a := by
    rw [ff_elim_row_poly,ff_elim_finish_poly,ff_det_embed,mul_comm a _,← mul_assoc,
        ← TreeR.ofQ_mul,inv_mul_cancel' ff_entry_det_ne_zero,TreeR.ofQ_one,one_mul]

theorem ff_two_entry_decode (o : N) (a b : TreeR QStar) :
    ffDecodeEntry o (p3exRunCuts o (ffEnterTwo o) (ffEnterPacket o a b)) = (a,b) := by
    obtain ⟨hl,hr⟩ := ff_two_entry_reads o a b
    change ffLeftEntryRead o _ = _ at hl
    change ffRightEntryRead o _ = _ at hr
    rw [ffDecodeEntry,hl,hr,ff_decode_row,ff_decode_row]

theorem ff_two_entry_not_in_binary (o : N) (a b : TreeR QStar)
    (h : a ≠ 𝟘 ∨ b ≠ 𝟘) :
    let y := p3exRunCuts o (ffEnterTwo o) (ffEnterPacket o a b)
    P o (q o) y ≠ y := by
    dsimp only
    intro hy
    have hr := ff_two_entry_decode o a b
    simp only [ffDecodeEntry,ffLeftEntryRead,ffRightEntryRead,ff_residual_annihilates o _ _ hy,
      mul_zero,neg_zero,add_zero] at hr
    have hab := Prod.mk.inj hr
    rcases h with ha | hb
    · exact ha hab.1.symm
    · exact hb hab.2.symm

theorem ff_two_entry_not_in_binary_at_pin (p o : N) (a b : TreeR QStar)
    (h : a ≠ 𝟘 ∨ b ≠ 𝟘) :
    let y := p3exRunCuts p (ffEnterTwo o) (B o p (ffEnterPacket o a b))
    P p (q o) y ≠ y := by
    change P p (q o) (p3exRunCuts p _ (B o p _)) ≠ p3exRunCuts p _ (B o p _)
    rw [← p3ex_run_rebase,← omegaHaarCompletion_reminimize_rebase]
    intro he
    have ht := congrArg (B p o) he
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_comp,
      omegaHaarCompletion_rebase_id,omegaHaarCompletion_rebase_id] at ht
    exact ff_two_entry_not_in_binary o a b h ht

theorem ff_enter_two_length (o : N) : LocalStar.countL (ffEnterTwo o) = TreeN.two := rfl

theorem ff_pair_last_letter_obstruction (p o : N) (d : TreeN) (w v π : W)
    (h : ffIncomparable w v) (x₀ x₁ : H p)
    (h₀ : R p (r249Deep o TreeN.zero d π) x₀ = ffModeAt p o w)
    (h₁ : R p (r249Deep o TreeN.zero d π) x₁ = ffModeAt p o v) :
    ∃ i : Bool,
      let x := if i then x₁ else x₀
      P p (r249Deep o TreeN.zero TreeN.zero []) x = x := by
    obtain ⟨i,hi⟩ := ff_pair_not_both_exit p o d w v π h
    let rr := R p (r249Deep o TreeN.zero d π)
    refine ⟨i,?_⟩
    cases i
    · change P p (r249Deep o TreeN.zero TreeN.zero []) (rr (ffModeAt p o w)) =
          rr (ffModeAt p o w) at hi
      rw [← h₀] at hi
      exact (by
        change P p (r249Deep o TreeN.zero TreeN.zero []) x₀=x₀
        have hx := omegaHaarCompletion_reflection_involution p (r249Deep o TreeN.zero d π) x₀
        change rr (rr x₀) = x₀ at hx
        rw [hx] at hi
        exact hi)
    · change P p (r249Deep o TreeN.zero TreeN.zero []) (rr (ffModeAt p o v)) =
          rr (ffModeAt p o v) at hi
      rw [← h₁] at hi
      exact (by
        change P p (r249Deep o TreeN.zero TreeN.zero []) x₁=x₁
        have hx := omegaHaarCompletion_reflection_involution p (r249Deep o TreeN.zero d π) x₁
        change rr (rr x₁) = x₁ at hx
        rw [hx] at hi
        exact hi)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_two_entry_reads
#print axioms LocalStar.Rootless.ff_two_entry_decode
#print axioms LocalStar.Rootless.ff_two_entry_not_in_binary
#print axioms LocalStar.Rootless.ff_two_entry_not_in_binary_at_pin
#print axioms LocalStar.Rootless.ff_enter_two_length

#print axioms LocalStar.Rootless.ff_pair_last_letter_obstruction
