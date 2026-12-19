import Phase3_0220.CL218NativeCompoundCoordinates
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): accepted candidate file candidates/CL-218/4d64e23acefe43698f096e6daa81f780/NativeCompoundGram.lean, body verbatim; integrated as native module Phase3_0220.CL218NativeCompoundGram; import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeCompoundGram
open CollectiveSpectrum NativeCompoundCoordinates NativeCompoundClosure NativeCompoundCouplings NativeCompoundFrame

set_option maxHeartbeats 600000

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_rebase
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add

structure Gram (p : N) (w r y z : H p) (ell q μ : F) : Prop where
  ww : B p w w = 𝟙
  wr : B p w r = ell
  rr : B p r r = ell
  wy : B p w y = q
  ry : B p r y = q
  yy : B p y y = q
  wz : B p w z = μ*q
  rz : B p r z = μ*q
  yz : B p y z = μ*q
  zz : B p z z = μ*q

theorem actual_gram (p : N) (b d m : TreeN) (hd : TreeN.PathLT b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) :
    let w := r249Eta p b [c]
    let r := p3bPathProjection p b d [c]
    let y := StarOverlap.visible p b d (TreeN.le_of_lt hd) c
    let z := middleProject p b d m c y
    let ell := ofQ (r249Lambda b d (Word.depth [c]))
    let rho := ofQ (r249M b * inv (r249P b))
    let μ := ofQ (StarCompression.gain d m)
    Gram p w r y z ell (rho*ell) μ := by
  let a := r249Base p b
  let e := r249Deep p b d [c]
  let w := r249Eta p b [c]
  let r := p3bPathProjection p b d [c]
  let hd₀ := TreeN.le_of_lt hd
  let hm₀ := TreeN.le_of_lt hm
  let y := StarOverlap.visible p b d hd₀ c
  let z := middleProject p b d m c y
  let v := omegaStep TreeN.zero p c.idx
  let ell := ofQ (r249Lambda b d (Word.depth [c]))
  let rho := ofQ (r249M b * inv (r249P b))
  let μ := ofQ (StarCompression.gain d m)
  have Hw : B p w w = 𝟙 := by
    unfold w
    rw [r249_eta_cons]
    change B p (A p (S p _ (omegaHaarCompletion_zero p)) (r249Eval p b [] c))
      (A p (S p _ (omegaHaarCompletion_zero p)) (r249Eval p b [] c)) = 𝟙
    rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add,r249_eval_unit]
  have ha := r249_eta_angleMode p b d hd₀ [c]
  have he := ha.2
  unfold omegaHaarAngle at he
  rw [ha.1] at he
  have Hwr : B p w r = ell := by
    calc
      _ = B p (P p a w) r := congrArg (fun x => B p x r) ha.1.symm
      _ = B p w (P p a r) := omegaHaarCompletion_reminimize_selfAdjoint p a w r
      _ = _ := by
        change B p w (P p a (P p e w)) = _
        rw [he,omegaHaarCompletion_pair_scale_right,Hw,mul_one]
  have Hrr : B p r r = ell := by
    calc
      _ = B p w (P p e r) := omegaHaarCompletion_reminimize_selfAdjoint p e w r
      _ = _ := by unfold r p3bPathProjection; rw [omegaHaarCompletion_reminimize_idem]; exact Hwr
  have hy : P p e y = y := (sector_visible_original p b d m hd₀ hm₀ c).1
  have hz : P p e z = S p μ y := (sector_visible_original p b d m hd₀ hm₀ c).2
  have Hyy : B p y y = rho*ell := by
    rw [show B p y y = rho*B p r r from StarOverlap.visible_fraction p b d hd₀ c,Hrr]
  have Hry : B p r y = rho*ell := by
    have hh := visible_residual_pair_zero p b d hd₀ c
    change B p (D p r y) y = 𝟘 at hh
    rw [omegaHaarCompletion_pair_difference_left] at hh
    exact (eq_of_add_neg_eq_zero hh).trans Hyy
  have Hwy : B p w y = rho*ell := by
    calc
      _ = B p w (P p e y) := congrArg (B p w) hy.symm
      _ = _ := (omegaHaarCompletion_reminimize_selfAdjoint p e w y).symm.trans Hry
  have Hyz : B p y z = μ*(rho*ell) := by
    calc
      _ = B p (P p e y) z := congrArg (fun s => B p s z) hy.symm
      _ = B p y (P p e z) := omegaHaarCompletion_reminimize_selfAdjoint p e y z
      _ = _ := by rw [(sector_visible_original p b d m hd₀ hm₀ c).2,
          omegaHaarCompletion_pair_scale_right,Hyy]
  have Hrz : B p r z = μ*(rho*ell) := by
    calc
      _ = B p w (P p e z) := omegaHaarCompletion_reminimize_selfAdjoint p e w z
      _ = _ := by rw [(sector_visible_original p b d m hd₀ hm₀ c).2,
          omegaHaarCompletion_pair_scale_right,Hwy]
  have Hzz : B p z z = μ*(rho*ell) := by
    rw [← r252_rebase_pair p v]
    unfold z middleProject
    dsimp only
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,
      StarCompression.star_pair,StarCompression.star_idem]
    rw [← r252_rebase_pair v p,omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
    exact Hyz
  have Hwz : B p w z = μ*(rho*ell) := by
    have h := NativeStarReturn.hidden_child_star_read_zero p b d m hd₀ hm c
    have Hdiff : B p (D p w r) z = 𝟘 := by
      rw [← r252_rebase_pair p v]
      unfold z middleProject
      dsimp only
      rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,← StarCompression.star_pair]
      have hY := (middle_visible_modal p b d m hd₀ hm₀ c).1
      change B v (StarCompression.star v d m (R p v (D p w r))) (R p v y) = 𝟘
      rw [← hY,← omegaHaarCompletion_reminimize_selfAdjoint, h,omegaHaarCompletion_pair_zero_left]
    rw [omegaHaarCompletion_pair_difference_left] at Hdiff
    exact (eq_of_add_neg_eq_zero Hdiff).trans Hrz
  exact ⟨Hw,Hwr,Hrr,Hwy,Hry,Hyy,Hwz,Hrz,Hyz,Hzz⟩

private theorem factor_nonzero (a b : F) (h : a*b = 𝟘) (hb : b ≠ 𝟘) : a = 𝟘 :=
  TreeR.eq_of_not_not_eq (fun ha => TreeR.mul_ne_zero' ha hb h)

private theorem test_zero (p : N) (u v y z t : H p) (ξ : Col F) (h : write4 p u v y z ξ =
    omegaHaarCompletion_zero p) :
    (ξ.r * B p t u + ξ.x * B p t v) + (ξ.b * B p t y + ξ.y * B p t z) = 𝟘 := by
  have hh := congrArg (B p t) h
  unfold write4 write2 at hh
  repeat rw [omegaHaarCompletion_pair_add_right] at hh
  repeat rw [omegaHaarCompletion_pair_scale_right] at hh
  rw [omegaHaarCompletion_pair_zero_right] at hh
  exact hh

theorem coordinates_zero (p : N) (w r y z : H p) (l q m : F) (G : Gram p w r y z l q m)
    (h₁ : 𝟙+ -l ≠ 𝟘) (h₂ : l+ -q ≠ 𝟘) (h₃ : q ≠ 𝟘)
    (h₄ : m+ -𝟙 ≠ 𝟘) (h₅ : m ≠ 𝟘)
    (ξ : Col F) (h : write4 p w r y z ξ = omegaHaarCompletion_zero p) :
    ξ = ⟨𝟘,𝟘,𝟘,𝟘⟩ := by
  have sym (x y : H p) (a : F) (ha : B p x y = a) : B p y x = a :=
    (omegaHaarCompletion_pair_comm p y x).trans ha
  have Z₄ : ξ.y = 𝟘 := by
    have htest := test_zero p w r y z (D p (S p m y) z) ξ h
    repeat rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left] at htest
    rw [sym _ _ _ G.wy,sym _ _ _ G.wz,sym _ _ _ G.ry,sym _ _ _ G.rz,
      G.yy,sym _ _ _ G.yz,G.yz,G.zz,add_neg_cancel] at htest
    simp only [mul_zero,zero_add] at htest
    have hc : m*(m*q) + -(m*q) = (m+ -𝟙)*(m*q) := by rw [right_distrib,neg_mul,one_mul]
    rw [hc] at htest
    exact factor_nonzero _ _ htest (TreeR.mul_ne_zero' h₄ (TreeR.mul_ne_zero' h₅ h₃))
  have Z₁ : ξ.r = 𝟘 := by
    have htest := test_zero p w r y z (D p w r) ξ h
    repeat rw [omegaHaarCompletion_pair_difference_left] at htest
    rw [G.ww,sym _ _ _ G.wr,G.wr,G.rr,G.wy,G.ry,G.wz,G.rz,
      add_neg_cancel,add_neg_cancel,add_neg_cancel,mul_zero,mul_zero,mul_zero,
      add_zero,zero_add,add_zero] at htest
    exact factor_nonzero _ _ htest h₁
  have Z₂ : ξ.x = 𝟘 := by
    have htest := test_zero p w r y z (D p r y) ξ h
    repeat rw [omegaHaarCompletion_pair_difference_left] at htest
    rw [Z₁,Z₄,zero_mul,zero_mul,G.rr,sym _ _ _ G.ry,G.ry,G.yy,
      add_neg_cancel,mul_zero,zero_add,add_zero,add_zero] at htest
    exact factor_nonzero _ _ htest h₂
  have Z₃ : ξ.b = 𝟘 := by
    have htest := test_zero p w r y z y ξ h
    rw [Z₁,Z₂,Z₄,zero_mul,zero_mul,zero_mul,zero_add,zero_add,add_zero,G.yy] at htest
    exact factor_nonzero _ _ htest h₃
  cases ξ
  congr

theorem write_difference (p : N) (w r y z : H p) (x v : Col F) :
    D p (write4 p w r y z x) (write4 p w r y z v) =
      write4 p w r y z ⟨x.r+ -v.r,x.x+ -v.x,x.b+ -v.b,x.y+ -v.y⟩ := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  unfold write4 write2
  repeat first | rw [omegaHaarCompletion_pair_difference_right] | rw [omegaHaarCompletion_pair_add_right] |
    rw [omegaHaarCompletion_pair_scale_right]
  repeat rw [right_distrib]
  repeat rw [neg_mul]
  repeat rw [neg_add]
  rw [add_add_add_comm (x.r*B p t w+ x.x*B p t r) _ _ _]
  congr 1 <;> rw [add_add_add_comm]

theorem coordinates_injective (p : N) (w r y z : H p) (l q m : F) (G : Gram p w r y z l q m)
    (h₁ : 𝟙+ -l ≠ 𝟘) (h₂ : l+ -q ≠ 𝟘) (h₃ : q ≠ 𝟘)
    (h₄ : m+ -𝟙 ≠ 𝟘) (h₅ : m ≠ 𝟘) :
    Function.Injective (write4 p w r y z) := by
  intro x v h
  have hh := (omegaHaarCompletion_difference_zero_iff p _ _).mpr h
  rw [write_difference] at hh
  have htest := coordinates_zero p w r y z l q m G h₁ h₂ h₃ h₄ h₅ _ hh
  cases x
  cases v
  congr
  · exact eq_of_add_neg_eq_zero (congrArg Col.r htest)
  · exact eq_of_add_neg_eq_zero (congrArg Col.x htest)
  · exact eq_of_add_neg_eq_zero (congrArg Col.b htest)
  · exact eq_of_add_neg_eq_zero (congrArg Col.y htest)

private theorem real_nonzero_ofQ (q : QStar) (hq : q ≠ 𝟘) : ofQ q ≠ 𝟘 := by
  intro h
  rw [← ofQ_zero] at h
  exact hq (ofQ_injective h)

theorem native_coordinates_injective (p : N) (b d m : TreeN) (hd : TreeN.PathLT b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) :
    let w := r249Eta p b [c]
    let r := p3bPathProjection p b d [c]
    let y := StarOverlap.visible p b d (TreeN.le_of_lt hd) c
    let z := middleProject p b d m c y
    Function.Injective (write4 p w r y z) := by
  let L := r249Lambda b d (Word.depth [c])
  let Q := r249M b * inv (r249P b)
  let M := StarCompression.gain d m
  have hp : r249P b ≠ 𝟘 := TField.natCast_succ_ne_zero (TreeN.succ b)
  have hl : L ≠ 𝟘 := LocalStar.ne_zero_of_pos (r249C_lambda_pos b d hd c [])
  have hq : Q ≠ 𝟘 := TField.mul_ne_zero'
    (TField.natCast_succ_ne_zero b) (TOField.inv_ne_zero hp)
  have hn : (𝟙 : QStar)+ -Q = inv (r249P b) := by
    unfold Q
    rw [← r249_p_minus_one,right_distrib,neg_mul,TField.mul_inv_cancel' hp,one_mul,
      neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  have hL : (𝟙 : F) + -ofQ L ≠ 𝟘 := by
    rw [← ofQ_one,← ofQ_neg,← ofQ_add]
    apply real_nonzero_ofQ
    intro he
    exact (TOField.ne_of_lt (r249C_lambda_lt_one b d (TreeN.le_of_lt hd) (Word.depth [c])))
      (eq_of_add_neg_eq_zero he).symm
  have hC : ofQ L + -(ofQ Q*ofQ L) ≠ 𝟘 := by
    rw [← ofQ_mul,← ofQ_neg,← ofQ_add]
    apply real_nonzero_ofQ
    have hc : L + -(Q*L) = inv (r249P b)*L := by
      rw [← hn,right_distrib,one_mul,neg_mul]
    rw [hc]
    exact TField.mul_ne_zero' (TOField.inv_ne_zero hp) hl
  have hQ : ofQ Q*ofQ L ≠ 𝟘 := by
    rw [← ofQ_mul]
    exact real_nonzero_ofQ _ (TField.mul_ne_zero' hq hl)
  have Hm := StarCompression.strict_gain d m hm
  have hM : ofQ M + -𝟙 ≠ 𝟘 := by
    rw [← ofQ_one,← ofQ_neg,← ofQ_add]
    apply real_nonzero_ofQ
    intro he
    exact (TOField.ne_of_lt Hm.2) (eq_of_add_neg_eq_zero he)
  exact coordinates_injective p _ _ _ _ (ofQ L) (ofQ Q*ofQ L) (ofQ M)
    (actual_gram p b d m hd hm c) hL hC hQ hM (real_nonzero_ofQ _ (LocalStar.ne_zero_of_pos Hm.1))

end LocalStar.Rootless.NativeCompoundGram
