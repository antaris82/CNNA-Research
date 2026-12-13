import Phase3_0196.GenesisDRPWordBank

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair

def ffAffineResponseProbe (p : N) (T : R181ResponseExpr) (w u v r d : H p) (a b : F) : F :=
    B p w (r181ResponseEval p T (A p (A p (A p (S p a u) (S p b v)) r) d))

theorem ff_affine_response_probe_expand (p : N) (T : R181ResponseExpr)
    (w u v r d : H p) (a b : F) :
    ffAffineResponseProbe p T w u v r d a b =
      ((a*B p w (r181ResponseEval p T u)+b*B p w (r181ResponseEval p T v))+
        B p w (r181ResponseEval p T r))+B p w (r181ResponseEval p T d) := by
    unfold ffAffineResponseProbe
    simp only [r181ResponseEval_add,r181ResponseEval_scale,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]

private theorem ff_affine_offset_antipodes (x k l : F) :
    ((x+k)+l)+((-x+k)+l) = (k+l)+(k+l) := by
    rw [add_assoc x k l, add_assoc (-x) k l, add_add_add_comm,
      add_neg_cancel,zero_add]

theorem ff_affine_response_antipodes (p : N) (T : R181ResponseExpr)
    (w u v r d : H p) :
    ffAffineResponseProbe p T w u v r d 𝟙 𝟘 +
      ffAffineResponseProbe p T w u v r d (-𝟙) 𝟘 =
    ffAffineResponseProbe p T w u v r d 𝟘 𝟙 +
      ffAffineResponseProbe p T w u v r d 𝟘 (-𝟙) := by
    simp only [ff_affine_response_probe_expand,zero_mul,one_mul,neg_mul,
      zero_add,add_zero,ff_affine_offset_antipodes]

theorem ff_affine_response_four_gain_zero (p : N) (T : R181ResponseExpr)
    (w u v r d : H p) (g : F)
    (h1 : ffAffineResponseProbe p T w u v r d 𝟙 𝟘 = g)
    (h2 : ffAffineResponseProbe p T w u v r d (-𝟙) 𝟘 = g)
    (h3 : ffAffineResponseProbe p T w u v r d 𝟘 𝟙 = 𝟘)
    (h4 : ffAffineResponseProbe p T w u v r d 𝟘 (-𝟙) = 𝟘) : g = 𝟘 := by
    have hh := ff_affine_response_antipodes p T w u v r d
    rw [h1,h2,h3,h4,add_zero] at hh
    have ht : (𝟙+𝟙 : F) ≠ 𝟘 := by
      have hp := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
      rw [zero_add] at hp
      have hq := TreeR.lt_trans TreeR.zero_lt_one hp
      intro hz
      rw [hz] at hq
      exact TreeR.lt_irrefl _ hq
    have hg : (𝟙+𝟙 : F)*g = 𝟘 := by rw [right_distrib,one_mul,hh]
    exact TreeR.eq_of_not_not_eq (fun hn => TreeR.mul_ne_zero' ht hn hg)

theorem ff_affine_response_product_gain_zero (p : N) (T : R181ResponseExpr)
    (w u v r d : H p) (g : F)
    (h : ∀ a b : F, a*a+b*b = 𝟙 →
      ffAffineResponseProbe p T w u v r d a b = g*(a*a)) : g = 𝟘 := by
    have hu : (𝟙 : F)*𝟙+𝟘*𝟘 = 𝟙 := by rw [one_mul,zero_mul,add_zero]
    have hv : (𝟘 : F)*𝟘+𝟙*𝟙 = 𝟙 := by rw [one_mul,zero_mul,zero_add]
    have hnu : (-(𝟙 : F))*(-𝟙)+𝟘*𝟘 = 𝟙 := by rw [neg_mul,mul_neg,neg_neg,one_mul,zero_mul,add_zero]
    have hnv : (𝟘 : F)*𝟘+(-𝟙)*(-𝟙) = 𝟙 := by rw [neg_mul,mul_neg,neg_neg,one_mul,zero_mul,zero_add]
    apply ff_affine_response_four_gain_zero p T w u v r d g
    · rw [h _ _ hu,mul_one,mul_one]
    · rw [h _ _ hnu,mul_neg,mul_one,neg_neg,mul_one]
    · rw [h _ _ hv,mul_zero,mul_zero]
    · rw [h _ _ hnv,mul_zero,mul_zero]

theorem ff_affine_native_bank_head (p v : N) (n : TreeN)
    (l r d : Child (r248Arity n)) (hlr : l ≠ r) (hld : l ≠ d) (hrd : r ≠ d)
    (a b c e : F) :
    B p (ffWordBankMode p v n d o)
      (ffWordBankControl p v n l r d [true,true]
        (A p (A p (ffFoilRaceCell p v n l a b) (ffFoilRaceCell p v n r c e))
          (ffWordBank p v n d o [𝟙]))) = a*a := by
    rw [ff_wb_ready_control p v n l r d hlr hld hrd]
    have ho (k : Child (r248Arity n)) (hk : k ≠ d) (x y : F) :
        B p (ffWordBankMode p v n d o) (ffFoilRaceCell p v n k x y) = 𝟘 := by
      have hh := ff_wb_cell_pair_other_bank_zero p v n k d hk x y o [𝟙]
      change B p (ffFoilRaceCell p v n k x y)
        (A p (S p 𝟙 (ffWordBankMode p v n d o)) (omegaHaarCompletion_zero p)) = 𝟘 at hh
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_zero_right,one_mul,add_zero] at hh
      exact (omegaHaarCompletion_pair_comm p _ _).trans hh
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right p _ _ _,
      ho l hld,ho r hrd,add_zero,zero_add]
    change B p (ffWordBankMode p v n d o)
      (ffWordBank p v n d o (a*(a*𝟙) :: _)) = a*a
    rw [ff_wb_head_read,mul_one]

theorem ff_affine_native_bank_head_no_go (p v : N) (n : TreeN)
    (l r d : Child (r248Arity n)) (hlr : l ≠ r) (hld : l ≠ d) (hrd : r ≠ d)
    (T : R181ResponseExpr) (c e g : F)
    (h : ∀ a b : F, a*a+b*b = 𝟙 →
      let x := A p (A p (ffFoilRaceCell p v n l a b) (ffFoilRaceCell p v n r c e))
        (ffWordBank p v n d o [𝟙])
      B p (ffWordBankMode p v n d o) (r181ResponseEval p T x) =
        g * B p (ffWordBankMode p v n d o) (ffWordBankControl p v n l r d [true,true] x)) :
    g = 𝟘 := by
    apply ff_affine_response_product_gain_zero p T (ffWordBankMode p v n d o)
      (ffWordBankMode p v n l o) (ffWordBankMode p v n l (s o))
      (ffFoilRaceCell p v n r c e) (ffWordBank p v n d o [𝟙]) g
    intro a b hab
    let x := A p (A p (ffFoilRaceCell p v n l a b) (ffFoilRaceCell p v n r c e))
      (ffWordBank p v n d o [𝟙])
    change B p (ffWordBankMode p v n d o) (r181ResponseEval p T x) = g*(a*a)
    have hh : B p (ffWordBankMode p v n d o) (r181ResponseEval p T x) =
        g * B p (ffWordBankMode p v n d o) (ffWordBankControl p v n l r d [true,true] x) :=
      h a b hab
    have hr : B p (ffWordBankMode p v n d o) (ffWordBankControl p v n l r d [true,true] x) = a*a :=
      ff_affine_native_bank_head p v n l r d hlr hld hrd a b c e
    rw [hr] at hh
    exact hh

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_affine_response_probe_expand
#print axioms LocalStar.Rootless.ff_affine_response_antipodes
#print axioms LocalStar.Rootless.ff_affine_response_four_gain_zero
#print axioms LocalStar.Rootless.ff_affine_response_product_gain_zero
#print axioms LocalStar.Rootless.ff_affine_native_bank_head
#print axioms LocalStar.Rootless.ff_affine_native_bank_head_no_go
