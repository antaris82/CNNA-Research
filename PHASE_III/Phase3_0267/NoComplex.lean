import Phase3_0267.Range
import LocalStar.ZornCoord

open CSR CRing TField TOField TreeR ListOps LocalStar.Zorn
namespace LocalStar.Rootless.RegisterTransfer
open Energy

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => s o
local notation "i2" => s i1
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "V" => ffDRPRegisterMode
local notation "KP" => ffDRPRegisterPacket
local notation "C" => ffDRPRegisterCut
local notation "U" => ffDRPProtectedRound

theorem basis_first (p : N) (g : FFLateralSite) (b : Bool) :
    outTriple p g b 𝟙 𝟘 𝟘 = KP p g b i2 := by
    unfold outTriple
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero]

theorem basis_second (p : N) (g : FFLateralSite) (b : Bool) :
    outTriple p g b 𝟘 𝟙 𝟘 = V p g b i1 := by
    unfold outTriple
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]

theorem basis_third (p : N) (g : FFLateralSite) (b : Bool) :
    outTriple p g b 𝟘 𝟘 𝟙 = V p g b o := by
    unfold outTriple
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,omegaHaarCompletion_zero_add]

theorem triple_scale (p : N) (g : FFLateralSite) (b : Bool) (x a t u : R) :
    S p x (outTriple p g b a t u) = outTriple p g b (x*a) (x*t) (x*u) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold outTriple
    simp only [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
        left_distrib,mul_assoc]

theorem triple_add (p : N) (g : FFLateralSite) (b : Bool) (a t u a' t' u' : R) :
    A p (outTriple p g b a t u) (outTriple p g b a' t' u') =
        outTriple p g b (a+a') (t+t') (u+u') := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold outTriple
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        right_distrib]
    have reorder (v w x y z k : R) : (v+w+x)+(y+z+k) = (v+y)+(w+z)+(x+k) := by
        rw [add_add_add_comm (v+w) x (y+z) k,add_add_add_comm v w y z]
    exact reorder _ _ _ _ _ _

theorem triple_map (p : N) (g : FFLateralSite) (b : Bool) (J : H p → H p)
    (ha : ∀ x y, J (A p x y) = A p (J x) (J y))
    (hs : ∀ a x, J (S p a x) = S p a (J x))
    (a1 a2 a3 b1 b2 b3 c1 c2 c3 : R)
    (h1 : J (KP p g b i2) = outTriple p g b a1 a2 a3)
    (h2 : J (V p g b i1) = outTriple p g b b1 b2 b3)
    (h3 : J (V p g b o) = outTriple p g b c1 c2 c3)
    (a t u : R) :
    J (outTriple p g b a t u) =
      outTriple p g b (lc3 a t u a1 b1 c1) (lc3 a t u a2 b2 c2) (lc3 a t u a3 b3 c3) := by
    conv => lhs; arg 1; unfold outTriple
    rw [ha,ha,hs,hs,hs,h1,h2,h3,triple_scale,triple_scale,triple_scale,triple_add,triple_add]
    rfl

theorem image_stable (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (J : H p → H p)
    (hz : J (Z p) = Z p)
    (hp : ∀ x, P p (C g b) (J x) = J (P p (C g b) x))
    (hu : ∀ x, U p g f (J x) = J (U p g f x))
    (a t u : R) :
    ∃ a' t' u', J (outTriple p g b a t u) = outTriple p g b a' t' u' := by
    apply (image_iff p g h f b _).mp
    refine ⟨J (inTriple p g b a t u),?_,?_⟩
    · rw [hp,in_triple_dark p g h,hz]
    · rw [hu,hp,all_triples p g h]

theorem no_complex_round_and_cut (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (J : H p → H p)
    (hz : J (Z p) = Z p)
    (ha : ∀ x y, J (A p x y) = A p (J x) (J y))
    (hs : ∀ a x, J (S p a x) = S p a (J x))
    (hj : ∀ x, J (J x) = S p (-𝟙) x)
    (hp : ∀ x, P p (C g b) (J x) = J (P p (C g b) x))
    (hu : ∀ x, U p g f (J x) = J (U p g f x)) : False := by
    obtain ⟨a1,a2,a3,h1⟩ := image_stable p g h f b J hz hp hu 𝟙 𝟘 𝟘
    obtain ⟨b1,b2,b3,h2⟩ := image_stable p g h f b J hz hp hu 𝟘 𝟙 𝟘
    obtain ⟨c1,c2,c3,h3⟩ := image_stable p g h f b J hz hp hu 𝟘 𝟘 𝟙
    rw [basis_first] at h1
    rw [basis_second] at h2
    rw [basis_third] at h3
    have hmap := triple_map p g b J ha hs a1 a2 a3 b1 b2 b3 c1 c2 c3 h1 h2 h3
    have E₁ : outTriple p g b (lc3 a1 a2 a3 a1 b1 c1) (lc3 a1 a2 a3 a2 b2 c2) (lc3 a1 a2 a3 a3 b3 c3) =
        outTriple p g b (-𝟙) 𝟘 𝟘 := by
        rw [← hmap,← h1,hj,← basis_first p g b,triple_scale, mul_one,mul_zero]
    have E₂ : outTriple p g b (lc3 b1 b2 b3 a1 b1 c1) (lc3 b1 b2 b3 a2 b2 c2) (lc3 b1 b2 b3 a3 b3 c3) =
        outTriple p g b 𝟘 (-𝟙) 𝟘 := by
        rw [← hmap,← h2,hj,← basis_second p g b,triple_scale,mul_one,mul_zero]
    have E₃ : outTriple p g b (lc3 c1 c2 c3 a1 b1 c1) (lc3 c1 c2 c3 a2 b2 c2) (lc3 c1 c2 c3 a3 b3 c3) =
        outTriple p g b 𝟘 𝟘 (-𝟙) := by
        rw [← hmap,← h3,hj,← basis_third p g b,triple_scale,mul_one,mul_zero]
    obtain ⟨e11,e12,e13⟩ := out_triple_injective p g b _ _ _ _ _ _ E₁
    obtain ⟨e21,e22,e23⟩ := out_triple_injective p g b _ _ _ _ _ _ E₂
    obtain ⟨e31,e32,e33⟩ := out_triple_injective p g b _ _ _ _ _ _ E₃
    have d := det3_mul a1 a2 a3 b1 b2 b3 c1 c2 c3 a1 a2 a3 b1 b2 b3 c1 c2 c3
    rw [e11,e12,e13,e21,e22,e23,e31,e32,e33] at d
    have d0 : det3 (-(𝟙 : R)) 𝟘 𝟘 𝟘 (-𝟙) 𝟘 𝟘 𝟘 (-𝟙) = -𝟙 := by
        unfold det3 crs
        simp only [zero_mul,mul_zero,neg_zero,add_zero,neg_mul_neg,mul_one]
    rw [d0] at d
    have nonneg := omegaReal_square_nonneg (det3 a1 a2 a3 b1 b2 b3 c1 c2 c3)
    rw [← d] at nonneg
    have hh := TreeR.add_lt_add_right (-(𝟙 : R)) (TreeR.zero_lt_one (K := QStar))
    rw [zero_add,add_neg_cancel] at hh
    exact TreeR.not_lt_of_le nonneg hh

end LocalStar.Rootless.RegisterTransfer
