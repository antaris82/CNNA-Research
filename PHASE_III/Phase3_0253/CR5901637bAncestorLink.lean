import Phase3_0253.CR5901637bAncestorSynthesis
import Phase3_0253.CR5901637bMemoryGeometry
import Phase3_0253.CR5901637bProbeRigidity

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance
open CNNA.MemoryGeometry CNNA.AncestorSynthesis

namespace CNNA.AncestorLink

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "E" => r181ResponseEval

variable (p : N) (c : Ports) (b : TreeN) (t : F)
local notation "g" => c.g.first
local notation "U" => cl104U p g c.k
local notation "W" => spare p c
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "η" => ancestor p c.g.first.node c.g.first.arity

theorem bank_link (e : Child (r248Arity c.g.first.arity)) (n : TreeN) :
    linked p U (mode p g e n) :=
    buffer_link p c.g.first.node c.g.first.arity c.k o e n

theorem ray_link (d : Bool) : linked p U (ray p c b t d) := by
    cases d
    · exact bank_link p c c.k o
    · exact link_add p (link_scale p (t*(a+a)) (bank_link p c c.k o))
        (link_scale p (t*(q*q)) (bank_link p c c.k (s o)))

theorem leak_link : linked p U (normLeak p c b) :=
    link_add p (link_scale p q (bank_link p c c.k (s o)))
      (link_add p (link_scale p a (bank_link p c c.g.first.out (s o)))
        (link_scale p (-𝟙) (bank_link p c c.g.second.out (s o))))

theorem flip_link : linked p U (normFlip p c b) :=
    link_add p (link_scale p (𝟙 + -a) (bank_link p c c.k o))
        (link_scale p (-(𝟙 + a)) (bank_link p c c.k (s o)))

theorem leak_expr : ∃ T : R181ResponseExpr, ∀ z, E p T z = leak p c b z :=
    rank_expr p 𝟙 (cl104_gUU p g c.k) (leak_link p c b)

theorem flip_expr : ∃ T : R181ResponseExpr, ∀ z, E p T z = MemoryGeometry.flip p c b t z :=
    rank_expr p t (cl104_gUU p g c.k) (flip_link p c b)

theorem combined_expr : ∃ T : R181ResponseExpr, ∀ z,
    E p T z = MemoryGeometry.flip p c b t (leak p c b z) := by
    obtain ⟨L,hL⟩ := leak_expr p c b
    obtain ⟨R,hR⟩ := flip_expr p c b t
    refine ⟨.product R L,fun z => ?_⟩
    change E p R (E p L z) = _
    rw [hL,hR]

theorem output_silent (e : Child (r248Arity c.g.first.arity)) (he : e ≠ c.k) (n : TreeN) :
    B p (η e n) U = 𝟘 ∧ B p (η e n) W = 𝟘 :=
    ⟨arm_silent p _ _ e c.k he n o,arm_silent p _ _ e c.k he n (s o)⟩

theorem ray_silent (e : Child (r248Arity c.g.first.arity)) (he : e ≠ c.k) (n : TreeN) (d : Bool) :
    B p (η e n) (ray p c b t d) = 𝟘 := by
    have hz := output_silent p c e he n
    cases d
    · exact hz.1
    · change B p (η e n) (A p (S p (t*(a+a)) U) (S p (t*(q*q)) W)) = _
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,hz.1,hz.2,mul_zero,mul_zero,add_zero]

theorem first_probe (d : Bool) :
    B p (η c.k (s o)) (ray p c b t d) = B p U (ray p c b t d) := by
    have hu : B p (η c.k (s o)) U = 𝟙 := self_read p _ _ c.k o
    have hw : B p (η c.k (s o)) W = 𝟘 := innovation_read p _ _ c.k o
    cases d
    · exact hu.trans (cl104_gUU p g c.k).symm
    · simp only [ray,ite_true,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          hu,hw,cl104_gUU,bank_spare]

theorem arm_invariant (e : Child (r248Arity c.g.first.arity)) (he : e ≠ c.k)
    (n : TreeN) (d : Bool) (u : F) (z : V p) :
    B p (η e n) (A p (S p u (ray p c b t d)) z) = B p (η e n) (A p (S p u U) z) := by
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        ray_silent p c b t e he,(output_silent p c e he n).1]

theorem bank_root_invariant (d : Bool) (u : F) (z : V p) :
    B p (η c.k o) (A p (S p u (ray p c b t d)) z) = B p (η c.k o) (A p (S p u U) z) := by
    have hu : B p (η c.k o) U = 𝟘 := root_silent p _ _ c.k c.k o
    have hw : B p (η c.k o) W = 𝟘 := root_silent p _ _ c.k c.k (s o)
    cases d
    · rfl
    · simp only [ray,ite_true,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          hu,hw,mul_zero,add_zero]

theorem bank_changed (ht : (𝟙+a*a)*t = 𝟙) (u : F) (hu : u ≠ 𝟘) (z : V p) :
    B p (η c.k (s o)) (A p (S p u (ray p c b t true)) z) ≠
    B p (η c.k (s o)) (A p (S p u U) z) := by
    intro he
    have hv : B p (η c.k (s o)) U = 𝟙 := self_read p _ _ c.k o
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        first_probe,hv] at he
    have hk : B p U (ray p c b t true) = 𝟙 :=
        TreeR.mul_left_cancel_of_ne hu (add_right_cancel he)
    have hunit : B p (ray p c b t true) (ray p c b t true) = 𝟙 := by
        rw [← flip_bank p c b t ht]
        exact (ff_outlet_rank_pair p t _ U U (flip_norm p c b t ht)).trans (cl104_gUU p g c.k)
    have heq := RetentionFeedback.unit_on_axis p U _ (cl104_gUU p g c.k) hunit hk
    have hs := congrArg (B p W) heq
    simp only [ray,ite_true,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        spare_bank,spare_unit,mul_zero,mul_one,zero_add] at hs
    have htne : t ≠ 𝟘 := by
        intro hz
        rw [hz,mul_zero] at ht
        exact TreeR.zero_ne_one ht
    exact TreeR.mul_ne_zero' htne
        (TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b)) hs

def sameProbe (e : Child (r248Arity c.g.first.arity)) (n : TreeN) (x y : V p) : Prop :=
    B p (η e n) x = B p (η e n) y ∧ B p (η e (s n)) x = B p (η e (s n)) y

theorem fresh_equal (x y : V p) (h₁ : sameProbe p c c.g.first.out (s o) x y)
    (h₂ : sameProbe p c c.g.second.out (s o) x y) :
    atOut p c x o = atOut p c y o :=
    Prod.ext (read_equal p _ _ c.g.first.out (s o) x y h₁.1 h₁.2)
        (read_equal p _ _ c.g.second.out (s o) x y h₂.1 h₂.2)

variable (d : TreeN → Bool) (y : TreeN → V p)
local notation "Z" => orbit p c b d U

theorem ancestor_rigid (hy : y o = U) (hu : ∀ n, B p (y n) (y n) = 𝟙)
    (hs : ∀ n, B p (y (s o)) (y (s n)) = B p (y o) (y n))
    (h₁ : ∀ n, sameProbe p c c.g.first.out (s o) (y (s n)) (Z (s n)))
    (h₂ : ∀ n, sameProbe p c c.g.second.out (s o) (y (s n)) (Z (s n)))
    (hk : sameProbe p c c.k o (y (s o)) (Z (s o))) :
    ∀ n, d n = d o := by
    have h : B p U (y (s o)) = B p U (Z (s o)) := read_equal p _ _ c.k o _ _ hk.1 hk.2
    rw [ProbeRigidity.original_bank] at h
    change B p U (y (s o)) = (a*a)*𝟙 at h
    rw [mul_one] at h
    exact ProbeRigidity.rigid p c b d y hy hu hs
        (fun n => fresh_equal p c _ _ (h₁ n) (h₂ n)) h

end CNNA.AncestorLink
