import Phase3_0072.OmegaWiredComparison

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open LocalStar.Wired

theorem p3bw_note_decay_power (b : TreeN) : ∀ n : TreeN,
    omegaNoteDecay b n = pw (binv (TreeN.succ b)) n := by
  intro n
  induction n with
  | nil => rfl
  | cons z n ih =>
    cases z
    change inv (omegaNoteArity b) * omegaNoteDecay b n = binv (TreeN.succ b) * pw (binv (TreeN.succ b)) n
    exact congrArg (fun z : QStar => inv (omegaNoteArity b) * z) ih

theorem p3bw_geometric_profile_power (b n : TreeN) :
    omegaGeometricVariationProfile b n = pw (binv (TreeN.succ b)) (TreeN.succ n) :=
  p3bw_note_decay_power b (TreeN.succ n)

theorem p3bw_geometric_profile_green (b n : TreeN) :
    p3buRadialGreen (omegaNoteArity b) n =
      (omegaNoteArity b * p3buRadialFactor (omegaNoteArity b)) * omegaGeometricVariationProfile b n := by
  let a := omegaNoteArity b
  have ha : a ≠ 𝟘 := omegaNoteArity_ne_zero b
  rw [p3bw_geometric_profile_power,pw_succ]
  change p3buRadialFactor a * pw (inv a) n = (a * p3buRadialFactor a) * (inv a * pw (inv a) n)
  rw [mul_assoc a (p3buRadialFactor a) (inv a * pw (inv a) n),mul_left_comm a (p3buRadialFactor a),← mul_assoc a (inv a) (pw (inv a) n),mul_inv_cancel' ha,one_mul]

theorem p3bw_geometric_actual_value (root : OmegaNode TreeN.zero) (b H : TreeN)
    (w : Word (Child (TreeN.succ b))) (hw : TreeN.PathLE (Word.depth w) H) :
    omegaRadialVariation root b H (omegaGeometricVariationProfile b) (omegaSelectedWordNode TreeN.zero root w) =
      pw (binv (TreeN.succ b)) (TreeN.succ (Word.depth w)) := by
  rw [omegaRadialVariation_selected_value root b H _ w hw,p3bw_geometric_profile_power]

theorem p3bw_geometric_actual_error (root : OmegaNode TreeN.zero) (b H : TreeN) :
    OmegaExactPrimitiveEnergy TreeN.zero
      (fun x => omegaRootConeIndicator root x + -omegaRadialVariation root b H (omegaGeometricVariationProfile b) x)
      ((𝟙 + -binv (TreeN.succ b)) + pw (binv (TreeN.succ b)) (TreeN.succ (TreeN.succ H))) := by
  rw [← p3bw_note_decay_power b]
  exact omegaGeometricVariation_energy_exact root b H

theorem p3bw_geometric_profile_unique (b : TreeN) (f : TreeN → QStar)
    (h0 : f TreeN.zero = inv (omegaNoteArity b))
    (hs : ∀ n, f (TreeN.succ n) = inv (omegaNoteArity b) * f n) :
    ∀ n, f n = omegaGeometricVariationProfile b n := by
  intro n
  induction n with
  | nil => exact h0.trans (omegaGeometricVariationProfile_zero b).symm
  | cons z n ih =>
    cases z
    change f (TreeN.succ n) = omegaGeometricVariationProfile b (TreeN.succ n)
    rw [hs,omegaGeometricVariationProfile_succ,ih]

theorem p3bw_finite_profile_not_head (b : TreeN) :
    omegaGeometricVariationProfile b TreeN.zero ≠ inv (omegaNoteArity b + 𝟙) := by
  rw [omegaGeometricVariationProfile_zero]
  intro h
  have ha := omegaNoteArity_ne_zero b
  have hb : omegaNoteArity b + 𝟙 ≠ 𝟘 := by
    rw [add_comm]
    exact ne_zero_of_pos (one_add_pos (natCast_nonneg (TreeN.succ b)))
  have he := congrArg (fun z : QStar => inv z) h
  rw [TOField.inv_inv' ha,TOField.inv_inv' hb] at he
  have hz := congrArg (fun z : QStar => -omegaNoteArity b + z) he
  rw [neg_add_cancel,← add_assoc,neg_add_cancel,zero_add] at hz
  exact TField.zero_ne_one hz

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bw_note_decay_power
#print axioms LocalStar.Rootless.p3bw_geometric_profile_power
#print axioms LocalStar.Rootless.p3bw_geometric_profile_green
#print axioms LocalStar.Rootless.p3bw_geometric_actual_value
#print axioms LocalStar.Rootless.p3bw_geometric_actual_error
#print axioms LocalStar.Rootless.p3bw_geometric_profile_unique
#print axioms LocalStar.Rootless.p3bw_finite_profile_not_head
