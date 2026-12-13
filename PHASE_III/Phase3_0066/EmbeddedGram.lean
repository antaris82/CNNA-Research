import LocalStar.TwoStarSchur
import LocalStar.ResponseLorentzB13SpectralCarrier

open CSR CRing TField TOField FinSum
namespace LocalStar.Rootless

variable {b : TreeN}

theorem p3bp_embedded_child_gram (c i j : Child b) :
    K2 c (UV.right i) (UV.right j) = FullLie.gInv b i j := by
  change K2 c (UV.right i) (UV.right j) = delta j 𝟙 i + -inv (natCast (TreeN.succ b))
  rw [K2_right_right,pivot_eq]

theorem p3bp_embedded_child_gram_inverse (c : Child b) :
    FullLie.mulC FullLie.gramG (fun i j => K2 c (UV.right i) (UV.right j)) = FullLie.idC := by
  have h : (fun i j => K2 c (UV.right i) (UV.right j)) = FullLie.gInv b :=
    funext fun i => funext fun j => p3bp_embedded_child_gram c i j
  rw [h,FullLie.gram_gInv]

theorem p3bp_embedded_child_action (c : Child b) (x : Child b → QStar) (i : Child b) :
    sumC b (fun j => K2 c (UV.right i) (UV.right j) * x j) =
      x i + -(FullLie.sInv b * sumC b x) := by
  rw [sumC_congr (fun j => congrArg (fun a : QStar => a * x j) (p3bp_embedded_child_gram c i j))]
  have h : ∀ j, FullLie.gInv b i j * x j = delta j 𝟙 i * x j + -(FullLie.sInv b * x j) := by
    intro j
    unfold FullLie.gInv
    rw [right_distrib,neg_mul]
  rw [sumC_congr h,sumC_sub,sumC_delta_mul',sumC_mul_left]

theorem p3bp_embedded_child_transverse (c : Child b) (x : Child b → QStar)
    (hx : sumC b x = 𝟘) (i : Child b) :
    sumC b (fun j => K2 c (UV.right i) (UV.right j) * x j) = x i := by
  rw [p3bp_embedded_child_action c x i,hx,mul_zero,neg_zero,add_zero]

theorem p3bp_embedded_longitudinal_factor (b : TreeN) :
    𝟙 + -(natCast b * FullLie.sInv b) = FullLie.sInv b := by
  have h := FullLie.one_sub_pivot b (𝟘 : QStar)
  rw [zero_add] at h
  have h' := congrArg (fun x : QStar => FullLie.sInv b + x) h
  rw [← add_assoc,add_neg_cancel,zero_add,add_zero] at h'
  exact h'

theorem p3bp_embedded_child_longitudinal (c i : Child b) (a : QStar) :
    sumC b (fun j => K2 c (UV.right i) (UV.right j) * a) = FullLie.sInv b * a := by
  rw [p3bp_embedded_child_action c (fun _ => a) i,sumC_const]
  calc
    a + -(FullLie.sInv b * (natCast b * a)) =
        (𝟙 + -(natCast b * FullLie.sInv b)) * a := by
      rw [right_distrib,one_mul,neg_mul,mul_comm (natCast b) (FullLie.sInv b),mul_assoc]
    _ = _ := congrArg (fun x : QStar => x * a) (p3bp_embedded_longitudinal_factor b)

theorem p3bp_b13_child_signed (c i j : Child four) :
    PLie.b12RawForm (LV.leaf i) (LV.leaf j) =
      (K2 c (UV.right i) (UV.right j) + -PLie.Pfull (LV.leaf i) (LV.leaf j)) +
        -PLie.Pfull (LV.leaf i) (LV.leaf j) := by
  change (FullLie.uDZ four (LV.leaf i) (LV.leaf j) + -PLie.Pfull (LV.leaf i) (LV.leaf j)) +
    -PLie.Pfull (LV.leaf i) (LV.leaf j) = _
  have h := congrFun (congrFun (FullLie.comp_uDZ (b := four)) i) j
  change FullLie.uDZ four (LV.leaf i) (LV.leaf j) = FullLie.gInv four i j at h
  rw [h,p3bp_embedded_child_gram c i j]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bp_embedded_child_gram
#print axioms LocalStar.Rootless.p3bp_embedded_child_gram_inverse
#print axioms LocalStar.Rootless.p3bp_embedded_child_action
#print axioms LocalStar.Rootless.p3bp_embedded_child_transverse
#print axioms LocalStar.Rootless.p3bp_embedded_longitudinal_factor
#print axioms LocalStar.Rootless.p3bp_embedded_child_longitudinal
#print axioms LocalStar.Rootless.p3bp_b13_child_signed
