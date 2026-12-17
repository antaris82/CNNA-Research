import Phase3_0212.NativeHadamardBridge
import Phase3_0212.NativeFourObstruction
import Phase3_0212.NativeSixObstruction
-- CL-27 (claim 5552422826914b14a2b3864e80670f31): accepted candidate NativeCompositionObstruction.lean, body verbatim, intra-candidate imports renamed to Phase3_0212; integrated as native module Phase3_0212.NativeCompositionObstruction.

open CSR CRing TField TreeR
open LocalStar.Rootless

namespace LocalStar.CNNA27

set_option maxHeartbeats 14000000
set_option maxRecDepth 8000

abbrev shape4 := E threePath
abbrev h4c0 : Child shape4 := Z (E (E (E ([]))))
abbrev h4c1 : Child shape4 := S (Z (E (E ([]))))
abbrev h4c2 : Child shape4 := S (S (Z (E ([]))))
abbrev h4c3 : Child shape4 := S (S (S (Z ([]))))

private theorem cases4 (P : Child shape4 → Prop) (h0 : P h4c0) (h1 : P h4c1) (h2 : P h4c2) (h3 : P h4c3) (i : Child shape4) : P i :=
  (selectC h0 (selectC h1 (selectC h2 (selectC h3 (fun j => (Child.zero_empty j).elim))))) i

theorem had4_native_orth : FullLie.mulC (had (n := shape4)) had = eyeM (r249P twoPath) := by
  funext i j
  refine cases4 (fun i => FullLie.mulC had had i j = eyeM (r249P twoPath) i j) ?_ ?_ ?_ ?_ i
  all_goals refine cases4 (fun j => _ = eyeM (r249P twoPath) _ j) ?_ ?_ ?_ ?_ j
  all_goals rw [eye_apply]
  all_goals first | rfl | exact of_decide_eq_true (inst := decEqK _ _) rfl

abbrev shape8 := E (E sixPath)
abbrev h8c0 : Child shape8 := Z (E (E (E (E (E (E (E ([]))))))))
abbrev h8c1 : Child shape8 := S (Z (E (E (E (E (E (E ([]))))))))
abbrev h8c2 : Child shape8 := S (S (Z (E (E (E (E (E ([]))))))))
abbrev h8c3 : Child shape8 := S (S (S (Z (E (E (E (E ([]))))))))
abbrev h8c4 : Child shape8 := S (S (S (S (Z (E (E (E ([]))))))))
abbrev h8c5 : Child shape8 := S (S (S (S (S (Z (E (E ([]))))))))
abbrev h8c6 : Child shape8 := S (S (S (S (S (S (Z (E ([]))))))))
abbrev h8c7 : Child shape8 := S (S (S (S (S (S (S (Z ([]))))))))

private theorem cases8 (P : Child shape8 → Prop) (h0 : P h8c0) (h1 : P h8c1) (h2 : P h8c2) (h3 : P h8c3) (h4 : P h8c4) (h5 : P h8c5) (h6 : P h8c6) (h7 : P h8c7) (i : Child shape8) : P i :=
  (selectC h0 (selectC h1 (selectC h2 (selectC h3 (selectC h4 (selectC h5 (selectC h6 (selectC h7 (fun j => (Child.zero_empty j).elim))))))))) i

theorem had8_native_orth : FullLie.mulC (had (n := shape8)) had = eyeM (r249P sixPath) := by
  funext i j
  refine cases8 (fun i => FullLie.mulC had had i j = eyeM (r249P sixPath) i j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
  all_goals refine cases8 (fun j => _ = eyeM (r249P sixPath) _ j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j
  all_goals rw [eye_apply]
  all_goals first | rfl | exact of_decide_eq_true (inst := decEqK _ _) rfl


theorem actual_four_native_no_composition (o : OmegaNode TreeN.zero) (w : R248Word twoPath) :
    ¬ Nonempty (NativeActualComposition o twoPath w) := by
  rintro ⟨c⟩
  apply native_four_diagonal_no_composition
  exact native_transport_composition o twoPath w (native_gram_chart_of_had o twoPath w had4_native_orth) c

theorem actual_eight_native_no_composition (o : OmegaNode TreeN.zero) (w : R248Word sixPath) :
    ¬ Nonempty (NativeActualComposition o sixPath w) := by
  rintro ⟨c⟩
  apply native_eight_diagonal_no_composition
  exact native_transport_composition o sixPath w (native_gram_chart_of_had o sixPath w had8_native_orth) c

end LocalStar.CNNA27
