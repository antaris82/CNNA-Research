import Phase3_0149.AdjointLayerOscillation

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "sc" => omegaHaarCompletion_scale
local notation "ad" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "K" => p3arK
local notation "F" => p3aoF
local notation "G" => p3aoG
local notation "U" => p3selTransport (-TreeZ.oneZ)
local notation "B" => p3selTransport TreeZ.oneZ
local notation "s" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "n" => (fun z : TreeZ => z+TreeZ.oneZ)

def p3mxL (p : N) (z : TreeZ) (b : TreeN) : Bool → H p → H p
  | false => K p z b
  | true => F p z b

def p3mxR (p : N) (z : TreeZ) (b : TreeN) : Bool → H p → H p
  | false => K p z b
  | true => G p z b

def p3mxE (p : N) (z : TreeZ) (b : TreeN) (i j : Bool) (x : H p) : H p :=
  p3mxL p z b i (p3mxR p z b j x)

theorem p3mx_L_adj (p : N) (z : TreeZ) (b : TreeN) (i : Bool) (x y : H p) :
    ip p (p3mxL p z b i x) y = ip p x (p3mxR p z b i y) := by
  cases i
  · exact p3ao_layer_symm p z b x y
  · exact p3ao_layer_adj p z b x y

theorem p3mx_K_zero (p : N) (z : TreeZ) (b : TreeN) : K p z b (Z p) = Z p := by
  unfold p3arK p3gpEdge
  rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_reminimize_zero,p3gp_difference_zero_right]

theorem p3mx_KF (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    K p z b (F p z b x) = Z p := by
  unfold p3aoF
  rw [p3ao_layer_transport]
  exact (p3ao_layers_disjoint p z b (U p x)).1

theorem p3mx_GK (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    G p z b (K p z b x) = Z p := by
  unfold p3aoG
  rw [p3ao_layer_back_transport,(p3ao_layers_disjoint p z b x).2,p3ar_transport_zero]

theorem p3mx_RL (p : N) (z : TreeZ) (b : TreeN) (i j : Bool) (x : H p) :
    p3mxR p z b i (p3mxL p z b j x) = if i=j then K p z b x else Z p := by
  cases i <;> cases j
  · exact p3ao_layer_idem p z b x
  · exact p3mx_KF p z b x
  · exact p3mx_GK p z b x
  · exact p3ao_GF p z b x

theorem p3mx_R_supported (p : N) (z : TreeZ) (b : TreeN) (j : Bool) (x : H p) :
    K p z b (p3mxR p z b j x) = p3mxR p z b j x := by
  cases j
  · exact p3ao_layer_idem p z b x
  · exact p3ao_layer_idem p z b (B p x)

theorem p3mx_L_zero (p : N) (z : TreeZ) (b : TreeN) (i : Bool) :
    p3mxL p z b i (Z p) = Z p := by
  cases i
  · exact p3mx_K_zero p z b
  · change U p (K p z b (Z p)) = Z p
    rw [p3mx_K_zero,p3ar_transport_zero]

theorem p3mx_product (p : N) (z : TreeZ) (b : TreeN) (i j k l : Bool) (x : H p) :
    p3mxE p z b i j (p3mxE p z b k l x) =
      if j=k then p3mxE p z b i l x else Z p := by
  unfold p3mxE
  rw [p3mx_RL]
  by_cases h : j=k
  · rw [ite_eq_left h,ite_eq_left h,p3mx_R_supported]
  · rw [ite_eq_right h,ite_eq_right h,p3mx_L_zero]

theorem p3mx_transpose (p : N) (z : TreeZ) (b : TreeN) (i j : Bool) (x y : H p) :
    ip p (p3mxE p z b i j x) y = ip p x (p3mxE p z b j i y) := by
  unfold p3mxE
  rw [p3mx_L_adj,omegaHaarCompletion_pair_comm _ (p3mxR p z b j x),
    ← p3mx_L_adj p z b j,omegaHaarCompletion_pair_comm _ (p3mxL p z b j _)]

theorem p3mx_entries_are_actual (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    p3mxE p z b false false x = K p z b x ∧
    p3mxE p z b false true x = G p z b x ∧
    p3mxE p z b true false x = F p z b x ∧
    p3mxE p z b true true x = K p (n z) b x := by
  refine ⟨p3ao_layer_idem p z b x,p3ao_layer_idem p z b (B p x),?_,p3ao_FG p z b x⟩
  change U p (K p z b (K p z b x)) = U p (K p z b x)
  rw [p3ao_layer_idem]

theorem p3mx_orthonormal_test (p : N) (z : TreeZ) (b : TreeN) (i j : Bool) (x : H p)
    (hx : K p z b x = x) (hu : ip p x x = 𝟙) :
    ip p (p3mxL p z b i x) (p3mxL p z b j x) = if i=j then 𝟙 else 𝟘 := by
  rw [p3mx_L_adj,p3mx_RL]
  by_cases h : i=j
  · rw [ite_eq_left h,ite_eq_left h,hx,hu]
  · rw [ite_eq_right h,ite_eq_right h,omegaHaarCompletion_pair_zero_right]

theorem p3mx_matrix_unit_read (p : N) (z : TreeZ) (b : TreeN) (a i j d : Bool) (x : H p)
    (hx : K p z b x = x) (hu : ip p x x = 𝟙) :
    ip p (p3mxL p z b a x) (p3mxE p z b i j (p3mxL p z b d x)) =
      if a=i ∧ j=d then 𝟙 else 𝟘 := by
  unfold p3mxE
  rw [p3mx_RL]
  by_cases h : j=d
  · rw [ite_eq_left h,hx,p3mx_orthonormal_test p z b _ _ x hx hu]
    simp only [h,and_true]
  · rw [ite_eq_right h,p3mx_L_zero,omegaHaarCompletion_pair_zero_right]
    simp only [h,and_false,ite_false]

def p3mxCombination (p : N) (z : TreeZ) (b : TreeN) (m : Bool → Bool → TreeR QStar)
    (x : H p) : H p :=
  ad p (ad p (sc p (m false false) (p3mxE p z b false false x))
    (sc p (m false true) (p3mxE p z b false true x)))
    (ad p (sc p (m true false) (p3mxE p z b true false x))
      (sc p (m true true) (p3mxE p z b true true x)))

theorem p3mx_read_combination (z : TreeZ) (b : TreeN) (m : Bool → Bool → TreeR QStar) (a d : Bool) :
    let x := p3aoUnit z b
    ip (s z) (p3mxL (s z) z b a x) (p3mxCombination (s z) z b m (p3mxL (s z) z b d x)) = m a d := by
  let x := p3aoUnit z b
  obtain ⟨hx,hu⟩ := p3ao_explicit_unit_start z b
  change ip (s z) (p3mxL (s z) z b a x) (p3mxCombination (s z) z b m (p3mxL (s z) z b d x)) = _
  unfold p3mxCombination
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    p3mx_matrix_unit_read (s z) z b _ _ _ _ x hx hu]
  cases a <;> cases d <;> simp only [Bool.false_eq_true,Bool.true_eq_false,and_true,and_false,
    ite_true,ite_false,mul_one,mul_zero,zero_add,add_zero]

theorem p3mx_faithful (z : TreeZ) (b : TreeN) :
    Function.Injective (p3mxCombination (s z) z b) := by
  intro m m' he
  funext a d
  let x := p3aoUnit z b
  have hh := congrArg (fun T => ip (s z) (p3mxL (s z) z b a x) (T (p3mxL (s z) z b d x))) he
  change ip (s z) (p3mxL (s z) z b a x) (p3mxCombination (s z) z b m (p3mxL (s z) z b d x)) =
    ip (s z) (p3mxL (s z) z b a x) (p3mxCombination (s z) z b m' (p3mxL (s z) z b d x)) at hh
  exact (p3mx_read_combination z b m a d).symm.trans (hh.trans (p3mx_read_combination z b m' a d))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3mx_L_adj
#print axioms LocalStar.Rootless.p3mx_K_zero
#print axioms LocalStar.Rootless.p3mx_KF
#print axioms LocalStar.Rootless.p3mx_GK
#print axioms LocalStar.Rootless.p3mx_RL
#print axioms LocalStar.Rootless.p3mx_R_supported
#print axioms LocalStar.Rootless.p3mx_L_zero
#print axioms LocalStar.Rootless.p3mx_product
#print axioms LocalStar.Rootless.p3mx_transpose
#print axioms LocalStar.Rootless.p3mx_entries_are_actual
#print axioms LocalStar.Rootless.p3mx_orthonormal_test
#print axioms LocalStar.Rootless.p3mx_matrix_unit_read
#print axioms LocalStar.Rootless.p3mx_read_combination
#print axioms LocalStar.Rootless.p3mx_faithful
