import EdgeKernel

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "E" => OmegaOrientedEdge o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_scale

structure Shift (p : OmegaNode o) where
    S : H p → H p
    T : H p → H p
    isom : ∀ x y, B p (S x) (S y) = B p x y
    adj : ∀ x y, B p x (T y) = B p (S x) y

def repeatMap {A : Type} (f : A → A) : TreeN → A → A
    | [], x => x
    | _::n, x => f (repeatMap f n x)

variable {p : OmegaNode o}

namespace Shift

def W (L : Shift p) (x : H p) :=
    omegaHaarCompletion_add p x (omegaHaarCompletion_neg p (L.S (L.T x)))

def layer (L : Shift p) (m n : TreeN) (x : H p) :=
    repeatMap L.S m (L.W (repeatMap L.T n x))

theorem left_inverse (L : Shift p) (x : H p) : L.T (L.S x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [L.adj,L.isom]

theorem adj' (L : Shift p) (x y : H p) : B p x (L.S y) = B p (L.T x) y := by
    rw [omegaHaarCompletion_pair_comm,← L.adj,omegaHaarCompletion_pair_comm]

theorem pair_W (L : Shift p) (x y : H p) :
        B p x (L.W y) = B p x y + -B p (L.T x) (L.T y) := by
    rw [W,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,L.adj']

theorem W_kernel (L : Shift p) (x : H p) : L.T (L.W x) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [L.adj,L.pair_W,L.left_inverse,← L.adj,add_neg_cancel,omegaHaarCompletion_pair_zero_right]

theorem W_projection (L : Shift p) (x : H p) : L.W (L.W x) = L.W x := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [L.pair_W,L.W_kernel,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem W_fixed (L : Shift p) (x : H p) : L.W x = x ↔ L.T x = Z p := by
    constructor
    · intro he
      rw [← he,L.W_kernel]
    · intro ht
      apply omegaHaarCompletion_pair_ext p
      intro y
      rw [L.pair_W,ht,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem W_symmetric (L : Shift p) (x y : H p) : B p x (L.W y) = B p (L.W x) y := by
    rw [omegaHaarCompletion_pair_comm p (L.W x),L.pair_W,L.pair_W,
        omegaHaarCompletion_pair_comm p x,omegaHaarCompletion_pair_comm p (L.T x)]

theorem pair_W_self (L : Shift p) (x : H p) :
        B p (L.W x) (L.W x) = B p x x + -B p (L.T x) (L.T x) := by
    rw [← L.W_symmetric,L.W_projection,L.pair_W]

theorem repeat_succ {A : Type} (f : A → A) (m : TreeN) (x : A) :
        repeatMap f m (f x) = f (repeatMap f m x) := by
    induction m with
    | nil => rfl
    | cons i m ih =>
        rw [repeatMap,ih]
        rfl

theorem pair_power (L : Shift p) (x y : H p) (m : TreeN) :
        B p x (repeatMap L.S m y) = B p (repeatMap L.T m x) y := by
    induction m generalizing x with
    | nil => rfl
    | cons i m ih =>
        rw [repeatMap,L.adj',ih,repeat_succ L.T]
        rfl

theorem layer_pair (L : Shift p) (x y : H p) (m n : TreeN) :
        B p x (L.layer m n y) = B p (repeatMap L.T m x) (repeatMap L.T n y) +
            -B p (repeatMap L.T (s m) x) (repeatMap L.T (s n) y) := by
    rw [layer,L.pair_power,L.pair_W]
    rfl

theorem finite_resolution (L : Shift p) (x y : H p) (N : TreeN) :
        sumBelow (fun n => B p x (L.layer n n y)) N =
        B p x y + -B p (repeatMap L.T N x) (repeatMap L.T N y) := by
    induction N with
    | nil => exact (add_neg_cancel _).symm
    | cons i n ih =>
        rw [sumBelow,ih,L.layer_pair,add_assoc,← add_assoc (-B p (repeatMap L.T n x)
            (repeatMap L.T n y)),neg_add_cancel,zero_add]
        rfl

theorem energy_resolution (L : Shift p) (x : H p) (N : TreeN) :
        sumBelow (fun n => B p (L.W (repeatMap L.T n x)) (L.W (repeatMap L.T n x))) N =
        B p x x + -B p (repeatMap L.T N x) (repeatMap L.T N x) := by
    rw [← L.finite_resolution]
    apply congrArg (fun f => sumBelow f N)
    funext n
    rw [L.pair_W_self,L.layer_pair]
    rfl

def Weighted (L : Shift p) (w : TreeN → R) :=
    ∀ x e, B p (L.S x) (U p e) = w e.2 * B p x (U p (previous e))

theorem back_unit (L : Shift p) (w : TreeN → R) (hw : L.Weighted w) (e : E) :
        L.T (U p e) = D p (w e.2) (U p (previous e)) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [L.adj,hw,omegaHaarCompletion_pair_scale_right]

theorem back_scale (L : Shift p) (t : R) (x : H p) :
        L.T (D p t x) = D p t (L.T x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [L.adj,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,L.adj]

theorem back_path (L : Shift p) (w : TreeN → R) (hw : L.Weighted w) (e : E) (n : TreeN) :
        repeatMap L.T n (U p e) = D p (amplitude w e n) (U p (ancestor e n)) := by
    induction n with
    | nil => exact (omegaHaarCompletion_scale_one _ _).symm
    | cons i n ih =>
        rw [repeatMap,ih,L.back_scale,L.back_unit w hw,omegaHaarCompletion_scale_mul]
        rfl

theorem unit_pair (p : OmegaNode o) (f e : E) :
        B p (U p f) (U p e) = if f = e then 𝟙 else 𝟘 := by
    split
    · rename_i h
      rw [h,r163EdgeUnit_pair_self]
    · rename_i h
      exact r163EdgeUnit_pair_distinct p f e (Ne.symm h)

theorem layer_unit (L : Shift p) (w : TreeN → R) (hw : L.Weighted w) (f e : E) (m n : TreeN) :
        B p (U p f) (L.layer m n (U p e)) = block w f e m n := by
    rw [layer_pair,L.back_path w hw f m,L.back_path w hw e n]
    change B p (D p (amplitude w f m) (U p (ancestor f m)))
        (D p (amplitude w e n) (U p (ancestor e n))) +
        -B p (L.T (repeatMap L.T m (U p f))) (L.T (repeatMap L.T n (U p e))) = _
    rw [L.back_path w hw f m,L.back_path w hw e n,L.back_scale,L.back_scale,
        L.back_unit w hw,L.back_unit w hw]
    simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,unit_pair]
    rw [block,defect,left_distrib,mul_neg,← mul_assoc,mul_comm (amplitude w e n) (amplitude w f m)]
    by_cases h : previous (ancestor f m) = previous (ancestor e n)
    · rw [ite_eq_left h,ite_eq_left h,mul_one,
          mul_left_comm (w (ancestor e n).2) (amplitude w f m),
          mul_comm (w (ancestor e n).2), ← mul_assoc (amplitude w e n),
          mul_comm (amplitude w e n) (amplitude w f m)]
    · rw [ite_eq_right h,ite_eq_right h,mul_zero,mul_zero,mul_zero,mul_zero,mul_zero]

theorem orthogonal_layers (L : Shift p) (x y : H p) (m n : TreeN) (hne : m ≠ n) :
        B p (repeatMap L.S m (L.W x)) (repeatMap L.S n (L.W y)) = 𝟘 := by
    induction m generalizing n with
    | nil =>
        cases n with
        | nil => exact False.elim (hne rfl)
        | cons i n =>
            rw [repeatMap,repeatMap,L.adj',L.W_kernel,omegaHaarCompletion_pair_zero_left]
    | cons i m ih =>
        cases n with
        | nil =>
            rw [repeatMap,repeatMap,← L.adj,L.W_kernel,omegaHaarCompletion_pair_zero_right]
        | cons j n =>
            cases i
            cases j
            rw [repeatMap,repeatMap,L.isom]
            exact ih n (fun he => hne (congrArg TreeN.succ he))

def cut (L : Shift p) (y x : H p) (M N : TreeN) :=
    sumBelow (fun n => sumBelow (fun m =>
        ofQ (ffHistoryRawEntry m n) * B p y (L.layer m n x)) M) N

theorem cut_entry (L : Shift p) (w : TreeN → R) (hw : L.Weighted w)
        (f e : E) (M N : TreeN) :
        L.cut (U p f) (U p e) M N = rectangle w f e M N := by
    unfold cut rectangle entry
    simp only [L.layer_unit w hw]

theorem cut_child (L : Shift p) (w : TreeN → R) (hw : L.Weighted w)
        (e : E) (j M N : TreeN) (h : TreeN.PathLT N M) :
        L.cut (U p (next e j)) (U p e) M N = w j * edgePrefix w e N := by
    rw [L.cut_entry w hw,child_rectangle w e j M N h]

theorem sum_zero (f : TreeN → R) (hf : ∀ i, f i = 𝟘) (N : TreeN) : sumBelow f N = 𝟘 := by
    induction N with
    | nil => rfl
    | cons i n ih => rw [sumBelow,ih,hf,add_zero]

theorem cut_same_height (L : Shift p) (w : TreeN → R) (hw : L.Weighted w)
        (f e : E) (h : omegaHeight o f.1 = omegaHeight o e.1) (M N : TreeN) :
        L.cut (U p f) (U p e) M N = 𝟘 := by
    rw [L.cut_entry w hw,rectangle]
    apply sum_zero
    intro n
    apply sum_zero
    intro m
    by_cases he : m = n
    · rw [he,entry,ff_history_raw_diagonal,TreeR.ofQ_zero,zero_mul]
    have hn : omegaHeight o (ancestor f m).1 ≠ omegaHeight o (ancestor e n).1 := by
        intro heq
        have h₁ := ancestor_height f m
        rw [heq,h,← ancestor_height e n] at h₁
        exact he (TreeZ.ofN_injective (CRing.add_left_cancel h₁))
    rw [entry,block,defect_support _ _ _ hn,mul_zero,mul_zero]

theorem cut_limit_sign (L : Shift p) (w : TreeN → R) (hw : L.Weighted w)
        (hb : ∀ j, w j * w j ≤ 𝟙) (e : E) (j : TreeN) (hj : 𝟘 < w j)
        (c a : R) (hc : 𝟘 < c) (ht : TreeR.ConvergesTo (tailMass w e) 𝟘)
        (ha : TreeR.ConvergesTo
            (fun n => c * L.cut (U p (next e j)) (U p e) (s n) n) a) :
        𝟘 < a := by
    let d := ofQ (ffHistoryRawEntry (s TreeN.one) TreeN.one)
    have hd : (𝟘:R) < d := by
        have h := TreeR.ofQ_lt_ofQ (adjacent_pos TreeN.one)
        rw [TreeR.ofQ_zero] at h
        exact h
    have hg : TreeR.ConvergesTo (fun n => c * (w j * (d * (𝟙 + -tailMass w e n)))) (c * (w j * d)) := by
        have h := TreeR.converges_mul (omegaRealConverges_constant c)
            (TreeR.converges_mul (omegaRealConverges_constant (w j))
            (TreeR.converges_mul (omegaRealConverges_constant d)
            (TreeR.converges_add (omegaRealConverges_constant 𝟙) (TreeR.converges_neg ht))))
        rw [neg_zero,add_zero,mul_one] at h
        exact h
    apply TreeR.lt_of_lt_of_le (TreeR.mul_pos hc (TreeR.mul_pos hj hd))
    apply omegaConverges_le_of_pointwise _ _ _ _ hg ha
    intro n
    rw [L.cut_child w hw e j (s n) n (TreeN.lt_succ_self _)]
    exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hc)
        (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hj) (prefix_bounds w hb e n).1)

end Shift
end CNNA.WordPolar
