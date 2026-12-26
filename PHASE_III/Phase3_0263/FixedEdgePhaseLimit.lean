import Phase3_0263.FixedEdgePhase

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.FixedEdgePhaseLimit
open EdgeReturn FixedEdgeMatrix FixedEdgeEntryLimit FixedEdgePhase StarCompression PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "t" => omegaRealTwo
local notation "J" k => Child (r248Arity k)
local notation "L" => TreeN.PathLE
local notation "half" => ofQ (eps (K := QStar) TreeN.one)

def rho (k : TreeN) : F := 𝟙 + -ofQ (inv (r249P k))

theorem rho_gainQ (k m : TreeN) :
    (𝟙 + -inv (r249P m)) * (𝟙 + -gain k m) = 𝟙 + -inv (r249P k) := by
  let q := r249P k
  let h := r249P m
  have hq : q ≠ 𝟘 := omegaNoteArity_ne_zero (s k)
  have hh : h ≠ 𝟘 := omegaNoteArity_ne_zero (s m)
  have hh' : r249M m ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) m
  have hden : 𝟙 + -inv h = inv h * r249M m := by
    rw [← r249_p_minus_one]
    change 𝟙 + -inv h = inv h * (h + -𝟙)
    rw [left_distrib,inv_mul_cancel' hh,mul_neg,mul_one]
  have hc : (𝟙 + -inv h) * inv (r249M m) = inv h := by
    rw [hden,mul_assoc,mul_inv_cancel' hh',mul_one]
  change ((𝟙 + -inv h) * (𝟙 + -(inv q * ((h + -q) * inv (r249M m))))) =
    𝟙 + -inv q
  rw [left_distrib,mul_one,mul_neg,
    mul_left_comm (𝟙 + -inv h) (inv q),mul_left_comm (𝟙 + -inv h) (h + -q),hc,
    right_distrib,mul_inv_cancel' hh,neg_mul,left_distrib,mul_one,mul_neg,← mul_assoc,
    inv_mul_cancel' hq,one_mul,neg_add,neg_neg]
  rw [add_assoc (𝟙 : QStar),add_left_comm (-inv h) (-inv q),neg_add_cancel,add_zero]

theorem rho_gain (k m : TreeN) :
    rho m * (𝟙 + -ofQ (gain k m)) = rho k := by
  have h := congrArg (ofQ (K := QStar)) (rho_gainQ k m)
  simp only [ofQ_mul,ofQ_add,ofQ_one,ofQ_neg] at h
  exact h

def cosineRead (k m n : TreeN) : F := half * doubledCos (trace k m) n

theorem cosine_defect (k m n : TreeN) :
    cosineRead k m n + -𝟙 = (𝟙 + -ofQ (gain k m))*amplitude k m n := by
  have hf : half*t = 𝟙 := (mul_comm half t).trans r165Two_half
  unfold cosineRead
  rw [actual_scale,left_distrib,mul_assoc t,← mul_assoc half t,hf,one_mul,
    add_comm (𝟙 : F),add_assoc,add_neg_cancel,add_zero]

theorem entry_cosine (p : N) (k m n : TreeN) (i j : J k) (hk : L k m) :
    signal p k i (UnaryPath.iterate (block p k m) n (root p k j)) =
      ofQ (pt i.idx j.idx) + (cosineRead k m n + -𝟙) *
        (rho m * (ofQ (pt i.idx j.idx) + -ofQ (inv (r249P k)))) := by
  let a := amplitude k m n
  let f : F := 𝟙 + -ofQ (gain k m)
  let d : F := ofQ (pt i.idx j.idx) + -ofQ (inv (r249P k))
  have h : (f*a)*(rho m*d) = a*(rho k*d) := by
    rw [mul_comm f a,mul_assoc a,← mul_assoc f,
      mul_comm f (rho m),rho_gain]
  rw [split_entry p k m n i j hk,root_pair,FixedEdgeMatrix.initial_mode,cosine_defect,h]
  unfold rho
  rw [ofQ_mul,ofQ_add,ofQ_add,ofQ_one,ofQ_neg]

theorem eventually_same {f g : TreeN → F} {c : F}
    (h : TreeR.ConvergesTo f c)
    (he : ∃ j, ∀ n, L j n → f n = g n) : TreeR.ConvergesTo g c := by
  intro k
  obtain ⟨i,hi⟩ := h k
  obtain ⟨j,hj⟩ := he
  refine ⟨TreeN.maxN i j,fun n hn => ?_⟩
  rw [← hj n (TreeN.le_of_maxN_le_right hn)]
  exact hi n (TreeN.le_of_maxN_le_left hn)

theorem fixed_labels (p : N) (q w steps : TreeN → TreeN)
    (i j : (n : TreeN) → J (q n)) (hq : Growing q) (hw : ∀ n, L (q n) (w n))
    (d phase : F) (hd : ∃ j₀, ∀ n, L j₀ n → ofQ (pt (i n).idx (j n).idx) = d)
    (hc : TreeR.ConvergesTo (fun n => cosineRead (q n) (w n) (steps n)) phase) :
    TreeR.ConvergesTo
      (fun n => signal p (q n) (i n) (UnaryPath.iterate (block p (q n) (w n))
        (steps n) (root p (q n) (j n)))) (phase*d) := by
  have hwg : Growing w := by
    intro k
    obtain ⟨n₀,h₀⟩ := hq k
    exact ⟨n₀,fun n hn => TreeN.le_trans (h₀ n hn) (hw n)⟩
  have hn := TreeR.converges_neg (inverse_width q hq)
  have hm := TreeR.converges_neg (inverse_width w hwg)
  rw [neg_zero] at hn hm
  have h₁ := TreeR.converges_add (const 𝟙) hm
  have hh : TreeR.ConvergesTo (fun n => ofQ (pt (i n).idx (j n).idx)) d := by
    apply eventually_same (const d)
    obtain ⟨j₀,hj₀⟩ := hd
    exact ⟨j₀,fun n hn => (hj₀ n hn).symm⟩
  have h₂ := TreeR.converges_add hh hn
  have he := TreeR.converges_mul h₁ h₂
  rw [add_zero,add_zero,one_mul] at he
  have hr := TreeR.converges_add hh
    (TreeR.converges_mul (TreeR.converges_add hc (const (-𝟙))) he)
  rw [right_distrib,neg_mul,one_mul,← add_assoc,add_comm d,add_assoc,add_neg_cancel,add_zero] at hr
  have hx : (fun n => signal p (q n) (i n) (UnaryPath.iterate (block p (q n) (w n))
      (steps n) (root p (q n) (j n)))) =
      (fun n => ofQ (pt (i n).idx (j n).idx) + (cosineRead (q n) (w n) (steps n) + -𝟙) *
        (rho (w n) * (ofQ (pt (i n).idx (j n).idx) + -ofQ (inv (r249P (q n)))))) := by
    funext n
    rw [entry_cosine p _ _ _ _ _ (hw n)]
  rw [hx]
  exact hr

end LocalStar.Rootless.FixedEdgePhaseLimit
