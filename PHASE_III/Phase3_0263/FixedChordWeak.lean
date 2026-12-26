import Phase3_0263.FixedChordLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.NativePhaseMetric CNNA.NativePhaseLinear CNNA.NativePhaseCayley CNNA.NativePhaseCompare CNNA.NativePhaseLimit CNNA.NativePhaseTransfer
namespace LocalStar.Rootless.FixedChordWeak
open FixedPhaseRotor NativeChord FixedChordLimit StarCompression EdgeReturn FixedEdgeEntryLimit FixedEdgePhaseLimit
local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "J" k => Child (r248Arity k)
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "L" => TreeN.PathLE
local notation "t" => omegaRealTwo
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "E" => (fun j => ofQ (eps (K := QStar) j))
local notation "Conv" => TreeR.ConvergesTo

theorem cancel_bound {a x y : F} (ha : 𝟙 ≤ a) (hh : a*x ≤ a*y) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro hl
  exact TreeR.not_lt_of_le hh (TreeR.mul_lt_mul_of_pos_left
    (TreeR.lt_of_lt_of_le TreeR.zero_lt_one ha) hl)

theorem div_zero {f b : TreeN → F} (hb : ∃ j, ∀ i, L j i → 𝟙 ≤ b i)
    (hf : Conv (fun i => b i*f i) 𝟘) : Conv f 𝟘 := by
  intro k
  obtain ⟨j,hj⟩ := hf k
  obtain ⟨m,hm⟩ := hb
  refine ⟨TreeN.maxN j m,fun i hi => ?_⟩
  have hd := hm i (TreeN.le_of_maxN_le_right hi)
  obtain ⟨h0,h1⟩ := hj i (TreeN.le_of_maxN_le_left hi)
  have he := TreeR.mul_le_mul_of_nonneg_left (eps_nonnegR k) hd
  rw [mul_one,mul_comm (E k) (b i)] at he
  rw [zero_add] at h0
  rw [zero_add]
  constructor
  · exact cancel_bound hd (TreeR.le_trans h0 he)
  · apply cancel_bound hd
    rw [mul_zero,left_distrib]
    exact TreeR.le_trans h1 (TreeR.add_le_add_left _ he)

theorem add_zero_limit {f : TreeN → F} {x : F}
    (h : Conv (fun i => f i + -x) 𝟘) : Conv f x := by
  have hh := TreeR.converges_add h (const x)
  rw [zero_add] at hh
  have he : (fun i => f i + -x+x) = f := by
    funext i
    rw [add_assoc,neg_add_cancel,add_zero]
  rw [he] at hh
  exact hh

theorem weight_limit (q w : TreeN → TreeN) (hq : Growing q) (hw : ∀ i, TreeN.PathLT (q i) (w i)) :
    Conv (fun i => weight (q i) (w i)) 𝟙 := by
  have hg : Growing w := by
    intro k
    obtain ⟨j,hj⟩ := hq k
    exact ⟨j,fun i hi => TreeN.le_trans (hj i hi) (TreeN.le_of_lt (hw i))⟩
  have hp := TreeR.converges_mul (rho_limit q hq) (rho_limit w hg)
  rw [mul_one] at hp
  let b := fun i => weight (q i) (w i)
  have hh : Conv (fun i => (𝟙+b i)*(b i+ -𝟙)) 𝟘 := by
    have hz := TreeR.converges_add hp (const (-𝟙))
    rw [add_neg_cancel] at hz
    have eq : (fun i => (𝟙+b i)*(b i+ -𝟙)) =
        (fun i => rho (q i)*rho (w i)+ -𝟙) := by
      funext i
      have h : (𝟙+b i)*(b i+ -𝟙) = b i*b i+ -𝟙 := by
        let a := PE.var o
        exact polyCheck_sound (lookup [b i]) (show polyCheck ((PE.one+a)*(a + -PE.one)) (a*a + -PE.one) = true from by decide +kernel)
      rw [h]
      change r84C_sqrtR (rho (q i)*rho (w i))*r84C_sqrtR (rho (q i)*rho (w i))+ -𝟙 = _
      rw [r84C_sqrtR_square _ (c109_mul_nonneg (rho_nonneg _) (rho_nonneg _))]
    rw [eq]
    exact hz
  apply add_zero_limit
  apply div_zero (b := fun i => 𝟙+b i) _ hh
  refine ⟨o,fun i _ => ?_⟩
  have he := TreeR.add_le_add_left (𝟙 : F) (r84C_sqrtR_nonneg (rho (q i)*rho (w i)))
  rw [add_zero] at he
  exact he

theorem unweight {b y : TreeN → F} {x : F} (hb : Conv b 𝟙)
    (hy : Conv (fun i => b i*y i) x) : Conv y x := by
  have he := TreeR.converges_mul hb (const (-x))
  rw [one_mul] at he
  have hh := TreeR.converges_add hy he
  rw [add_neg_cancel] at hh
  have h := TreeR.converges_mul (const t) hh
  rw [mul_zero] at h
  have eq : (fun i => t*(b i*y i+b i*(-x))) = (fun i => (t*b i)*(y i+ -x)) := by
    funext i
    rw [← left_distrib,← mul_assoc]
  rw [eq] at h
  apply add_zero_limit
  apply div_zero (b := fun i => t*b i) _ h
  obtain ⟨j,hj⟩ := hb TreeN.one
  refine ⟨j,fun i hi => ?_⟩
  have hl := (hj i hi).2
  have hf := TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hl
  change t*𝟙 ≤ t*(b i+ofQ (eps (K := QStar) TreeN.one)) at hf
  rw [mul_one,left_distrib,r165Two_half] at hf
  have h' : (𝟙 : F) + 𝟙 ≤ t*b i+𝟙 := hf
  have hn := TreeR.add_le_add_right (-𝟙) h'
  rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hn
  exact hn

theorem scaled_chord (p : N) (q w r : TreeN → TreeN) (i : (j : TreeN) → J (q j)) (x : F)
    (hq : Growing q) (hw : ∀ j, TreeN.PathLT (q j) (w j))
    (h : Conv (fun j => count (r j)*delta p (q j) (w j) (i j)) x) :
    Conv (fun j => count (r j)*d (q j) (w j)) x := by
  apply unweight (weight_limit q w hq hw)
  have he : (fun j => count (r j)*delta p (q j) (w j) (i j)) =
      (fun j => weight (q j) (w j)*(count (r j)*d (q j) (w j))) := by
    funext j
    rw [delta_factor p _ _ _ (hw j),mul_left_comm]
  rw [← he]
  exact h

theorem scalar_limit (p : N) (q w r : TreeN → TreeN) (i : (j : TreeN) → J (q j)) (x l : F)
    (hq : Growing q) (hw : ∀ j, TreeN.PathLT (q j) (w j))
    (hx : 𝟘 ≤ x) (h : Conv (fun j => count (r j)*delta p (q j) (w j) (i j)) x)
    (hl : PhaseLimit x l) : Conv (fun j => cosineRead (q j) (w j) (r j)) l := by
  have hp := power_limit (fun j => turn (q j) (w j)) r (fun j => d (q j) (w j)) x l
      (fun j => turn_unit _ _ (hw j)) (fun j => chord_nonneg _)
      (fun j => chord_defect _ (turn_unit _ _ (hw j)) (turn_im _ _ (hw j)))
      (d_limit q w hq hw) (scaled_chord p q w r i x hq hw h) hx hl
  have he : (fun j => cosineRead (q j) (w j) (r j)) =
      (fun j => (r240Powers (turn (q j) (w j)) (r j)).1) := by
    funext j
    exact cosine_power _ _ (mu_bounds _ _ (hw j)).1 (mu_bounds _ _ (hw j)).2 _
  rw [he]
  exact hp

theorem chord_scaled_weak_limit (p : N) (q w r : TreeN → TreeN) (i : (j : TreeN) → J (q j)) (x : F)
    (hq : Growing q) (hw : ∀ j, TreeN.PathLT (q j) (w j))
    (hx : 𝟘 ≤ x) (h : Conv (fun j => count (r j)*delta p (q j) (w j) (i j)) x) :
    ∃ l, PhaseLimit x l ∧ ∀ u v : H p,
      Conv (fun j => B p (FixedEdgeOffRow.action p q w r j u) v)
        (B p (FixedCarrierClock.visible p l u) v) := by
  obtain ⟨l,hl⟩ := phase_exists x hx
  refine ⟨l,hl,fun u v => ?_⟩
  exact FixedCarrierClockLimit.fixed_carrier_weak_limit p q w r l hq
    (fun j => TreeN.le_of_lt (hw j)) (phase_square_le hl)
    (scalar_limit p q w r i x l hq hw hx h hl) u v

end LocalStar.Rootless.FixedChordWeak
