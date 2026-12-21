import Phase3_0256.CR91d2748cRayConvergence

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.OrbitShift CNNA.PortHolonomy CNNA.FeedbackLaw
open CNNA.PairedRadiation CNNA.WeightedPair

namespace CNNA.OutsideBank

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "Q" => r73HaarSqDist
local notation "D" => omegaHaarCompletion_difference
local notation "I" => UnaryPath.iterate
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "L" => cl104Pow r
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "M" => MemoryGeometry.ray p c b t
local notation "T" => translate p c b t weak

local notation "H" => OmegaHaarNamedEnergyCauchy p
local notation "J" => omegaHaarNamedEnergy_class p
local notation "W" => RayConvergence.trainImage p c b t weak

def Named (f : V p → V p) : Prop := ∃ g : H → H, ∀ x, J (g x) = f (J x)

theorem compose {f g : V p → V p} (hf : Named p f) (hg : Named p g) :
    Named p (fun x => f (g x)) := by
    obtain ⟨l,hl⟩ := hf
    obtain ⟨m,hm⟩ := hg
    exact ⟨fun x => l (m x),fun x => (hl _).trans (congrArg f (hm x))⟩

theorem reflection (k : K) (v : V p) : Named p (ffOutletRankReflection p k v) := by
    obtain ⟨z,rfl⟩ := TreeR.exists_rep k
    refine Quotient.inductionOn v ?_
    intro y
    exact ⟨fun x => ffNamedDifference p x
        (omegaHaarNamedScale p (mulSeq z (ffNamedPairScalar p y x)) y),fun _ => rfl⟩

theorem bridge (g : FFLateralSite) (k : Child (r248Arity g.arity)) :
    Named p (ewBridgeOutletInv p g k b) := by
    have hh : Named p (ffLateralLimit p g true) := ⟨ffNamedDirectionLimit p g true,fun _ => rfl⟩
    let m := ffFoilCellMixNormal p g.node g.arity k g.out o o
    let a := ffFoilAdjacentCoord b
    unfold ewBridgeOutletInv ffFoilCellReflect
    exact compose p (reflection p omegaRealTwo (m 𝟘 𝟙))
        (compose p (reflection p omegaRealTwo (m a.2 (-a.1))) hh)

theorem inverse_named : Named p G := by
    have hs : Named p (MemoryLaw.select p c b t weak) := by
        cases weak
        · exact ⟨fun x => x,fun _ => rfl⟩
        · exact reflection p t (MemoryGeometry.normFlip p c b)
    unfold MemoryLaw.inverse MemoryGeometry.leak
    exact compose p (bridge p b c.g.first c.k) (compose p (bridge p b c.g.second c.k)
        (compose p (reflection p 𝟙 (MemoryGeometry.normLeak p c b)) hs))

theorem scalar_powers (x : K) : ∃ w : TreeN → CSeq QStar, ∀ n,
    mkR (w n) = cl104Pow x n := by
    obtain ⟨z,rfl⟩ := TreeR.exists_rep x
    refine ⟨fun n => I (mulSeq z) n (constSeq 𝟙),?_⟩
    intro n
    induction n with
    | nil => rfl
    | cons hd n ih =>
        cases hd
        exact congrArg (fun y => mkR z * y) ih

theorem lift_iterate (g : H → H) (hg : ∀ x, J (g x) = G (J x)) (x : H) (n : TreeN) :
    J (I g n x) = I G n (J x) := by
    induction n with
    | nil => rfl
    | cons hd n ih =>
        cases hd
        exact (hg _).trans (congrArg G ih)

def sums (x : H) (y : TreeN → H) : TreeN → H
    | [] => x
    | _ :: m => omegaHaarNamedSum p (y m) (sums x y m)

theorem train_named (u : C) (d : Bool) : ∃ y : TreeN → H, ∀ n, J (y n) = W u d n := by
    obtain ⟨g,hg⟩ := inverse_named p c b t weak
    obtain ⟨w,hw⟩ := scalar_powers r
    obtain ⟨z,hz⟩ : ∃ x : H, J x = Z p := Quotient.exists_rep (Z p)
    let pulse (i : Bool) := write p c o (P u (shape b i))
    obtain ⟨e,he⟩ : ∃ x : H, J x = pulse false := Quotient.exists_rep (pulse false)
    obtain ⟨f,hf⟩ : ∃ x : H, J x = pulse true := Quotient.exists_rep (pulse true)
    let a (i : Bool) := if i then f else e
    have ha (i : Bool) : J (a i) = pulse i := by
        cases i
        · exact he
        · exact hf
    let part (n : TreeN) := omegaHaarNamedScale p (w n) (I g (s n) (a (orders weak d n)))
    refine ⟨sums p z part,?_⟩
    intro n
    induction n with
    | nil => exact hz
    | cons hd n ih =>
        cases hd
        have h₀ : J (part n) = S p (L n) (T o (s n) (P u (shape b (orders weak d n)))) := by
            change S p (mkR (w n)) (J (I g (s n) (a (orders weak d n)))) = _
            rw [hw,lift_iterate p c b t weak g hg,ha]
            rfl
        change A p (J (part n)) (J (sums p z part n)) = _
        rw [h₀,ih]
        rfl

def modulus (k : TreeN) : TreeN :=
    archBound ((natCast (twoPow (s (s k))) : QStar) * inv (cl104BetaSqQ b))

theorem tail_bound (k n : TreeN) (hn : TreeN.PathLE (modulus b k) n) :
    L n * L n ≤ ofQ (eps (s (s k))) := by
    let x := (natCast (twoPow (s (s k))) : QStar) * inv (cl104BetaSqQ b)
    have hp := cl104_beta_sq_pos b
    have hle := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt hp)
        (TOField.le_trans (le_archBound x) (TOField.natCast_le hn))
    unfold x at hle
    rw [mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos hp),mul_one] at hle
    obtain ⟨ha,hb⟩ := PaperFOutletLimit.tail_dyadic b n (s (s k)) hle
    have e₁ : ofQ (eps (s (s k)) : QStar) ≤ ofQ 𝟙 := ofQ_le_ofQ (eps_le_one _)
    rw [ofQ_one] at e₁
    have e₂ := TreeR.mul_le_mul_of_nonneg_left ha (TreeR.le_trans hb e₁)
    rw [mul_one] at e₂
    exact TreeR.le_trans e₂ hb

theorem cauchy (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u)
    (d : Bool) (y : TreeN → V p)
    (h : ∀ n, Acts p c b t weak u (partialTrain p c b t weak d n) (y n)) :
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p (y n))
        (modulus b) := by
    apply (r73_haarCauchy_iff_sqDist p y (modulus b)).2
    intro k n m hn hm
    have e (i j : TreeN) := PortHolonomy.sum_pair p c b t weak ht u hu (h i) (h j)
    have he : Q p (y n) (y m) =
        Q p (partialTrain p c b t weak d n) (partialTrain p c b t weak d m) := by
        simp only [r73HaarSqDist,← omegaHaarCompletion_pair_self,
            omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,e]
    rw [he]
    apply TreeR.le_trans (p3j_sqdist_triangle_bound p _ (M d) _)
    rw [p3g_sqdist_symm p _ (M d),tail_energy p c b t weak ht,tail_energy p c b t weak ht,
        ← omegaRealFourEps_shift k]
    exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (tail_bound b k n hn))
        (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (tail_bound b k m hm))

theorem train_limit (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (d : Bool) :
    ∃ x, OmegaHaarCompletionConverges p (W u d) x := by
    obtain ⟨y,hy⟩ := train_named p c b t weak u d
    exact omegaHaarCompletion_complete_of_named p _ (modulus b)
        (cauchy p c b t weak ht u hu d _ (RayConvergence.partial_action p c b t weak ht u d)) y hy

theorem existence (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) :
    ∃ f, RayLaw p c b t weak u f := by
    obtain ⟨x,hx⟩ := train_limit p c b t weak ht u hu false
    obtain ⟨y,hy⟩ := train_limit p c b t weak ht u hu true
    refine ⟨fun d => if d then y else x,?_⟩
    apply (RayConvergence.partial_iff p c b t weak ht u hu _).mpr
    intro d
    cases d
    · exact hx
    · exact hy

theorem joint (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (f : Bool → V p)
    (hf : RayLaw p c b t weak u f) (d : Bool) : MovingSupport.Joint p c b t weak (f d) := by
    apply (SingleOrbit.joint_iff p c b t weak _).mpr
    intro X hX hM
    apply hX.closed _ ((RayConvergence.partial_iff p c b t weak ht u hu _).mp hf d)
    intro n
    have hh := RayConvergence.partial_action p c b t weak ht u d n
    exact finite_inside p c b t weak ht (endpoints p c b t weak u hh).2 X hX hM

local notation "R" => FiniteTurns.turn p c b t weak
local notation "En" => omegaHaarCompletion_energy

theorem sum_limit (xs ys : TreeN → V p) (x y : V p)
    (hx : OmegaHaarCompletionConverges p xs x) (hy : OmegaHaarCompletionConverges p ys y) :
    OmegaHaarCompletionConverges p (fun n => A p (xs n) (ys n)) (A p x y) := by
    have he (z w : V p) : D p z (S p (-𝟙) w) = A p z w := by
        apply omegaHaarCompletion_pair_ext p
        intro v
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
            neg_mul,one_mul,neg_neg,omegaHaarCompletion_pair_add_right]
    have hh := MarkSpan.sub_limit p _ _ _ _ hx (MarkSpan.scaled_limit p _ _ hy (-𝟙))
    simp only [he] at hh
    exact hh

theorem limit_energy (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (x a : V p)
    (hx : OmegaHaarCompletionConverges p (fun n => R u n x) a) : En p a = En p x := by
    have h := p3g_strong_energy_converges p _ _ hx
    have he (n : TreeN) : En p (R u n x) = En p x := by
        rw [← omegaHaarCompletion_pair_self,FiniteTurns.pair p c b t weak ht u hu,
            omegaHaarCompletion_pair_self]
    simp only [he] at h
    exact TreeR.limit_unique h (omegaRealConverges_constant _)

theorem limit_pair (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (x y a z : V p)
    (hx : OmegaHaarCompletionConverges p (fun n => R u n x) a)
    (hy : OmegaHaarCompletionConverges p (fun n => R u n y) z) :
    B p a z = B p x y := by
    have hs : OmegaHaarCompletionConverges p (fun n => R u n (A p x y)) (A p a z) := by
        simp only [FiniteTurns.add p c b t weak ht u hu]
        exact sum_limit p _ _ _ _ hx hy
    have he := limit_energy p c b t weak ht u hu
    unfold omegaHaarCompletion_pair
    rw [he _ _ hs,he _ _ hx,he _ _ hy]

theorem gram (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) (f : Bool → V p)
    (hf : RayLaw p c b t weak u f) (d e : Bool) : B p (f d) (f e) = B p (M d) (M e) :=
    limit_pair p c b t weak ht u hu _ _ _ _
        (RayConvergence.converges p c b t weak ht u hu f hf d)
        (RayConvergence.converges p c b t weak ht u hu f hf e)

theorem complete (ht : (𝟙+r)*t=𝟙) (u : C) (hu : r173RotationUnit u) :
    ∃ f, RayLaw p c b t weak u f ∧ (∀ g, RayLaw p c b t weak u g → g = f) ∧
        (∀ d, MovingSupport.Joint p c b t weak (f d)) ∧
        (∀ d e, B p (f d) (f e) = B p (M d) (M e)) ∧
        (∀ d, OmegaHaarCompletionConverges p (fun n => R u n (M d)) (f d)) ∧
        ((∀ d, MovingFrame.member p c b t weak o (f d)) ↔ weak=false ∨ u=r173RotationInv u) := by
    obtain ⟨f,hf⟩ := existence p c b t weak ht u hu
    have h₀ (g : Bool → V p) (hg : RayLaw p c b t weak u g) : g = f :=
        funext (ray_unique p c b t weak ht u g f hg hf)
    refine ⟨f,hf,h₀,joint p c b t weak ht u hu f hf,gram p c b t weak ht u hu f hf,
        RayConvergence.converges p c b t weak ht u hu f hf,?_⟩
    rw [← RayTurn.classification p c b t ht weak u]
    constructor
    · exact fun h => ⟨f,hf,h⟩
    · rintro ⟨g,hg,hm⟩
      rw [h₀ g hg] at hm
      exact hm

end CNNA.OutsideBank
