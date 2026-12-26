import Phase3_0263.FixedCarrierWeakExtension

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.FixedCarrierOperatorWeak
open FixedEdgeEntryLimit FixedCarrierWeakExtension

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "J" => OmegaOrientedEdge o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => r73HaarSqDist
local notation "U" => r163EdgeUnit
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add

structure Controlled (p : N) (T : H p → H p) : Prop where
  zero : T (Z p) = Z p
  add : ∀ x y, T (A p x y) = A p (T x) (T y)
  scale : ∀ c x, T (S p c x) = S p c (T x)
  energy : ∀ x, E p (T x) ≤ E p x
  distance : ∀ x y, D p (T x) (T y) ≤ D p x y

theorem finite_input (p : N) (T : TreeN → H p → H p) (V : H p → H p)
    (hT : ∀ n, Controlled p (T n)) (hV : Controlled p V) (y : H p)
    (h : ∀ e : J, TreeR.ConvergesTo (fun n => B p (T n (U p e)) y) (B p (V (U p e)) y))
    (G : List J) (a : J → F) :
    TreeR.ConvergesTo (fun n => B p (T n (r164EdgeSum p G a)) y) (B p (V (r164EdgeSum p G a)) y) := by
  induction G with
  | nil =>
    have he (V : H p → H p) (hV : Controlled p V) : B p (V (r164EdgeSum p [] a)) y = 𝟘 := by
      change B p (V (Z p)) y = 𝟘
      rw [hV.zero,omegaHaarCompletion_pair_zero_left]
    rw [show (fun n => B p (T n (r164EdgeSum p [] a)) y) = (fun _ => (𝟘 : F))
      from funext (fun n => he (T n) (hT n)),he V hV]
    exact const 𝟘
  | cons g G ih =>
    have he (Y : H p → H p) (hY : Controlled p Y) :
        B p (Y (r164EdgeSum p (g::G) a)) y =
          a g * B p (Y (U p g)) y + B p (Y (r164EdgeSum p G a)) y := by
      change B p (Y (A p (S p (a g) (U p g)) (r164EdgeSum p G a))) y = _
      rw [hY.add,hY.scale,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left]
    rw [show (fun n => B p (T n (r164EdgeSum p (g::G) a)) y) =
        (fun n => a g * B p (T n (U p g)) y + B p (T n (r164EdgeSum p G a)) y)
      from funext (fun n => he (T n) (hT n)),he V hV]
    exact TreeR.converges_add (TreeR.converges_mul (const (a g)) (h g)) ih

theorem weak_of_edges (p : N) (T : TreeN → H p → H p) (V : H p → H p)
    (hT : ∀ n, Controlled p (T n)) (hV : Controlled p V)
    (h : ∀ e f : J, TreeR.ConvergesTo (fun n => B p (T n (U p e)) (U p f))
        (B p (V (U p e)) (U p f))) (x y : H p) :
    TreeR.ConvergesTo (fun n => B p (T n x) y) (B p (V x) y) := by
  have hunit (u : J) : E p (U p u) = ofQ (natCast (K := QStar) (twoPow o)) := by
    rw [← omegaHaarCompletion_pair_self,r163EdgeUnit_pair_self]
    rfl
  have htest (e : J) : TreeR.ConvergesTo (fun n => B p (T n (U p e)) y) (B p (V (U p e)) y) :=
    all_tests p (fun n => T n (U p e)) (V (U p e)) o
      (fun n => TreeR.le_trans ((hT n).energy _) (hunit e ▸ TreeR.le_refl _))
      (TreeR.le_trans (hV.energy _) (hunit e ▸ TreeR.le_refl _)) (h e) y
  obtain ⟨m,hm,_⟩ := archimedean_abs (E p y)
  have hc : E p y ≤ ofQ (natCast (K := QStar) (twoPow m)) :=
    TreeR.le_trans (TreeR.le_of_lt hm)
      (ofQ_le_ofQ (natCast_le_twoPow_of_le (K := QStar) (TreeN.le_refl m)))
  intro k
  let l := s (s k)
  obtain ⟨M,hM⟩ := p3_exhaustion_residual_small p x ((l+l)+m)
  let G := omegaEdgeExhaustion M
  let z := r164EdgeProjection p G x
  have hz : D p x z ≤ ofQ (eps (K := QStar) ((l+l)+m)) :=
    hM M (TreeN.le_refl M)
  obtain ⟨j,hj⟩ := finite_input p T V hT hV y htest G (r164EdgeCoord p x) (s k)
  refine ⟨j,fun n hn => ?_⟩
  have ht := tail p y (T n x) (T n z) l m hc (TreeR.le_trans ((hT n).distance _ _) hz)
  have hb := tail p y (V x) (V z) l m hc (TreeR.le_trans (hV.distance _ _) hz)
  rw [omegaHaarCompletion_pair_comm p y (T n x),omegaHaarCompletion_pair_comm p y (T n z)] at ht
  rw [omegaHaarCompletion_pair_comm p y (V x),omegaHaarCompletion_pair_comm p y (V z)] at hb
  have hu : TreeR.RClose (B p (V z) y) (B p (V x) y) (eps l) := ⟨hb.2,hb.1⟩
  have ht₀ : TreeR.RClose (B p (T n z) y) (B p (V z) y) (eps (s k)) := hj n hn
  have hf := TreeR.rclose_trans ht (TreeR.rclose_trans ht₀ hu)
  change TreeR.RClose _ _ (eps l + (eps (s k) + eps l)) at hf
  unfold l at hf
  rw [add_left_comm (eps (K := QStar) (s (s k))),← add_assoc (eps (K := QStar) (s k)),
    add_assoc (eps (K := QStar) (s k)),eps_succ_add,eps_succ_add] at hf
  exact hf

end LocalStar.Rootless.FixedCarrierOperatorWeak
