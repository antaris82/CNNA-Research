import Phase3_0270.ProbeFinite
import Phase3_0193.GenesisDRPRecordPullback

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFOutletLimit CNNA.PaperEActual CNNA.PaperEHidden
open CNNA.JointStep CNNA.JointReduction
open CNNA.BornTerminal (Graph)
open CNNA.BornBoth (residual)
open CNNA.BornLimit
namespace CNNA.PaperEProbe.Dark

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "four" => (s (s TreeN.two))
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "W" => ffDRPProtectedRounds
local notation "X" => ffDRPSourceOnly

def Weak (p : N) (u : TreeN → V p) : Prop :=
  ∀ r : V p, ConvergesTo (fun j => B p r (u j)) 𝟘

theorem terminal_weak (p : N) (d : Bool) (y : TreeN → V p)
    (hy : ∀ j, Graph p SixArm.six j (rotor j) d (source p) (y j)) :
    Weak p (tail p y) := by
  intro r
  apply change_limit (CNNA.BornWeak.invisible p (source p) SixArm.six d (fun _ => source p) y
    (CNNA.BornApprox.fixed_fits p (source p) (fun _ => SixArm.six) d) hy r248Arity
    CNNA.EarlyInlet.fast_deep r)
  intro j
  rw [tail,residual,omegaHaarCompletion_pair_difference_right]

theorem finite_weak (p : N) (n : TreeN → TreeN) (hn : Adequate p n) (d : Bool) :
    Weak p (finiteTail p n d) := by
  have he : ∃ y : TreeN → V p, ∀ j, Graph p SixArm.six j (rotor j) d (source p) (y j) := by
    obtain ⟨y,z,hy,hz,_⟩ := (quarter p).2.2.2
    cases d
    · exact ⟨y,hy⟩
    · exact ⟨z,hz⟩
  obtain ⟨y,hy⟩ := he
  intro r
  have t := terminal_weak p d y hy r
  simp only [← polar_eq] at t
  apply change_limit (move_signal p n hn d y (fun _ => r) hy (omegaRealConverges_constant _) t)
  intro j
  rw [polar_eq]

theorem fixed_setup (p : N) (u : TreeN → V p) (hu : Weak p u)
    (g : FFLateralSite) (f : TreeN) (x : V p) (t : TreeN) :
    ConvergesTo (fun j => mixed p g f x (u j) t) 𝟘 := by
  have h := hu (ffDRPReverseRounds p g f t (signed p g f x t))
  have hh := TreeR.converges_add h h
  rw [zero_add] at hh
  apply change_limit hh
  intro j
  rw [cross_formula,omegaHaarCompletion_pair_comm p (signed p g f x t),
    ff_drp_protected_rounds_native_adjoint,omegaHaarCompletion_pair_comm p (u j)]

theorem axes (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : F) (y : V p) (t : TreeN) :
    B p (signed p g f (X p g f a b) (four+t)) (W p g f y (four+t)) =
      a * B p (X p g f 𝟙 𝟘) y + -(b * B p (X p g f 𝟘 𝟙) y) := by
  obtain ⟨hl,hr⟩ := ff_drp_pullback_recovers_source_axes p g hg f hf a b t
  rw [signed,omegaHaarCompletion_pair_difference_left,← lane_pair,← lane_pair,
    omegaHaarCompletion_pair_comm p (lane p g f (X p g f a b) (four+t) false),
    omegaHaarCompletion_pair_comm p (lane p g f (X p g f a b) (four+t) true)]
  unfold lane
  rw [← ff_drp_pulled_record_pair,← ff_drp_pulled_record_pair,hl,hr,
    omegaHaarCompletion_pair_comm p y (X p g f a 𝟘),omegaHaarCompletion_pair_comm p y (X p g f 𝟘 b),
    ff_drp_source_span p g hg f hf a 𝟘,ff_drp_source_span p g hg f hf 𝟘 b]
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    zero_mul,zero_add,add_zero]

theorem bounded_zero (a v : TreeN → F) (K : F) (ha : ∀ j, a j*a j ≤ K)
    (hv : ConvergesTo v 𝟘) : ConvergesTo (fun j => a j*v j) 𝟘 := by
  have h := TreeR.converges_mul (TreeR.converges_mul hv hv) (omegaRealConverges_constant K)
  rw [zero_mul,zero_mul] at h
  apply sq_small _ h
  intro j
  rw [mul_mul_mul_comm,mul_comm (a j*a j)]
  exact TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg _) (ha j)

theorem moving_setup (p : N) (u : TreeN → V p) (hu : Weak p u)
    (g : FFLateralSite) (hg : g.arity = o) (f : TreeN) (hf : TreeN.PathLE g.arity f)
    (a b : TreeN → F) (K : F) (ha : ∀ j, a j*a j ≤ K) (hb : ∀ j, b j*b j ≤ K)
    (t : TreeN → TreeN) :
    ConvergesTo (fun j => mixed p g f (X p g f (a j) (b j)) (u j) (four+t j)) 𝟘 := by
  have hl := bounded_zero a _ K ha (hu (X p g f 𝟙 𝟘))
  have hr := bounded_zero b _ K hb (hu (X p g f 𝟘 𝟙))
  have h := TreeR.converges_add hl (TreeR.converges_neg hr)
  have hh := TreeR.converges_add h h
  rw [neg_zero,zero_add,zero_add] at hh
  apply change_limit hh
  intro j
  rw [cross_formula,axes p g hg f hf]

theorem apparatus (p : N) (n : TreeN → TreeN) (hn : Adequate p n)
    (d : Bool) (t : TreeN → TreeN) :
    ConvergesTo (fun j => mixed p PortBridge.apparatus TreeN.one (base p)
      (finiteTail p n d j) (four+t j)) 𝟘 := by
  have h : ∀ _ : TreeN, (𝟙 : F)*𝟙 ≤ 𝟙 := by
    intro _
    rw [one_mul]
    exact TreeR.le_refl _
  exact moving_setup p _ (finite_weak p n hn d) PortBridge.apparatus rfl TreeN.one
    (TreeN.zero_le _) (fun _ => 𝟙) (fun _ => 𝟙) 𝟙 h h t

end CNNA.PaperEProbe.Dark
