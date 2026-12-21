import Phase3_0254.CR53d36368OrbitShift
import Phase3_0254.CR53d36368MovingSupport
import Phase3_0253.CR5901637bMemorySpectrum

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.FeedbackLaw
open CNNA.MemoryGeometry CNNA.WeightedPair CNNA.MemoryLaw CNNA.OrbitShift
open CNNA.PaperFNativeSampling

namespace CNNA.SingleOrbit

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "Q" => r73HaarSqDist
local notation "I" => UnaryPath.iterate
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak first : Bool)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "r" => (a*a)
local notation "D" => cl104Pow r
local notation "M" => ray p c b t
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "W" => write p c
local notation "J" => MovingSupport.Joint p c b t weak
local notation "C" => MovingSupport.Cyclic p c b t weak

theorem joint_iff (x : V p) : J x ↔ memorySpan p c b t weak x := by
    constructor
    · intro hj P hP hm
      exact hj P ⟨fun _ _ => hP.add,fun u _ => hP.scale u,fun _ => hP.forth,
        fun _ => hP.back,fun _ _ h h' => hP.closed h h'⟩ (fun d => hm _ ⟨d,rfl⟩)
    · intro hm P hP hj
      have hz := hP.scale 𝟘 _ (hj false)
      rw [omegaHaarCompletion_scale_zero] at hz
      apply hm P ⟨hz,fun {_ _} => hP.add _ _,fun u {_} => hP.scale u _,fun {_} => hP.forward _,
          fun {_} => hP.backward _,fun {_ _} => hP.limit _ _⟩
      rintro _ ⟨d,rfl⟩
      exact hj d

theorem joint_pulses (ht : (𝟙+r)*t=𝟙) (x : V p) :
    J x ↔ pulseSpan p c b t weak x :=
    (joint_iff p c b t weak x).trans (span_iff p c b t weak ht x)

def blind : K × K := if first then (𝟙,-a) else (-a,𝟙)

def coefficient (d : Bool) :=
    (blind b first).1*(shape b d).1 + (blind b first).2*(shape b d).2

theorem coeff_same : coefficient b first first = 𝟘 := by
    cases first <;> simp only [coefficient,blind,shape,Bool.false_eq_true,ite_true,ite_false,neg_mul,
        one_mul,neg_add_cancel,add_neg_cancel]

theorem coeff_next (d : Bool) :
    coefficient b first (follow weak d) = coefficient b (follow weak first) d := by
    cases weak <;> cases first <;> cases d <;>
      simp only [follow,coefficient,blind,shape,Bool.false_eq_true,ite_true,ite_false,
          Bool.not_false,Bool.not_true]
    all_goals exact add_comm _ _

theorem coeff_other : coefficient b first (!first) ≠ 𝟘 := by
    have hu : 𝟙 + -r = q*q := by
        rw [← cl104_beta_sq b,add_assoc,add_neg_cancel,add_zero]
    have hn : (𝟙 + -r)*q ≠ 𝟘 := by
        rw [hu]
        exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (cl104_beta_ne_zero b)
            (cl104_beta_ne_zero b)) (cl104_beta_ne_zero b)
    rw [right_distrib,neg_mul,mul_assoc,one_mul] at hn
    cases first <;> simp only [coefficient,blind,shape,Bool.false_eq_true,ite_true,ite_false,neg_mul,
        Bool.not_false,Bool.not_true,one_mul]
    · rw [add_comm]
      exact hn
    · exact hn

def probe (j : TreeN) :=
    A p (W j (blind b first)) (S p (-r) (W (s j) (blind b (follow weak first))))

theorem probe_step (j : TreeN) :
    F (probe p c b weak first j) = probe p c b weak first (s j) := by
    rw [probe,linear_add,linear_scale,fly,fly,probe]

theorem fresh (ht : (𝟙+r)*t=𝟙) (d : Bool) (n : TreeN) :
    B p (W o (blind b first)) (I F (s n) (M d)) =
        D n * coefficient b first (orders weak d n) := by
    rw [forward_ray,read_pair]
    have he := MemorySpectrum.pulse_shape p c b t ht weak d n
    rw [MemorySpectrum.pulse,creal_scale] at he
    rw [he,coefficient]
    dsimp only [r179ComplexScale]
    rw [mul_left_comm _ (D n),mul_left_comm (blind b first).2 (D n),← left_distrib]

theorem blank (j : TreeN) (u : K × K) :
    B p (W j u) (M first) = 𝟘 := by
    rw [read_pair,ray_blank]
    dsimp only
    rw [mul_zero,mul_zero,add_zero]

theorem distinguish (ht : (𝟙+r)*t=𝟙) (d : Bool) :
    B p (probe p c b weak first o) (F (M d)) = coefficient b first d := by
    rw [probe,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        ← fly p c b t weak o (blind b (follow weak first)),MemoryLaw.pair p c b t ht,
        blank,mul_zero,add_zero]
    have hh := fresh p c b t weak first ht d o
    change B p (W o (blind b first)) (F (M d)) = 𝟙 * coefficient b first d at hh
    rw [one_mul] at hh
    exact hh

def hidden (x : V p) : Prop := ∀ n j, B p (probe p c b weak first j) (I F n x) = 𝟘

theorem start_hidden (ht : (𝟙+r)*t=𝟙) : hidden p c b t weak first (M first) := by
    intro n j
    induction n generalizing j with
    | nil =>
        change B p _ (M first) = 𝟘
        rw [probe,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            blank,blank,mul_zero,add_zero]
    | cons h n ih =>
        cases h
        change B p (probe p c b weak first j) (I F (s n) (M first)) = 𝟘
        cases j with
        | cons e j =>
            cases e
            change B p (probe p c b weak first (s j)) (F (I F n (M first))) = 𝟘
            rw [← probe_step p c b t weak first,MemoryLaw.pair p c b t ht,ih]
        | nil =>
            cases n with
            | nil => exact (distinguish p c b t weak first ht first).trans (coeff_same b first)
            | cons e n =>
                cases e
                change B p (probe p c b weak first o) (I F (s (s n)) (M first)) = 𝟘
                rw [probe,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
                    fresh p c b t weak first ht first (s n),← fly p c b t weak o,
                    show I F (s (s n)) (M first) = F (I F (s n) (M first)) from rfl,
                    MemoryLaw.pair p c b t ht,fresh p c b t weak _ ht first n,cl104_pow_succ]
                rw [show orders weak first (s n) = follow weak (orders weak first n) from rfl,
                    coeff_next,mul_assoc,neg_mul,add_neg_cancel]

theorem hidden_closed (ht : (𝟙+r)*t=𝟙) :
    MovingSupport.Closed p c b t weak (hidden p c b t weak first) := by
    constructor
    · intro x y hx hy n j
      rw [cl104_iterate_add p F (linear_add p c b t weak),omegaHaarCompletion_pair_add_right,
          hx n j,hy n j,add_zero]
    · intro u x hx n j
      rw [cl104_iterate_scale p F (linear_scale p c b t weak),omegaHaarCompletion_pair_scale_right,
          hx n j,mul_zero]
    · intro x h n j
      rw [← OrbitShift.shift p F]
      exact h (s n) j
    · intro x h n j
      cases n with
      | nil =>
         change B p (probe p c b weak first j) (G x) = 𝟘
         rw [← MemoryLaw.pair p c b t ht weak _ _,probe_step,(reversible p c b t ht weak x).2]
         exact h o (s j)
      | cons e n =>
         cases e
         change B p _ (I F (s n) (G x)) = 𝟘
         rw [OrbitShift.shift p F,(reversible p c b t ht weak x).2]
         exact h n j
    · intro f z hf hz n j
      have hh : OmegaHaarCompletionConverges p (fun m => I F n (f m)) (I F n z) := by
        apply (r73_haarConverges_iff_sqDist p _ _).2
        intro k
        obtain ⟨N₀,hN⟩ := (r73_haarConverges_iff_sqDist p f z).mp hz k
        refine ⟨N₀,fun m hm => ?_⟩
        change Q p (I F n z) (I F n (f m)) ≤ _
        rw [StrongProduct.distance p _ (cl104_iterate_pair p F (MemoryLaw.pair p c b t ht weak) n)]
        exact hN m hm
      exact p3f_pair_zero_of_strong_limit p _ _ _ hh (fun m => hf m n j)

theorem outside (ht : (𝟙+r)*t=𝟙) : ¬ C first (M (!first)) := by
    intro he
    have hh := he _ (hidden_closed p c b t weak first ht) (start_hidden p c b t weak first ht)
    exact coeff_other b first ((distinguish p c b t weak first ht (!first)).symm.trans (hh (s o) o))

theorem proper (ht : (𝟙+r)*t=𝟙) : (∀ x, C first x → J x) ∧ ∃ x, J x ∧ ¬ C first x := by
    exact ⟨MovingSupport.cyclic_joint p c b t weak first,M (!first),fun _ _ h => h (!first),
           outside p c b t weak first ht⟩

end CNNA.SingleOrbit
