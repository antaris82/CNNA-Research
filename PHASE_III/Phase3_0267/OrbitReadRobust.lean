import Phase3_0267.HiddenFeed
import Phase3_0267.ElasticPort

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.Rootless.PortBridge CNNA.PaperETemporal.ElasticPort
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
namespace CNNA.PaperEHidden.OrbitRead

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "U" => omegaHaarCompletion_responseIterate
local notation "mouth" => (ffBufferRead apparatus.node apparatus.arity apparatus.out)
local notation "other" => (ffRecordForeign apparatus TreeN.one)
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero

private theorem iterate_linear (p : N) (a d : OmegaHaarAnchorIndex) (n : TreeN) (x y : H p) :
    U p a d n (A p x y) = A p (U p a d n x) (U p a d n y) := by
  induction n with
  | nil => rfl
  | cons h n ih =>
    cases h
    change U p a d (s n) (A p x y) = A p (U p a d (s n) x) (U p a d (s n) y)
    rw [omegaHaarCompletion_responseIterate_succ,omegaHaarCompletion_responseIterate_succ,
      omegaHaarCompletion_responseIterate_succ,ih]
    apply omegaHaarCompletion_pair_ext p
    intro z
    have adj (v : H p) :
        B p z (omegaHaarCompletion_responseStep p a d v) =
          B p (omegaHaarCompletion_responseStep p d a z) v := by
      rw [omegaHaarCompletion_pair_comm p z,omegaHaarCompletion_responseStep_reverseAdjoint,
        omegaHaarCompletion_pair_comm p v]
    rw [adj,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,adj,adj]

def sample (p : N) (a d : OmegaHaarAnchorIndex) (n : TreeN) (x : H p) :=
    P p a (U p a d n x)

theorem sample_budget (p : N) (a d : OmegaHaarAnchorIndex) (n : TreeN) (x : H p) :
    E p (sample p a d n x) ≤ E p x := by
  unfold sample
  have h := omegaHaarCompletion_reminimize_energy_le p a (U p a d n x)
  rw [omegaHaarCompletion_responseIterate_energy] at h
  exact h

theorem read_change (p : N) (a d : OmegaHaarAnchorIndex) (n : TreeN) (x y : H p) :
    let X := sample p a d n x
    let Y := sample p a d n y
    E p (sample p a d n (A p x y)) = E p X + E p Y + (B p X Y + B p X Y) ∧
    B p X Y * B p X Y ≤ E p x * E p y := by
  dsimp only
  have hl : sample p a d n (A p x y) =
      A p (sample p a d n x) (sample p a d n y) := by
    unfold sample
    rw [iterate_linear,omegaHaarCompletion_reminimize_add]
  constructor
  · rw [hl,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_comm p (sample p a d n y) (sample p a d n x),
      omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,
      add_comm (B p (sample p a d n x) (sample p a d n y)) (E p (sample p a d n y)),add_add_add_comm]
  · apply TreeR.le_trans (gram_bound p _ _)
    apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left
      (omegaHaarCompletion_energy_nonneg p _) (sample_budget p a d n y))
    rw [mul_comm (E p (sample p a d n x)),mul_comm (E p x)]
    exact TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p y)
      (sample_budget p a d n x)

private theorem square_upper {t r : F} (hr : 𝟘 < r) (ht : t*t ≤ r*r) : t ≤ r := by
  apply TreeR.le_of_not_lt
  intro h
  have h₁ := TreeR.mul_lt_mul_of_pos_left hr h
  have h₂ := TreeR.mul_lt_mul_of_pos_left (TreeR.lt_trans hr h) h
  rw [mul_comm r t] at h₁
  exact TreeR.not_lt_of_le ht (TreeR.lt_trans h₁ h₂)

private theorem band_of_terms {x z b t e r : F} (h : z = x+b+(t+t))
    (hb : 𝟘 ≤ b) (he : b ≤ e) (ht : t ≤ r) (hn : -t ≤ r) :
    band z x (e+(r+r)) := by
  have hu := TreeR.add_le_add he (TreeR.add_le_add ht ht)
  have hm := TreeR.neg_le_neg hb
  rw [neg_zero] at hm
  have hl := TreeR.add_le_add (TreeR.le_trans hm (TreeR.le_trans hb he)) (TreeR.add_le_add hn hn)
  have h₁ : z + -x = b+(t+t) := by
    rw [h]
    let X := PE.var o
    let Q := PE.var (s o)
    let T := PE.var (s (s o))
    exact polyCheck_sound (lookup [x,b,t]) (show polyCheck
      ((X+Q+(T+T)) + -X) (Q+(T+T)) = true from by decide +kernel)
  have h₂ : x + -z = -b+(-t+ -t) := by
    rw [h]
    let X := PE.var o
    let Q := PE.var (s o)
    let T := PE.var (s (s o))
    exact polyCheck_sound (lookup [x,b,t]) (show polyCheck
      (X + -(X+Q+(T+T))) (-Q+(-T+ -T)) = true from by decide +kernel)
  unfold band
  rw [h₁,h₂]
  exact ⟨hu,hl⟩

theorem uniform_read (p : N) (a d : OmegaHaarAnchorIndex) (x y : H p) (e r : F)
    (he : E p y ≤ e) (hr : 𝟘 < r) (hh : E p x*E p y ≤ r*r) (n : TreeN) :
    band (E p (sample p a d n (A p x y))) (E p (sample p a d n x)) (e+(r+r)) := by
  obtain ⟨h,hs⟩ := read_change p a d n x y
  let t := B p (sample p a d n x) (sample p a d n y)
  have ht : t*t ≤ r*r := TreeR.le_trans hs hh
  have hn : (-t)*(-t) ≤ r*r := by rw [neg_mul,mul_neg,neg_neg]; exact ht
  exact band_of_terms h (omegaHaarCompletion_energy_nonneg p _)
    (TreeR.le_trans (sample_budget p a d n y) he) (square_upper hr ht) (square_upper hr hn)

def changed (p : N) (y : H p) (n : TreeN) :=
    E p (sample p mouth other n (A p (port p 𝟙 𝟘) y))

theorem endpoint_uniform (p : N) (y : H p) (e r : F)
    (he : E p y ≤ e) (hr : 𝟘 < r) (hh : E p (port p 𝟙 𝟘)*E p y ≤ r*r)
    (k : TreeN) (d : F) (hd : endpointLaw (changed p y k) (changed p y (s k)) d) :
    band (gain*d) (gain*shift k) ((e+(r+r))+(e+(r+r))) := by
  have h (n : TreeN) : band (changed p y n) (portRead p n) (e+(r+r)) :=
    uniform_read p mouth other (port p 𝟙 𝟘) y e r he hr hh n
  exact endpoint_stability hd ((endpoint_iff p k (shift k)).mpr rfl) (h k) (h (s k))

theorem weight_uniform (p : N) (y : H p) (e r : F)
    (he : E p y ≤ e) (hr : 𝟘 < r) (hh : E p (port p 𝟙 𝟘)*E p y ≤ r*r)
    (k : TreeN) (w : F) (hw : traceLaw (changed p y k) (changed p y (s k)) w) :
    band ((-(cl104Beta o))*w) ((-(cl104Beta o))*eval (weight k))
      ((cl104A o)*(e+(r+r))+(e+(r+r))) := by
  have h (n : TreeN) : band (changed p y n) (portRead p n) (e+(r+r)) :=
    uniform_read p mouth other (port p 𝟙 𝟘) y e r he hr hh n
  exact stability hw ((port_decodes p k (eval (weight k))).mpr rfl) (h k) (h (s k))

end CNNA.PaperEHidden.OrbitRead
