import Phase3_0239.CL237StrictChoice

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.EqualConflict
open StrictChoice JoinedStar JoinedMean SharedTicks StarCompression StarResonance

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "I" => Child (r248Arity o)
local notation "t" => omegaRealTwo
local notation "F" => TreeR QStar

variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "A" => omegaHaarCompletion_add p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "E" => omegaHaarCompletion_energy p
local notation "L" => omegaHaarCompletion_scale p
local notation "M" => keep p i
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "X" => ffMCSibV p o i
local notation "R" => Interleave.lost p i
local notation "Y" => y p i
local notation "Q" => ReverseRead.lost p i
local notation "c₀" => ReverseRead.witness p i
local notation "P" => E0 p
local notation "C" => ContrastMemory.C p i
local notation "h₂" => ofQ omegaHalfQ

def lo (d : F) := h₂ * (d + -𝟙)
def hi (d : F) := h₂ * (d + 𝟙)

theorem half (x : F) : h₂ * (x+x) = x := by
  rw [left_distrib,← right_distrib,MeanResponse.half_sum,one_mul]

theorem balance (d : F) : hi d * hi d + -(lo d * lo d) = d := by
  have ha : hi d + lo d = d := by
    unfold hi lo
    rw [← left_distrib,add_add_add_comm,add_neg_cancel,add_zero,half]
  have hb : hi d + -(lo d) = 𝟙 := by
    unfold hi lo
    rw [← mul_neg,← left_distrib,neg_add,neg_neg,add_add_add_comm,
        add_neg_cancel,zero_add,half]
  have hs (u v : F) : (u+v)*(u + -v) = u*u + -(v*v) := by
    rw [left_distrib,right_distrib,mul_neg,right_distrib,neg_add,add_assoc,
      ← add_assoc (v*u),mul_comm v u,add_neg_cancel,zero_add]
  rw [← hs,ha,hb,mul_one]

theorem balanced (r q : F) :
    r + lo (r + -q) * lo (r + -q) = q + hi (r + -q) * hi (r + -q) := by
  let d := r + -q
  have hh : hi d * hi d = d + lo d * lo d := by
    have hu := congrArg (fun z : F => z + lo d * lo d) (balance d)
    rw [add_assoc,neg_add_cancel,add_zero] at hu
    exact hu
  rw [hh]
  change _ = q + (r + -q + _)
  rw [← add_assoc,← add_assoc,add_comm q r,add_assoc r q,add_neg_cancel,add_zero]

theorem ortho_r : B R Y = 𝟘 := by
  have hs : P Y = Y := e0_mode p i fresh
  have hp : B R (P Y) = B (P R) Y := (star_pair p o k R Y).symm
  rw [hs,Interleave.hidden,omegaHaarCompletion_pair_zero_left] at hp
  exact hp

theorem ortho_q : B Q Y = 𝟘 := by
  have hs : P Y = Y := e0_mode p i fresh
  have hp : D1 p i Y = Y := d1_mode p i fresh
  have hg : B (D1 p i X) Y = B X (D1 p i Y) := omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
  have he : B (P X) Y = B X (P Y) := star_pair _ _ _ _ _
  have hf : D0 p X = X := r249_eval_fixed p o [] i
  have hx : B X Y = 𝟘 := by
    have hu : B (D0 p X) Y = B X (D0 p Y) := omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
    rw [hf,d0_y,omegaHaarCompletion_pair_zero_right] at hu
    exact hu
  unfold ReverseRead.lost
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,hg,hp,
    he,hs,hx,mul_zero,neg_zero,add_zero]

def padded (x : H) (a : F) := A x (L a Y)

theorem budget (x : H) (a : F) (h : B x Y = 𝟘) : E (padded p i x a) = E x + a*a := by
  unfold padded
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm p Y x,h,mul_zero,add_zero,zero_add,
    y_unit,mul_one,omegaHaarCompletion_pair_self]

theorem read (x : H) (a : F) : M (padded p i x a) = M x := by
  have h : M (L a Y) = Z := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [ContrastMemory.M_self,omegaHaarCompletion_pair_scale_right,← ContrastMemory.M_self,
      JoinedMean.erased,omegaHaarCompletion_pair_zero_right,mul_zero]
  rw [padded,ContrastMemory.M_add,h,omegaHaarCompletion_add_zero]

theorem read_upper (x : H) (a : F) : M (U (padded p i x a)) = M (U x) := by
  have he : L a (G Y) = L (-a) Y := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_neg_right,mul_neg,neg_mul]
  unfold padded
  rw [EdgeLift.maps_add p _ (upper_pair p),EdgeLift.maps_scale p _ (upper_pair p),y_flips,he]
  exact read p i _ _

theorem read_lower (x : H) (a : F) : M (V (padded p i x a)) = M (V x) := by
  have he : V Y = Y := second_stays p i fresh
  unfold padded
  rw [EdgeLift.maps_add p _ (lower_pair p i),EdgeLift.maps_scale p _ (lower_pair p i),he]
  exact read p i _ _

theorem opposite :
    ∃ x y' : H, M x = Z ∧ M y' = Z ∧ E x = E y' ∧ E (C x) = E (C y') ∧
      E (C (U x)) < E (C (V x)) ∧ E (C (V y')) < E (C (U y')) := by
  let d := E R + -(E Q)
  let x := padded p i R (lo d)
  let z := padded p i Q (hi d)
  have he : E x = E z := by
    rw [budget p i _ _ (ortho_r p i),budget p i _ _ (ortho_q p i)]
    exact balanced (E R) (E Q)
  have hx : M x = Z := (read p i R _).trans (Interleave.erased p i)
  have hz : M z = Z := (read p i Q _).trans (ReverseRead.erased p i)
  refine ⟨x,z,hx,hz,he,?_,?_,?_⟩
  · rw [blind_cost p i _ hx,blind_cost p i _ hz,he]
  · apply cost_order
    · exact (read_lower p i R _).trans (second_blind p i)
    · unfold x
      rw [read_upper]
      exact upper_pos p i
  · apply cost_reverse
    · exact (read_upper p i Q _).trans (first_blind p i)
    · unfold z
      rw [read_lower]
      exact lower_pos p i

theorem no_selector : ¬ ∃ choose : H → F → F → Bool, ∀ x : H,
    (E (C (U x)) < E (C (V x)) → choose (M x) (E x) (E (C x)) = true) ∧
    (E (C (V x)) < E (C (U x)) → choose (M x) (E x) (E (C x)) = false) := by
  rintro ⟨f,h⟩
  obtain ⟨x,v,hx,hv,he,hc,hu,hw⟩ := opposite p i
  have ha := (h x).1 hu
  have hb := (h v).2 hw
  rw [hx,he,hc] at ha
  rw [hv,ha] at hb
  cases hb

end LocalStar.Rootless.EqualConflict
