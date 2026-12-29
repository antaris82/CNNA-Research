import MovingR249Generator
import PrimitiveConjugateMark
import RationalTargetLift
import SuccessorSpareFrame
import MovingDetailObstruction

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.MovingChordObstruction
open Energy SuccessorSpareFrame ChordGenerator PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffFoilAdjacentChart
local notation "J" => ffFoilAdjacentJ
local notation "d" => r86C_haarDist
local notation "SD" => r73HaarSqDist
local notation "run" => PrimitiveConjugateMark.run
local notation "Cut" => OmegaHaarAnchorIndex
local notation "twoF" => ((𝟙 : F)+𝟙)

theorem moving_detail_sqdist (p : N) (b : TreeN) (port : Child (r248Arity b)) :
    SD p (X p b port 𝟘 𝟙) (X p (s b) (liftChild b port) 𝟘 𝟙) = twoF :=
  MovingDetailObstruction.moving_detail_sqdist p b port (liftChild b port)

theorem raw_transport_gap (p : N) (b : TreeN) (port : Child (r248Arity b))
    (w : List Cut) (η : F)
    (h : d p (run p w (X p b port 𝟘 𝟙)) (X p (s b) (liftChild b port) 𝟘 𝟙) ≤ η) :
    (𝟙 : F) ≤ d p (X p b port 𝟘 𝟙) (run p w (X p b port 𝟘 𝟙))+η := by
  let u := X p b port 𝟘 𝟙
  let v := X p (s b) (liftChild b port) 𝟘 𝟙
  let z := run p w u
  have hsq := r86C_haarDist_square p u v
  change d p u v*d p u v = SD p u v at hsq
  rw [moving_detail_sqdist] at hsq
  have h1 : (𝟙 : F) ≤ d p u v := by
    apply RationalTargetLift.square_order _ _ (r86C_haarDist_nonneg p u v)
    rw [one_mul,hsq]
    have h0 := TreeR.add_le_add_left (𝟙 : F) (TreeR.le_of_lt TreeR.zero_lt_one)
    rwa [add_zero] at h0
  exact TreeR.le_trans h1 (TreeR.le_trans (r87C_haarDist_triangle p u z v)
    (TreeR.add_le_add (TreeR.le_refl _) h))

local notation "v₀" => PE.var o
local notation "v₁" => PE.var (s o)
local notation "v₂" => PE.var (s (s o))
local notation "v₃" => PE.var (s (s (s o)))

private theorem rotation_chord (a' b' : F) (hu : a'*a'+b'*b'=𝟙) :
    (a'*a' + -(b'*b') + -𝟙)*(a'*a' + -(b'*b') + -𝟙)+
      (b'*a'+a'*b')*(b'*a'+a'*b') = (b'+b')*(b'+b') := by
  have h : a'*a' + -(b'*b') + -𝟙 = -(b'*b'+b'*b') := by
    rw [← hu]
    exact polyCheck_sound (ρ := lookup [a',b']) (show
      polyCheck (v₀*v₀+ -(v₁*v₁)+ -(v₀*v₀+v₁*v₁)) (-(v₁*v₁+v₁*v₁)) = true by decide +kernel)
  rw [h]
  have h' : (-(b'*b'+b'*b'))*(-(b'*b'+b'*b'))+
      (b'*a'+a'*b')*(b'*a'+a'*b') = (b'+b')*(b'+b')*(a'*a'+b'*b') :=
    polyCheck_sound (ρ := lookup [a',b']) (show
      polyCheck ((-(v₁*v₁+v₁*v₁))*(-(v₁*v₁+v₁*v₁))+(v₁*v₀+v₀*v₁)*(v₁*v₀+v₀*v₁))
      ((v₁+v₁)*(v₁+v₁)*(v₀*v₀+v₁*v₁)) = true by decide +kernel)
  rw [h',hu,mul_one]

theorem actual_round_chord_sq (p : N) (k : TreeN) (port : Child (r248Arity k)) (x y : F) :
    SD p (doubleResponse p k port (X p k port x y)) (X p k port x y) =
      (tick k*tick k)*(x*x+y*y) := by
  unfold doubleResponse r73HaarSqDist
  rw [actual_step,chart_distance]
  let q := ChordGenerator.step k
  change (q.1*x + -(q.2*y) + -x)*(q.1*x + -(q.2*y) + -x)+
    (q.2*x+q.1*y + -y)*(q.2*x+q.1*y + -y) = _
  have h1 : q.1*x + -(q.2*y) + -x = (q.1 + -𝟙)*x + -(q.2*y) :=
    polyCheck_sound (ρ := lookup [q.1,q.2,x,y]) (show
      polyCheck (v₀*v₂+ -(v₁*v₃)+ -v₂) ((v₀+ -PE.one)*v₂+ -(v₁*v₃)) = true by decide +kernel)
  have h2 : q.2*x+q.1*y + -y = q.2*x+(q.1 + -𝟙)*y :=
    polyCheck_sound (ρ := lookup [q.1,q.2,x,y]) (show
      polyCheck (v₁*v₂+v₀*v₃+ -v₃) (v₁*v₂+(v₀+ -PE.one)*v₃) = true by decide +kernel)
  rw [h1,h2,r173Rotation_norm_identity]
  let v := ffFoilAdjacentCoord k
  have hu : v.1*v.1+v.2*v.2=𝟙 := r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes k port)
  have he : (q.1 + -𝟙)*(q.1 + -𝟙)+q.2*q.2=tick k*tick k :=
    rotation_chord v.1 v.2 hu
  rw [he]

theorem unit_round_chord (p : N) (k : TreeN) (port : Child (r248Arity k)) :
    d p (doubleResponse p k port (X p k port 𝟘 𝟙)) (X p k port 𝟘 𝟙) = tick k := by
  let u := d p (doubleResponse p k port (X p k port 𝟘 𝟙)) (X p k port 𝟘 𝟙)
  have he : u*u = tick k*tick k := by
    unfold u
    rw [r86C_haarDist_square,actual_round_chord_sq,zero_mul,one_mul,zero_add,mul_one]
  apply TreeR.le_antisymm
  · exact RationalTargetLift.square_order _ _ (tick_nonneg k port) (by rw [he]; exact TreeR.le_refl _)
  · exact RationalTargetLift.square_order _ _ (r86C_haarDist_nonneg p _ _) (by rw [he]; exact TreeR.le_refl _)

theorem raw_full_round_gap (p : N) (b : TreeN) (port : Child (r248Arity b))
    (w : List Cut) (η : F)
    (h : d p (run p w (X p b port 𝟘 𝟙)) (X p (s b) (liftChild b port) 𝟘 𝟙) ≤ η) :
    (𝟙 : F) ≤ d p (X p b port 𝟘 𝟙)
      (doubleResponse p (s b) (liftChild b port) (run p w (X p b port 𝟘 𝟙)))+
        (η+tick (s b)) := by
  let c := liftChild b port
  let u := X p b port 𝟘 𝟙
  let v := X p (s b) c 𝟘 𝟙
  let z := doubleResponse p (s b) c (run p w u)
  let z' := doubleResponse p (s b) c v
  have he : d p u v*d p u v = twoF := by
    rw [r86C_haarDist_square]
    exact moving_detail_sqdist p b port
  have h1 : (𝟙 : F) ≤ d p u v := by
    apply RationalTargetLift.square_order _ _ (r86C_haarDist_nonneg p u v)
    rw [one_mul,he]
    have h0 := TreeR.add_le_add_left (𝟙 : F) (TreeR.le_of_lt TreeR.zero_lt_one)
    rwa [add_zero] at h0
  have h2 : d p z z' ≤ η := by
    unfold z z'
    rw [MovingR249Generator.response_dist]
    exact h
  have h3 : d p z' v = tick (s b) := unit_round_chord p (s b) c
  have h4 : d p z v ≤ η+tick (s b) := by
    apply TreeR.le_trans (r87C_haarDist_triangle p z z' v)
    rw [h3]
    exact TreeR.add_le_add h2 (TreeR.le_refl _)
  exact TreeR.le_trans h1 (TreeR.le_trans (r87C_haarDist_triangle p u z v)
    (TreeR.add_le_add (TreeR.le_refl _) h4))

theorem raw_quotient_energy_lower (p : N) (b : TreeN) (port : Child (r248Arity b))
    (w : List Cut) (η μ r : F)
    (h : d p (run p w (X p b port 𝟘 𝟙)) (X p (s b) (liftChild b port) 𝟘 𝟙) ≤ η)
    (hμ : 𝟘 ≤ μ) (hbudget : μ+(η+tick (s b)) ≤ 𝟙) :
    (r*r)*(μ*μ) ≤ E p (omegaHaarCompletion_scale p r (D p
      (doubleResponse p (s b) (liftChild b port) (run p w (X p b port 𝟘 𝟙)))
      (X p b port 𝟘 𝟙))) := by
  let u := X p b port 𝟘 𝟙
  let z := doubleResponse p (s b) (liftChild b port) (run p w u)
  have hh := TreeR.add_le_add_right (-(η+tick (s b)))
    (TreeR.le_trans hbudget (raw_full_round_gap p b port w η h))
  simp only [add_assoc,add_neg_cancel,add_zero] at hh
  have hdist : μ ≤ d p u z := hh
  have h₁ := TreeR.mul_le_mul_of_nonneg_left hμ hdist
  rw [mul_comm μ (d p u z)] at h₁
  have h₂ := TreeR.mul_le_mul_of_nonneg_left (r86C_haarDist_nonneg p u z) hdist
  have hs := TreeR.le_trans h₁ h₂
  rw [r86C_haarDist_square] at hs
  rw [omegaHaarCompletion_energy_scale]
  apply TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg r)
  change μ*μ ≤ SD p z u
  rw [← r86C_haarDist_square,r87C_haarDist_comm p z u,r86C_haarDist_square]
  exact hs

end LocalStar.Rootless.MovingChordObstruction
