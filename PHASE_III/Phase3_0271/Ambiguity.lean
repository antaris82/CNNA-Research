import Phase3_0271.Routes

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NullScreen CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN
namespace CNNA.PaperESpace

local notation "F" => TreeR QStar
local notation "V" => R175Coordinates
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "Z" => TreeZ
local notation "zN" => TreeZ.ofN
local notation "num" => (TreeR.natR : TreeN → F)
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "U" => r173RotationOne
local infix:50 " ≼ " => TreeZ.LE

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def chart (a b : TreeN) := fold (-zN a) (zN b)

theorem endpoints {a b d n : TreeN} (ha : TreeN.PathLE d a)
    (hl : TreeN.PathLE a n) (hr : TreeN.PathLE b n) :
    Fixed (chart a b) d ∧ chart a b (-zN n) = num a + -num n ∧
    chart a b (zN n) = num n + -num b := by
  have hn := TreeZ.le_trans (zneg a) (zpos b)
  refine ⟨⟨fold_causal _ _,?_⟩,?_,?_⟩
  · exact (middle (TreeZ.neg_le_neg (TreeZ.ofN_le_ofN ha))
      (TreeZ.le_trans (zneg d) (zpos b))).trans (middle (zneg a) (zpos b)).symm
  · unfold chart
    rw [left (TreeZ.neg_le_neg (TreeZ.ofN_le_ofN hl)) hn,emb_neg,emb_neg,
      neg_neg,add_comm,← natR_eq_ofZR,← natR_eq_ofZR]
  · unfold chart
    rw [right hn (TreeZ.ofN_le_ofN hr),← natR_eq_ofZR,← natR_eq_ofZR]

theorem sharp (m d : TreeN) :
    Fixed (chart d o) d ∧ baseline (chart d o) (m+d) = num m + num (m+d) := by
  obtain ⟨f,x,y⟩ := endpoints (TreeN.le_refl d) (TreeN.le_add_left _ m) (TreeN.zero_le _)
  refine ⟨f,?_⟩
  rw [baseline,x,y,natR_zero,neg_zero,add_zero,neg_add,neg_neg,
    natR_add,add_comm (num m),← add_assoc (-(num d)),neg_add_cancel,zero_add,add_comm]

theorem near_chart (m d r : TreeN) :
    Fixed (chart (m+(r+d)) (m+r)) (r+d) ∧
    baseline (chart (m+(r+d)) (m+r)) (m+(r+d)) = num d := by
  have hr : TreeN.PathLE (m+r) (m+(r+d)) := by
    rw [← TreeN.add_assoc]
    exact TreeN.le_add_right _ _
  obtain ⟨h,x,y⟩ := endpoints (TreeN.le_add_left (r+d) m) (TreeN.le_refl _) hr
  refine ⟨h,?_⟩
  rw [baseline,x,y,add_neg_cancel,neg_zero,add_zero,← TreeN.add_assoc,natR_add,
    add_comm (num (m+r)),add_assoc,add_neg_cancel,add_zero]

def moved (d : TreeN) (f : Z → F) (L : Lorentz) (z : V) :=
  pairAt f (d+d) d ((d+d)+d) 𝟘 𝟘 L z

theorem three_charts (d : TreeN) (hd : TreeN.PathLT o d) :
    let t := chart (d+d) d
    let l := chart (d+d) o
    let s := chart d o
    Fixed t d ∧ Fixed l d ∧ Fixed s d ∧
    baseline t (d+d) = num d ∧ baseline l (d+d) = num d + num d ∧
    baseline s (d+d) = num d + (num d + num d) ∧
    ∀ (L : Lorentz) (z : V), 𝟘 < moved d t L z ∧ moved d l L z = 𝟘 ∧ moved d s L z < 𝟘 := by
  dsimp only
  have t := near_chart d d o
  rw [TreeN.add_zero,TreeN.zero_add] at t
  obtain ⟨fl,x,y⟩ := endpoints (TreeN.le_add_left d d) (TreeN.le_refl _) (TreeN.zero_le _)
  have l : baseline (chart (d+d) o) (d+d) = num d + num d := by
    rw [baseline,x,y,add_neg_cancel,neg_zero,add_zero,natR_zero,neg_zero,add_zero,natR_add]
  obtain ⟨fs,s⟩ := sharp d d
  rw [natR_add] at s
  refine ⟨t.1,fl,fs,t.2,l,s,?_⟩
  intro L z
  have hu := (offsets d d 𝟘 𝟘).2
  simp only [neg_zero,zero_add] at hu
  have h := cast_pos hd
  have h₂ := plus_pos h h
  have h₃ := plus_pos h h₂
  unfold moved pairAt
  simp only [covariance,zero_add]
  refine ⟨timelike ?_ ?_, lightlike ?_, spacelike ?_ ?_⟩
  · rw [← baseline,t.2]
    exact h
  · rw [← baseline,t.2,hu]
    exact plus_right h
  · rw [← baseline,l,hu]
  · rw [← baseline,s,hu]
    have hn := flip h₃
    rw [neg_zero] at hn
    exact TreeR.lt_trans hn h₂
  · rw [← baseline,s,hu,add_comm (num d) (num d + num d)]
    exact plus_right h

theorem same_dynamics (p : N) (c : Site) (b d : TreeN) (hd : TreeN.PathLT o d) :
    ∃ T R : H p → H p, Native p c (coin b) (coin b) T R ∧ Routes p c T d d ∧
      ∃ t l s, Fixed t d ∧ Fixed l d ∧ Fixed s d ∧
        ∀ (L : Lorentz) (z : V), 𝟘 < moved d t L z ∧ moved d l L z = 𝟘 ∧ moved d s L z < 𝟘 := by
  obtain ⟨T,R,h,v⟩ := routes p c b
  obtain ⟨f,g,i,_,_,_,w⟩ := three_charts d hd
  exact ⟨T,R,h,v d d hd,_,_,_,f,g,i,w⟩

end CNNA.PaperESpace
