import InletTail

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.LoadedContact CNNA.InletTail
open CNNA.SixArm (Site)
open CNNA.InfiniteBlocks (trim offset mono grows small_error)
open CNNA.OmegaCellTreeN (quarter)
open CNNA.DurationBound (gap)

namespace CNNA.LateQuarter

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "δ" => (eps : TreeN → QStar)
local infix:50 " ≤ₚ " => TreeN.PathLE
variable (p : OmegaNode o) (c : Site) (b : TreeN)
local notation "V" => OmegaHaarNamedEnergyCompletion p
local notation "O" => orbit p c b
local notation "A" => meter p c
local notation "Y" => trim p c
local notation "E" => omegaHaarCompletion_energy p
local notation "sub" => omegaHaarCompletion_difference p
set_option maxHeartbeats 650000

def cut (k : TreeN) := offset (offset k)

theorem quarter_gap : D (gap quarter U) = (𝟙 : F) + 𝟙 := by
    change (𝟘 + -(𝟙 : F))*(𝟘 + -𝟙)+(𝟙 + -𝟘)*(𝟙 + -𝟘) = _
    rw [zero_add,neg_mul_neg,neg_zero,add_zero,one_mul]

theorem cancel (x y z : C) (hz : r173RotationUnit z) (h : M x z = M y z) : x = y := by
    have g := congrArg (fun q => M q (r173RotationInv z)) h
    change M (M x z) _ = M (M y z) _ at g
    rwa [r173Rotation_mul_assoc,r173Rotation_mul_assoc,r173Rotation_mul_inv z hz,
        r173Rotation_mul_one,r173Rotation_mul_one] at g

include b in
theorem block (x : V) (hx : Sparse.reads p c x) (hp : pilot p c x = 𝟙)
    (hu : r173RotationUnit (A x)) (k : TreeN) :
    ∃ j, cut (s k) = cut k+j ∧ product (inlet p c x) (cut k) j = quarter := by
    have h : cut k ≤ₚ cut (s k) := mono (mono (TreeN.le_succ k))
    obtain ⟨j,hj⟩ := TreeN.exists_of_le h
    refine ⟨j,hj,?_⟩
    apply cancel _ _ _ (UniformMeter.unit_history p c b x hu (s (cut k)))
    rw [← transport,← hj]
    change A (O x (Sparse.time (s k))) = M quarter (A (O x (Sparse.time k)))
    rw [Sparse.cycle p c b x hx hp k]
    unfold r173RotationMul quarter
    rw [zero_mul,one_mul,one_mul,zero_mul,zero_add,add_zero]

theorem macroscopic (x : V) (hx : Sparse.reads p c x) (hp : pilot p c x = 𝟙)
    (hu : r173RotationUnit (A x)) (a n : TreeN) :
    ∃ d j, n ≤ₚ d ∧ E (sub x (Y x d)) ≤ ofQ (δ a) ∧
        product (inlet p c x) d j = quarter ∧ error p c b x d (s (d+j)) = 𝟙+𝟙 := by
    obtain ⟨m,hm⟩ := small_error p c x a
    let k := n+m
    have hg : k ≤ₚ cut k := TreeN.le_trans (grows k) (grows (offset k))
    have hn : n ≤ₚ k := TreeN.le_add n m
    have hmk : m ≤ₚ k := by unfold k; rw [TreeN.add_comm]; exact TreeN.le_add _ _
    obtain ⟨j,_,hj⟩ := block p c b x hx hp hu k
    refine ⟨cut k,j,TreeN.le_trans hn hg,hm _ (TreeN.le_trans hmk hg),hj,?_⟩
    rw [exact_error p c b x hu,hj,quarter_gap]

theorem obstruction (x : V) (hx : Sparse.reads p c x) (hp : pilot p c x = 𝟙)
    (hu : r173RotationUnit (A x)) : ¬ stable p c b x := by
    intro h
    obtain ⟨m,hm⟩ := h o
    obtain ⟨d,j,hd,_,_,he⟩ := macroscopic p c b x hx hp hu o m
    have g := hm d (s (d+j)) hd
    rw [he,eps_zero,ofQ_one] at g
    have hp' := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
    rw [zero_add] at hp'
    exact TreeR.not_lt_of_le g hp'

theorem fixed_world :
    ∃ x : V, pilot p c x = 𝟙 ∧ r173RotationUnit (A x) ∧
      (∀ m, Sparse.joint p c x m ≤ ofQ (natCast (twoPow (s (s o))) : QStar)) ∧
      (∀ n, E (O x n) = E x) ∧ ¬ stable p c b x ∧
      (∀ a n, ∃ d j, n ≤ₚ d ∧ E (sub x (Y x d)) ≤ ofQ (δ a) ∧
        product (inlet p c x) d j = quarter ∧ error p c b x d (s (d+j)) = 𝟙+𝟙) := by
    obtain ⟨x,hx,hr,hp,he,_,hm,_⟩ := Sparse.fixed_finite_moment p c b 𝟙
    have hu : r173RotationUnit (A x) := by
        rw [hr]
        change (𝟙 : F)*𝟙+𝟘*𝟘=𝟙
        rw [one_mul,zero_mul,add_zero]
    exact ⟨x,hp,hu,hm,he,obstruction p c b x hx hp hu,macroscopic p c b x hx hp hu⟩

end CNNA.LateQuarter
