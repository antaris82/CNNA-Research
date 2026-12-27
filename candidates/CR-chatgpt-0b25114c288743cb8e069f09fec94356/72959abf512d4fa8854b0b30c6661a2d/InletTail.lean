import Phase3_0265.OutletStability
import Phase3_0265.SparseWorld

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.LoadedContact
open CNNA.SixArm (Site)
open CNNA.ContactTreeN (turn turn_zero turn_unit)
open CNNA.InfiniteBlocks (trim frozen preserved_prefix)
open CNNA.DurationBound (gap)

namespace CNNA.InletTail

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "δ" => (eps : TreeN → QStar)
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 650000

def product (f : TreeN → F) (d : TreeN) : TreeN → C
    | [] => U
    | _ :: j => M (turn (f (d+j))) (product f d j)

def signedSum (f : TreeN → F) (d : TreeN) : TreeN → F
    | [] => 𝟘
    | _ :: j => f (d+j) + signedSum f d j

theorem product_unit (f : TreeN → F) (d j : TreeN) : r173RotationUnit (product f d j) := by
    induction j with
    | nil =>
        change (𝟙 : F)*𝟙+𝟘*𝟘=𝟙
        rw [one_mul,zero_mul,add_zero]
    | cons h n ih => exact r173Rotation_mul_unit _ _ (turn_unit _) ih

theorem chord (u z : C) (h : r173RotationUnit z) : D (gap (M u z) z) = D (gap u U) := by
    have e : gap (M u z) z = M (gap u U) z := by
        unfold gap r173RotationMul r173RotationOne
        simp only [neg_zero,add_zero,right_distrib,neg_mul,one_mul,add_assoc,add_comm,add_left_comm]
    rw [e,r173Rotation_norm_mul,show D z = 𝟙 from h,mul_one]

theorem turn_neg (t : F) : turn (-t) = r173RotationInv (turn t) := by
    have h : ContactTreeN.recip (-t) = ContactTreeN.recip t := by
        apply TreeR.inv_unique (ContactTreeN.recip_spec (-t))
        unfold ContactTreeN.denominator
        rw [neg_mul_neg]
        exact ContactTreeN.recip_spec t
    unfold turn r173RotationInv
    rw [h,neg_mul_neg,← neg_add,neg_mul]

theorem pair_cancel (f : TreeN → F) (d j : TreeN) (h : f (s (d+j)) = -f (d+j)) :
    signedSum f d (s (s j)) = signedSum f d j ∧ product f d (s (s j)) = product f d j := by
    change f (d+s j) + (f (d+j) + signedSum f d j) = _ ∧
        M (turn (f (d+s j))) (M (turn (f (d+j))) (product f d j)) = _
    rw [TreeN.add_succ,h,← add_assoc,neg_add_cancel,zero_add,turn_neg,
        ← r173Rotation_mul_assoc,r173Rotation_mul_comm (r173RotationInv _),
        r173Rotation_mul_inv _ (turn_unit _),r173Rotation_mul_comm U,r173Rotation_mul_one]
    exact ⟨rfl,rfl⟩

theorem paired (f : TreeN → F) (d : TreeN)
    (h : ∀ j, f (s (d+(j+j))) = -f (d+(j+j))) (n : TreeN) :
    signedSum f d (n+n) = 𝟘 ∧ product f d (n+n) = U := by
    induction n with
    | nil => exact ⟨rfl,rfl⟩
    | cons a n ih =>
        cases a
        change signedSum f d (s n+s n) = 𝟘 ∧ product f d (s n+s n) = U
        rw [TreeN.succ_add,TreeN.add_succ,(pair_cancel f d (n+n) (h n)).1,
            (pair_cancel f d (n+n) (h n)).2]
        exact ih

variable (p : OmegaNode o) (c : Site) (b : TreeN)
local notation "V" => OmegaHaarNamedEnergyCompletion p
local notation "O" => orbit p c b
local notation "A" => meter p c
local notation "Y" => trim p c

def inlet (x : V) (j : TreeN) := pilot p c x * feed p c x (s j)

theorem transport (x : V) (d j : TreeN) :
    A (O x (s (d+j))) = M (product (inlet p c x) d j) (A (O x (s d))) := by
    induction j with
    | nil =>
        change A (O x (s (d+o))) = M U _
        rw [TreeN.add_zero,r173Rotation_mul_comm,r173Rotation_mul_one]
    | cons a j ih =>
        cases a
        change A (O x (s (d+s j))) =
            M (M (turn (inlet p c x (d+j))) (product (inlet p c x) d j)) _
        rw [TreeN.add_succ,history p c b x (s (d+j)),ih,r173Rotation_mul_assoc]
        rfl

def error (x : V) (d n : TreeN) := D (gap (A (O x n)) (A (O (Y x d) n)))

theorem exact_error (x : V) (hu : r173RotationUnit (A x)) (d j : TreeN) :
    error p c b x d (s (d+j)) = D (gap (product (inlet p c x) d j) U) := by
    have h : s d ≤ₚ s (d+j) := by
        rw [← TreeN.succ_add]
        exact TreeN.le_add _ _
    rw [error,frozen p c b x d _ h,transport]
    exact chord _ _ (UniformMeter.unit_history p c b x hu _)

def stable (x : V) := ∀ k, ∃ m, ∀ d n, m ≤ₚ d → error p c b x d n ≤ ofQ (δ k)
def smallProducts (f : TreeN → F) := ∀ k, ∃ m, ∀ d j, m ≤ₚ d →
    D (gap (product f d j) U) ≤ ofQ (δ k)

theorem criterion (x : V) (hu : r173RotationUnit (A x)) :
    stable p c b x ↔ smallProducts (inlet p c x) := by
    constructor
    · intro h k
      obtain ⟨m,hm⟩ := h k
      refine ⟨m,fun d j hd => ?_⟩
      rw [← exact_error p c b x hu]
      exact hm _ _ hd
    · intro h k
      obtain ⟨m,hm⟩ := h k
      refine ⟨m,fun d n hd => ?_⟩
      rcases TreeN.le_or_lt n (s d) with hn|hn
      · rw [error,preserved_prefix p c b x d n hn]
        simp only [gap,r173RotationNorm,add_neg_cancel,zero_add,mul_zero]
        have he := TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k)
        rwa [ofQ_zero] at he
      · obtain ⟨j,rfl⟩ := TreeN.exists_of_le (TreeN.le_of_lt hn)
        rw [TreeN.succ_add,exact_error p c b x hu]
        exact hm d j hd

include b in
theorem second_sufficient (x : V) (hp : pilot p c x = 𝟙) (hu : r173RotationUnit (A x))
    (K : F) (hK : ∀ j, SecondMoment.moment p c x j ≤ K) :
    smallProducts (inlet p c x) :=
    (criterion p c b x hu).mp (UniformMeter.fixed_state p c b x hp hu K hK)

end CNNA.InletTail
