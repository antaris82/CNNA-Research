import InletTail
import Phase3_0224.CL222SharedTicks

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.LoadedContact CNNA.InletTail
open CNNA.SixArm (Site)
open CNNA.InfiniteBlocks (small_error trim)
open CNNA.DurationBound (gap four)
open CNNA.ContactTreeN (turn turn_zero)
namespace CNNA.PairedTail

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "δ" => (eps : TreeN → QStar)
local notation "e" k:max => ofQ (δ k)
local notation "t" => omegaRealTwo
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 500000

def alternating (f : TreeN → F) := ∀ n : TreeN, f (s (n+n)) = -f (n+n)
def scalarCauchy (f : TreeN → F) := ∀ k, ∃ m, ∀ d j, m ≤ₚ d →
    signedSum f d j * signedSum f d j ≤ e k

theorem small_input (p : OmegaNode o) (c : Site) (x : OmegaHaarNamedEnergyCompletion p)
    (hp : pilot p c x = 𝟙) (k : TreeN) :
    ∃ m, ∀ d, m ≤ₚ d → inlet p c x d * inlet p c x d ≤ e k := by
    obtain ⟨m,hm⟩ := small_error p c x k
    refine ⟨m,fun d hd => ?_⟩
    let v := ffLateralIn p c.g.second d
    have h := IsometricLimit.meter p (fun y => y) (fun _ _ => rfl) x (trim p c x d)
        v (cl104_gWW p c.g.second d)
    have hv : omegaHaarCompletion_pair p v (trim p c x d) = 𝟘 :=
        FullReturn.remote_zero p c.toPorts x d d (TreeN.le_refl d)
    unfold inlet
    rw [hp,one_mul]
    dsimp only at h
    rw [hv,neg_zero,add_zero] at h
    exact TreeR.le_trans h (hm d hd)

theorem split_prefix (f : TreeN → F) (d j : TreeN) :
    signedSum f o (d+j) = signedSum f d j + signedSum f o d ∧
    product f o (d+j) = M (product f d j) (product f o d) := by
    induction j with
    | nil =>
        change signedSum f o (d+o) = signedSum f d o + signedSum f o d ∧ product f o (d+o) = M (product f d o) (product f o d)
        rw [TreeN.add_zero]
        change _ = 𝟘 + signedSum f o d ∧ _ = M U (product f o d)
        rw [zero_add,r173Rotation_mul_comm,r173Rotation_mul_one]
        exact ⟨rfl,rfl⟩
    | cons h j ih =>
        cases h
        change signedSum f o (d+s j) = signedSum f d (s j) + signedSum f o d ∧ product f o (d+s j) = M (product f d (s j)) (product f o d)
        rw [TreeN.add_succ]
        change f (o+(d+j)) + signedSum f o (d+j) = (f (d+j) + signedSum f d j) + _ ∧
            M (turn (f (o+(d+j)))) (product f o (d+j)) =
            M (M (turn (f (d+j))) (product f d j)) _
        rw [TreeN.zero_add,ih.1,ih.2,add_assoc,r173Rotation_mul_assoc]
        exact ⟨rfl,rfl⟩

theorem parity_read (f : TreeN → F) (hf : alternating f) (d : TreeN) :
    (signedSum f o d = 𝟘 ∧ product f o d = U) ∨
    ∃ j, d = s j ∧ signedSum f o d = f j ∧ product f o d = turn (f j) := by
    have h (n : TreeN) : signedSum f o (n+n) = 𝟘 ∧ product f o (n+n) = U :=
        paired f o (fun j => by rw [TreeN.zero_add]; exact hf j) n
    have ht (n : TreeN) : TreeN.two*n = n+n := by
        change (s TreeN.one)*n = _
        rw [TreeN.succ_mul,TreeN.one_mul]
    rcases SharedTicks.split d with ⟨j,hj⟩|⟨j,hj⟩
    · rw [hj,ht]
      exact Or.inl (h j)
    · rw [hj,ht]
      refine Or.inr ⟨j+j,rfl,?_,?_⟩
      · change f (o+(j+j))+signedSum f o (j+j) = _
        rw [TreeN.zero_add,(h j).1,add_zero]
      · change M (turn (f (o+(j+j)))) (product f o (j+j)) = _
        rw [TreeN.zero_add,(h j).2,r173Rotation_mul_one]

theorem four_bound {u v : F} (k : TreeN) (hu : u ≤ e (s (s k))) (hv : v ≤ e (s (s k))) :
    t*u + t*v ≤ e k := by
    rw [omegaRealTwo_mul_eq_add,omegaRealTwo_mul_eq_add]
    have h := TreeR.add_le_add (TreeR.add_le_add hu hu) (TreeR.add_le_add hv hv)
    rwa [← ofQ_add,eps_succ_add,← ofQ_add,eps_succ_add] at h

theorem gap_bound (z w : C) :
    D (gap z w) ≤ t * D (gap z U) + t * D (gap w U) := by
    have h (a b c : F) :
        (a + -b)*(a + -b) ≤ t*((a + -c)*(a + -c)) + t*((b + -c)*(b + -c)) := by
        have g := omegaReal_square_triangle (a + -c) (-(b + -c))
        rwa [neg_mul_neg,neg_add,neg_neg,add_assoc,add_comm (-b) c,← add_assoc (-c),
            neg_add_cancel,zero_add] at g
    have hh := TreeR.add_le_add (h z.1 w.1 U.1) (h z.2 w.2 U.2)
    rw [add_add_add_comm,← left_distrib,← left_distrib] at hh
    exact hh

theorem estimates (f : TreeN → F) (hf : alternating f) (k m : TreeN)
    (hm : ∀ j, m ≤ₚ j → f j*f j ≤ e (s (s k))) (d : TreeN) (hd : s m ≤ₚ d) :
    signedSum f o d * signedSum f o d ≤ e k ∧ D (gap (product f o d) U) ≤ e k := by
    rcases parity_read f hf d with ⟨h,g⟩|⟨j,rfl,h,g⟩
    · have he := TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k)
      rw [ofQ_zero] at he
      simp only [h,g,gap,r173RotationNorm,add_neg_cancel,mul_zero,zero_add]
      exact ⟨he,he⟩
    · have ht := hm j (TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hd))
      rw [h,g]
      have he := DurationBound.chord (f j) U (product_unit f o o)
      rw [r173Rotation_mul_one,DurationBound.four,right_distrib] at he
      exact ⟨TreeR.le_trans ht (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_trans
          (TreeN.le_succ k) (TreeN.le_succ _)))), TreeR.le_trans he (four_bound k ht ht)⟩

theorem convergence (f : TreeN → F) (hf : alternating f)
    (hs : ∀ k, ∃ m, ∀ d, m ≤ₚ d → f d*f d ≤ e k) :
    scalarCauchy f ∧ smallProducts f := by
    have both (k : TreeN) : ∃ m, ∀ d j, m ≤ₚ d →
        signedSum f d j * signedSum f d j ≤ e k ∧ D (gap (product f d j) U) ≤ e k := by
        obtain ⟨m,hm⟩ := hs (s (s (s (s k))))
        refine ⟨s m,fun d j hd => ?_⟩
        obtain ⟨a,b⟩ := estimates f hf (s (s k)) m hm d hd
        obtain ⟨g,h⟩ := estimates f hf (s (s k)) m hm (d+j) (TreeN.le_trans hd (TreeN.le_add d j))
        have e₁ := omegaReal_square_triangle (signedSum f o (d+j)) (-(signedSum f o d))
        have e₂ := gap_bound (product f o (d+j)) (product f o d)
        rw [neg_mul_neg] at e₁
        have g₁ := TreeR.le_trans e₁ (four_bound k g a)
        have g₂ := TreeR.le_trans e₂ (four_bound k h b)
        rw [(split_prefix f d j).1,add_assoc,add_neg_cancel,add_zero] at g₁
        rw [(split_prefix f d j).2,chord _ _ (product_unit f o d)] at g₂
        exact ⟨g₁,g₂⟩
    constructor
    · intro k
      obtain ⟨m,hm⟩ := both k
      exact ⟨m,fun d j hd => (hm d j hd).1⟩
    · intro k
      obtain ⟨m,hm⟩ := both k
      exact ⟨m,fun d j hd => (hm d j hd).2⟩

theorem one_world (p : OmegaNode o) (c : Site) (b : TreeN) (x : OmegaHaarNamedEnergyCompletion p)
    (hp : pilot p c x = 𝟙) (hu : r173RotationUnit (meter p c x))
    (hf : alternating (inlet p c x)) : scalarCauchy (inlet p c x) ∧ stable p c b x := by
    obtain ⟨h,g⟩ := convergence _ hf (small_input p c x hp)
    exact ⟨h,(criterion p c b x hu).mpr g⟩

end CNNA.PairedTail
