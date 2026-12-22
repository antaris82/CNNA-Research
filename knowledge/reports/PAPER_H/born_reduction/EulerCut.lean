import AtomTests

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.EarlyInlet
namespace CNNA.EulerCut

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "cn" => (natCast : TreeN → Q)
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

def scan (q : Q) : TreeN → TreeN
    | [] => o
    | _::n => if cn n < q then s n else scan q n

theorem scan_spec (q : Q) (n : TreeN) (h : q ≤ cn n) (j : TreeN) :
        j <ₚ scan q n ↔ cn j < q := by
    induction n with
    | nil =>
        constructor
        · intro hj
          exact False.elim (TreeN.not_lt_zero j hj)
        · intro hj
          exact False.elim (TOField.not_lt_of_le (TOField.le_trans h (TOField.natCast_nonneg j)) hj)
    | cons l n ih =>
        cases l
        change j <ₚ (if cn n < q then s n else scan q n) ↔ _
        split
        next hn =>
            constructor
            · intro hj
              exact TOField.lt_of_le_of_lt (TOField.natCast_le (TreeN.le_of_lt_succ hj)) hn
            · intro hj
              apply TreeN.lt_succ_of_le
              apply TreeN.le_of_not_lt
              intro hs
              exact TOField.not_lt_of_le
                  (TOField.le_trans h (TOField.natCast_le (TreeN.succ_le_of_lt hs))) hj
        next hn => exact ih (TOField.le_of_not_lt hn)

def ceil (q : Q) : TreeN := scan q (archBound q)

theorem ceil_spec (q : Q) (j : TreeN) : j <ₚ ceil q ↔ cn j < q :=
    scan_spec q (archBound q) (TOField.le_archBound q) j

theorem ceil_lower (q : Q) : q ≤ cn (ceil q) := by
    apply TOField.le_of_not_lt
    intro h
    exact TreeN.lt_irrefl _ ((ceil_spec q _).mpr h)

theorem ceil_upper (q : Q) (hq : 𝟘 ≤ q) : cn (ceil q) ≤ q + 𝟙 := by
    cases he : ceil q with
    | nil =>
        change (𝟘 : Q) ≤ q + 𝟙
        have h := TOField.add_le_add hq (TOField.zero_le_one (K:=Q))
        rw [zero_add] at h
        exact h
    | cons l n =>
        cases l
        have hh : n <ₚ ceil q := by rw [he]; exact TreeN.lt_succ_self _
        have hn := TOField.le_of_lt ((ceil_spec q n).mp hh)
        change 𝟙 + cn n ≤ q + 𝟙
        rw [add_comm q]
        exact TOField.add_le_add_left _ hn

def size (b : TreeN) : Q := r249P b * r249P b
def mesh (b : TreeN) : Q := c109T b * c109T b

theorem size_pos (b : TreeN) : 𝟘 < size b := TOField.mul_pos (c109_P_pos b) (c109_P_pos b)
theorem mesh_pos (b : TreeN) : 𝟘 < mesh b := TOField.mul_pos (c109_t_pos b) (c109_t_pos b)

theorem inverse (b : TreeN) : size b * mesh b = 𝟙 := by
    unfold size mesh
    rw [mul_mul_mul_comm (r249P b) (r249P b) (c109T b),c109_Pt,mul_one]

def cut (τ : Q) (b : TreeN) := ceil (τ * size b)

theorem before (τ : Q) (b j : TreeN) : j <ₚ cut τ b ↔ scaledTime b j < ofQ τ := by
    rw [cut,ceil_spec]
    change cn j < τ*size b ↔ ofQ (cn j * mesh b) < ofQ τ
    constructor
    · intro h
      have hh := TOField.mul_lt_mul_of_pos_right (mesh_pos b) h
      rw [mul_assoc τ,inverse,mul_one] at hh
      exact ofQ_lt_ofQ hh
    · intro h
      have hh := TOField.mul_lt_mul_of_pos_right (size_pos b) (lt_of_ofQ_lt h)
      rw [mul_assoc (cn j),mul_comm (mesh b),inverse,mul_one] at hh
      exact hh

theorem bounds (τ : Q) (ht : 𝟘 ≤ τ) (b : TreeN) :
        ofQ τ ≤ scaledTime b (cut τ b) ∧ scaledTime b (cut τ b) ≤ ofQ τ + ofQ (mesh b) := by
    have hm := TOField.le_of_lt (mesh_pos b)
    have h1 := TOField.mul_le_mul_of_nonneg_right hm (ceil_lower (τ*size b))
    have h2 := TOField.mul_le_mul_of_nonneg_right hm
        (ceil_upper (τ*size b) (TOField.mul_nonneg ht (TOField.le_of_lt (size_pos b))))
    rw [mul_assoc τ,inverse,mul_one] at h1
    rw [right_distrib,one_mul,mul_assoc τ,inverse,mul_one] at h2
    rw [← ofQ_add]
    exact ⟨ofQ_le_ofQ h1,ofQ_le_ofQ h2⟩

theorem mesh_limit : ConvergesTo (fun b => ofQ (mesh b)) 𝟘 := by
    have h := TreeR.converges_mul native_inverse_arity_converges native_inverse_arity_converges
    rw [zero_mul] at h
    have he : (fun b => ofQ (mesh b)) = (fun b => ofQ (c109T b) * ofQ (c109T b)) := by
        funext b
        rw [mesh,ofQ_mul]
    rw [he]
    exact h

theorem cut_limit (τ : Q) (ht : 𝟘 ≤ τ) :
        ConvergesTo (fun b => scaledTime b (cut τ b)) (ofQ τ) := by
    intro k
    obtain ⟨m,hm⟩ := mesh_limit k
    refine ⟨m,?_⟩
    intro b hb
    obtain ⟨h1,h2⟩ := bounds τ ht b
    have hh := (hm b hb).1
    rw [zero_add] at hh
    have h3 := TreeR.add_le_add h1 (ofQ_le_ofQ (eps_nonneg (K:=Q) k))
    rw [ofQ_zero,add_zero] at h3
    exact ⟨TreeR.le_trans h2 (TreeR.add_le_add_left _ hh),h3⟩


theorem cut_deep (τ : Q) (ht : 𝟘 < τ) : JointReduction.Deep (cut τ) := by
    intro m
    let x := cn m * inv τ
    refine ⟨archBound x,?_⟩
    intro b hb
    have h1 : cn (archBound x) ≤ r249P b :=
        TOField.natCast_le (TreeN.le_trans hb (TreeN.le_trans (TreeN.le_succ b) (TreeN.le_succ (s b))))
    have h2 : (𝟙 : Q) ≤ r249P b := by
        have h := TOField.add_le_add_left 𝟙 (TOField.natCast_nonneg (K:=Q) (s b))
        rw [add_zero] at h
        exact h
    have h3 := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (c109_P_pos b)) h2
    rw [mul_one] at h3
    have h4 : x ≤ size b := TOField.le_trans (TOField.le_archBound x) (TOField.le_trans h1 h3)
    have h5 := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt ht) h4
    unfold x at h5
    rw [mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos ht),mul_one,mul_comm (size b)] at h5
    apply TreeN.le_of_not_lt
    intro h
    have h6 := TOField.le_trans h5 (ceil_lower (τ*size b))
    exact TOField.not_lt_of_le h6 (TOField.natCast_lt h)

theorem at_or_after (τ : Q) (b j : TreeN) :
        cut τ b ≤ₚ j ↔ ofQ τ ≤ scaledTime b j := by
    constructor
    · intro h
      have hh := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (mesh_pos b))
          (TOField.le_trans (ceil_lower (τ*size b)) (TOField.natCast_le h))
      rw [mul_assoc τ,inverse,mul_one] at hh
      exact ofQ_le_ofQ hh
    · intro h
      apply TreeN.le_of_not_lt
      intro hj
      exact TreeR.not_lt_of_le h ((before τ b j).mp hj)

theorem interval (σ τ : Q) (b j : TreeN) :
        (cut σ b ≤ₚ j ∧ j <ₚ cut τ b) ↔
        (ofQ σ ≤ scaledTime b j ∧ scaledTime b j < ofQ τ) :=
    and_congr (at_or_after σ b j) (before τ b j)

theorem cut_mono {σ τ : Q} (h : σ ≤ τ) (b : TreeN) : cut σ b ≤ₚ cut τ b := by
    apply (at_or_after σ b _).mpr
    exact TreeR.le_trans (ofQ_le_ofQ h) ((at_or_after τ b _).mp (TreeN.le_refl _))

theorem cut_zero (b : TreeN) : cut 𝟘 b = o := by
    apply TreeN.le_antisymm _ (TreeN.zero_le _)
    apply (at_or_after 𝟘 b o).mpr
    rw [ofQ_zero]
    exact time_nonneg b o

end CNNA.EulerCut
