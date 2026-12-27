import Phase3_0270.TinyBounds

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge
namespace CNNA.PaperEPrototype.ReturnStep

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "M" => r173RotationMul

def gap (r : F) (k m : TreeN) := num k*r + -num m

abbrev Rel := TreeN → TreeN → Prop
abbrev Column := TreeN → TreeN → F

def Unbounded (P : Rel) :=
  ∀ n : TreeN, (∀ k m, Lt n k → P k m → False) → False

def Cell (P : Rel) (x : Column) (e : F) :=
  ∀ i j k l, P i j → P k l → Tiny (x i j + -x k l) e

private theorem close_upper {x y a e : F} (hx : x ≤ a+e) (hy : a ≤ y) : x + -y ≤ e := by
  have h := TreeR.add_le_add hx (flip hy)
  rwa [add_right_comm a e,add_neg_cancel,zero_add] at h

private theorem in_cell (P : Rel) (x : Column) (a e : F)
    (bounds : ∀ i j, P i j → a ≤ x i j ∧ x i j ≤ a+e) : Cell P x e := by
  intro i j k l hij hkl
  obtain ⟨hl,hu⟩ := bounds i j hij
  obtain ⟨hl',hu'⟩ := bounds k l hkl
  have hn := flip (close_upper hu' hl)
  rw [neg_add,neg_neg,add_comm (-(x k l))] at hn
  exact ⟨hn,close_upper hu hl'⟩

private theorem thin_step (x : Column) (a e : F) (he : 𝟘 < e)
    (n : TreeN) (P : Rel) (hp : Unbounded P)
    (bounds : ∀ i j, P i j → a ≤ x i j ∧ x i j ≤ a+num n*e)
    (fail : ∀ Q : Rel, Unbounded Q → (∀ i j, Q i j → P i j) → Cell Q x e → False) :
    False := by
  induction n generalizing P with
  | nil =>
    apply fail P hp (fun _ _ h => h)
    apply in_cell P x a e
    intro i j h
    obtain ⟨hl,hu⟩ := bounds i j h
    change x i j ≤ a+𝟘*e at hu
    rw [zero_mul] at hu
    exact ⟨hl,TreeR.le_trans hu (TreeR.add_le_add_left a (TreeR.le_of_lt he))⟩
  | cons d n ih =>
    cases d
    let Q : Rel := fun i j => P i j ∧ x i j ≤ a+num n*e
    have hu : Unbounded Q := by
      intro N no
      let S : Rel := fun i j => P i j ∧ Lt N i
      have hs : Unbounded S := by
        intro L' h
        apply hp (TreeN.maxN N L')
        intro i j hi hj
        exact h i j (TreeN.lt_of_le_of_lt (TreeN.le_maxN_right _ _) hi)
          ⟨hj,TreeN.lt_of_le_of_lt (TreeN.le_maxN_left _ _) hi⟩
      apply fail S hs (fun _ _ h => h.1)
      apply in_cell S x (a+num n*e) e
      intro i j h
      constructor
      · exact TreeR.le_of_not_lt (fun lt => no i j h.2 ⟨h.1,TreeR.le_of_lt lt⟩)
      · have hb : x i j ≤ a+num (s n)*e := (bounds i j h.1).2
        rwa [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul,← add_assoc] at hb
    exact ih Q hu (fun i j h => ⟨(bounds i j h.1).1,h.2⟩)
      (fun R hR hsub => fail R hR (fun i j hij => (hsub i j hij).1))

theorem thin (x : Column) (e : F) (he : 𝟘 < e) (P : Rel) (hp : Unbounded P)
    (bounds : ∀ i j, P i j → Tiny (x i j) 𝟙)
    (fail : ∀ Q : Rel, Unbounded Q → (∀ i j, Q i j → P i j) → Cell Q x e → False) :
    False := by
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr he : RApart e 𝟘)
  obtain ⟨n,hn⟩ := TreeR.archimedean (d*(𝟙+𝟙))
  have hs := TreeR.mul_lt_mul_of_pos_left he hn
  rw [← mul_assoc,hd,one_mul,mul_comm e] at hs
  have ht := TreeR.add_le_add_left (-𝟙) (TreeR.le_of_lt hs)
  rw [← add_assoc,neg_add_cancel,zero_add] at ht
  exact thin_step x (-𝟙) e he n P hp
    (fun i j h => ⟨(bounds i j h).1,TreeR.le_trans (bounds i j h).2 ht⟩) fail

theorem num_nonneg (k : TreeN) : (𝟘 : F) ≤ num k :=
  ofQ_le_ofQ (TOField.natCast_le (TreeN.zero_le k))

theorem num_times_nonneg (k : TreeN) {r : F} (hr : 𝟘 < r) : 𝟘 ≤ num k*r :=
  r84C_mul_nonneg (num_nonneg k) (TreeR.le_of_lt hr)

theorem bounded_residues (r : F) (hr : 𝟘 < r) :
    Unbounded (fun i j => Tiny (gap r i j) 𝟙) := by
  intro n no
  let a := num (s n)*r
  have ha : 𝟘 ≤ a := num_times_nonneg (s n) hr
  have h (m : TreeN) : num m ≤ a := by
    induction m with
    | nil => exact ha
    | cons d m ih =>
      cases d
      change num (s m) ≤ a
      apply TreeR.le_of_not_lt
      intro ht
      rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one] at ht
      have hu := TreeR.add_lt_add_right (-num m) ht
      rw [add_right_comm (num m),add_neg_cancel,zero_add] at hu
      have hl := TreeR.add_le_add_right (-num m) ih
      rw [add_neg_cancel] at hl
      have hn := flip (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
      rw [neg_zero] at hn
      exact no (s n) m (TreeN.lt_succ_self n) ⟨TreeR.le_trans hn hl,TreeR.le_of_lt hu⟩
  obtain ⟨m,hm⟩ := TreeR.archimedean a
  exact TreeR.not_lt_of_le (h m) hm

theorem box (r : F) (hr : 𝟘 < r) (n : TreeN) (e : F) (he : 𝟘 < e)
    (no : ∀ i j k l, Lt (i+n) k →
      Tiny (gap r k l + -gap r i j) e →
      Tiny ((z k).1 + -(z i).1) e → Tiny ((z k).2 + -(z i).2) e → False) :
    False := by
  apply thin (gap r) e he _ (bounded_residues r hr) (fun _ _ h => h)
  intro Q hQ _ hg
  apply thin (fun i _ => (z i).1) e he _ hQ (fun i _ _ => (z_tiny i).1)
  intro R hR hrq hx
  apply thin (fun i _ => (z i).2) e he _ hR (fun i _ _ => (z_tiny i).2)
  intro S hS hsr hy
  apply hS o
  intro i j _ hij
  apply hS (i+n)
  intro k l hi hkl
  have h1 := hsr i j hij
  have h2 := hsr k l hkl
  exact no i j k l hi (hg _ _ _ _ (hrq k l h2) (hrq i j h1))
    (hx _ _ _ _ h2 h1) (hy _ _ _ _ hkl hij)

end CNNA.PaperEPrototype.ReturnStep
