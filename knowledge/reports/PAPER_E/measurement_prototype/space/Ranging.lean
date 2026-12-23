import Ambiguity

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NullScreen CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN
namespace CNNA.PaperESpace

local notation "F" => TreeR QStar
local notation "V" => R175Coordinates
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "Z" => TreeZ
local notation "zN" => TreeZ.ofN
local notation "num" => (TreeR.natR : TreeN → F)
local notation "rad" => TreeZ.absN

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem signs_of (x : Z) : x = zN (rad x) ∨ x = -zN (rad x) := by
  cases TreeZ.sign x with
  | zero h => left; rw [h,← TreeZ.ofN_zero,TreeZ.absN_ofN]
  | pos a h => left; rw [h,TreeZ.absN_ofN]
  | neg a h => right; rw [h,TreeZ.absN_neg,TreeZ.absN_ofN]

private theorem align {x y : Z} (h : rad x = rad y) : x = y ∨ x = -y := by
  have t := signs_of x
  rw [h] at t
  rcases t with a|a <;> rcases signs_of y with b|b
  · exact Or.inl (a.trans b.symm)
  · right
    exact a.trans ((neg_neg _).symm.trans (congrArg (fun z => -z) b.symm))
  · right
    exact a.trans (congrArg (fun z => -z) b.symm)
  · exact Or.inl (a.trans b.symm)

theorem ranging {d : TreeN} (hd : TreeN.PathLT o d) {x y : Z}
    (h : rad x = rad y) (k : rad (x+zN d) = rad (y+zN d)) : x = y := by
  rcases align h with t|t
  · exact t
  rcases align k with v|v
  · exact CRing.add_right_cancel v
  rw [t,neg_add] at v
  have he := congrArg ofZR (CRing.add_left_cancel v)
  rw [emb_neg,← natR_eq_ofZR] at he
  have u := plus_pos (cast_pos hd) (cast_pos hd)
  have f := congrArg (fun a => a + num d) he
  rw [neg_add_cancel] at f
  rw [f] at u
  exact False.elim (TreeR.lt_irrefl _ u)

variable {p : N} {c : Site} {T R : H p → H p} {b : TreeN}

def Stamp (p : N) (c : Site) (T : H p → H p) (d : TreeN) (x : Z) (r s : TreeN) :=
  First p c (paths p c T 𝟘) x r ∧ First p c (paths p c T (-zN d)) x s

theorem locate (hh : Native p c (coin b) (coin b) T R) {d r s : TreeN}
    (hd : TreeN.PathLT o d) {x y : Z}
    (hx : Stamp p c T d x r s) (hy : Stamp p c T d y r s) : x = y := by
  unfold Stamp paths at hx hy
  simp only [first_iff hh,neg_zero,add_zero,neg_neg] at hx hy
  exact ranging hd (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2)

theorem decoded (hh : Native p c (coin b) (coin b) T R) {m d : TreeN}
    (h : Routes p c T m d) (hd : TreeN.PathLT o d) (x : Z) :
    (Stamp p c T d x (m+d) m ↔ x = -zN (m+d)) ∧
    (Stamp p c T d x (m+d) ((m+d)+d) ↔ x = zN (m+d)) := by
  obtain ⟨a,b,c₁,d₁⟩ := h
  exact ⟨⟨fun t => locate hh hd t ⟨a,c₁⟩,fun e => e.symm ▸ And.intro a c₁⟩,
    ⟨fun t => locate hh hd t ⟨b,d₁⟩,fun e => e.symm ▸ And.intro b d₁⟩⟩

theorem stationary (hh : Native p c (coin b) (coin b) T R) {d r s : TreeN}
    (hd : TreeN.PathLT o d) (w : TreeN → Z) (hw : ∀ i, Stamp p c T d (w i) r s)
    (f : Z → F) {k l : TreeN} (hk : TreeN.PathLT k l) (Λ : Lorentz) (z : V) :
    w k = w l ∧
    interval (frame Λ z (line (f (w k)) (num k))) (frame Λ z (line (f (w l)) (num l))) =
      (num l + -num k)*(num l + -num k) := by
  have a := locate hh hd (hw k) (hw l)
  rw [a]
  exact ⟨rfl,(site_line f _ hk Λ z).1⟩

private theorem nonneg {x y : F} (h : x ≤ y) : 𝟘 ≤ y + -x := by
  have t := TreeR.add_le_add_right (-x) h
  rwa [add_neg_cancel] at t

private theorem good {x y t : F} (h : x ≤ y) (g : y + -x ≤ t) :
    𝟘 ≤ (t+(y + -x))*(t + -(y + -x)) := by
  have a := nonneg h
  have m := TreeR.add_le_add (TreeR.le_trans a g) a
  rw [zero_add] at m
  have k := TreeR.mul_le_mul_of_nonneg_left m (nonneg g)
  rwa [mul_zero] at k

theorem flight (hh : Native p c (coin b) (coin b) T R)
    {f : Z → F} (hf : Causal f) {j i : Z} {k : TreeN}
    (h : First p c (paths p c T j) i k) (Λ : Lorentz) (z : V) :
    𝟘 ≤ interval (frame Λ z (line (f j) 𝟘)) (frame Λ z (line (f i) (num k))) := by
  rw [covariance,axial,neg_zero,add_zero]
  have e := (first_iff hh j i k).mp h
  have d := signs_of (i + -j)
  rw [← e] at d
  rcases d with t|t
  · have eq : i = j + zN k := by
      rw [← t,← add_assoc,add_comm j i,add_assoc,add_neg_cancel,add_zero]
    have le := TreeZ.add_le_add_left j (zpos k)
    rw [add_zero,← eq] at le
    have ep := congrArg ofZR t
    rw [ofZR_add,emb_neg,← natR_eq_ofZR] at ep
    obtain ⟨ha,hb⟩ := hf _ _ le
    rw [ep] at hb
    exact good ha hb
  · have e' : j + -i = zN k := by
      rw [← neg_neg (zN k),← t,neg_add,neg_neg,add_comm]
    have eq : j = i + zN k := by
      rw [← e',← add_assoc,add_comm i j,add_assoc,add_neg_cancel,add_zero]
    have le := TreeZ.add_le_add_left i (zpos k)
    rw [add_zero,← eq] at le
    have ep := congrArg ofZR e'
    rw [ofZR_add,emb_neg,← natR_eq_ofZR] at ep
    obtain ⟨ha,hb⟩ := hf _ _ le
    rw [ep] at hb
    have v := good ha hb
    rw [neg_add,neg_neg,add_comm (-f j),mul_comm] at v
    rw [neg_add,neg_neg,add_comm (-f i)]
    exact v

end CNNA.PaperESpace
