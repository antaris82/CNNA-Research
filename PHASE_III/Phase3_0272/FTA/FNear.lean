import Phase3_0272.FTA.FResidual

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

theorem cancelScale {x y a : F} (ha : 𝟘 ≤ a) (h : x*a < y*a) : x < y := by
    obtain ⟨k,hk⟩ := gap h
    obtain ⟨u,hu,hu'⟩ := scaleSmall ha (dp k)
    rcases lt_cotrans y (pl (a:=x) hu) with good|bad
    · exact good
    have H := mr ha (weak bad)
    rw [right_distrib] at H
    exact (TreeR.not_lt_of_le H (TreeR.lt_trans (sl _ hu') hk)).elim

theorem nearFactor (rs : List C) (r : C) (t : F) (ht : 𝟘 < t)
        (h : M (factors 𝟙 rs r) < powR t (Word.depth rs)) :
        ∃ u, u ∈ rs ∧ M (r + -u) < t := by
    induction rs with
    | nil =>
        change M (𝟙:C) < 𝟙 at h
        rw [oneM] at h
        exact (TreeR.not_lt_of_le (refl _) h).elim
    | cons x xs ih =>
        change M ((r+ -x)*factors 𝟙 xs r) < t*powR t (Word.depth xs) at h
        rw [times] at h
        rcases lt_cotrans (t*M (factors 𝟙 xs r)) h with a|a
        · exact ⟨x,.head _,cancelScale (nz _) a⟩
        · rw [mul_comm t,mul_comm t] at a
          obtain ⟨u,hu,hd⟩ := ih (cancelScale (weak ht) a)
          exact ⟨u,.tail _ hu,hd⟩

theorem zeroFactor (rs : List C) (x : C) (hx : x ∈ rs) : factors 𝟙 rs x = 𝟘 := by
    induction rs with
    | nil => cases hx
    | cons y ys ih =>
        change (x + -y)*factors 𝟙 ys x = 𝟘
        cases hx with
        | head => rw [add_neg_cancel,zero_mul]
        | tail _ hy => rw [ih hy,mul_zero]

theorem dyadicPower (k n : TreeN) : powR (δ k) n = δ (k*n) := by
    induction n with
    | nil =>
        change (𝟙:F) = ofQ (eps (k*o))
        rw [TreeN.mul_zero,eps_zero,ofQ_one]
    | cons j n ih =>
        cases j
        change δ k * powR (δ k) n = δ (k*s n)
        rw [ih,TreeN.mul_succ]
        unfold δ
        rw [eps_add,ofQ_mul]

theorem nearby {n : TreeN} (ih : Split n) (c : C) (cs : List C) (hn : Word.depth cs = n)
        (k : TreeN) (r : C) (hr : M (horner 𝟙 (c::cs) r) < δ (precision n k)) :
        ∃ u, M (r + -u) < δ (s k) ∧ M (horner 𝟙 (c::cs) u) < δ (precision n (s k)) := by
    obtain ⟨v,hv⟩ := residualSmall ih c cs hn _ (dp (precision n (s k)))
    obtain ⟨rs,hg,hs⟩ := fibre ih c cs hn v
    have hh := TreeR.lt_of_le_of_lt (minus (hs r))
        (TreeR.lt_trans (sa hr (weak hv)) (slack n k))
    change M (factors 𝟙 rs r) < δ (s k * s n) at hh
    rw [← dyadicPower,← hg] at hh
    obtain ⟨u,hu,hd⟩ := nearFactor rs r _ (dp (s k)) hh
    exact ⟨u,hd,by rw [hs u,zeroFactor rs u hu,zero_add];exact hv⟩

end CNNA.WordPolar.Track.FTA
