import Phase3_0272.FTA.FBound

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

def Split (n : TreeN) := ∀ xs : List C, Word.depth xs = n →
    ∃ rs : List C, Word.depth rs = n ∧ ∀ z, horner 𝟙 xs z = factors 𝟙 rs z

variable {n : TreeN} {t : F}

theorem fibre (ih : Split n) (c : C) (cs : List C) (hn : Word.depth cs = n) (v : C) :
        ∃ rs : List C, Word.depth rs = s n ∧ ∀ z,
            horner 𝟙 (c::cs) z = factors 𝟙 rs z + horner 𝟙 (c::cs) v := by
    obtain ⟨rs,hg,hs⟩ := ih (divided 𝟙 v cs) ((divided_depth _ _ _).trans hn)
    refine ⟨v::rs,congrArg TreeN.succ hg,fun z => ?_⟩
    rw [divide_step 𝟙 z v,hs]
    rfl

theorem minus {x y z : C} (h : x = y+z) : M y ≤ M x + M z := by
    have H := triangle x (-z)
    rw [h,add_assoc,add_neg_cancel,add_zero,negM] at H
    rw [h]
    exact H

theorem lower (ht : 𝟙 ≤ t) (rs : List C) (z : C)
        (h : ∀ x, x ∈ rs → t ≤ M (z + -x)) :
        𝟙 ≤ M (factors 𝟙 rs z) ∧ (rs ≠ [] → t ≤ M (factors 𝟙 rs z)) := by
    induction rs with
    | nil =>
        exact ⟨by change 𝟙 ≤ M (𝟙:C);rw [oneM];exact refl _, fun h' => (h' rfl).elim⟩
    | cons x xs ih =>
        have hh := (ih (fun y hy => h y (.tail _ hy))).1
        have hm : t ≤ M (factors 𝟙 (x::xs) z) := by
            change t ≤ M ((z + -x)*factors 𝟙 xs z)
            rw [times]
            exact TreeR.le_trans (h x (.head _))
                (by have H := ml (nz (z + -x)) hh;rw [mul_one] at H;exact H)
        exact ⟨TreeR.le_trans ht hm,fun _ => hm⟩

theorem sublevel (ih : Split n) (c : C) (cs : List C) (hn : Word.depth cs = n) :
        ∃ b : F, ∀ z : C, M (horner 𝟙 (c::cs) z) ≤ M (horner 𝟙 (c::cs) 𝟘) → M z ≤ b := by
    let P := horner (𝟙:C) (c::cs)
    obtain ⟨rs,hg,hs⟩ := fibre ih c cs hn 𝟘
    let D := M (P 𝟘) + M (P 𝟘) + 𝟙
    refine ⟨D+weight rs,fun z hz => TreeR.le_of_not_lt (fun h => ?_)⟩
    have ht : 𝟙 ≤ D := plus' (sums (nz _) (nz _))
    have hD : D ≤ M (factors 𝟙 rs z) := by
        apply (lower ht rs z ?_).2
        · intro h'
          rw [h'] at hg
          cases hg
        · intro x hx
          have b := triangle (z+ -x) x
          rw [add_assoc,neg_add_cancel,add_zero] at b
          exact back (TreeR.le_trans (weak h) (TreeR.le_trans b (al _ (weightBound rs x hx))))
    exact TreeR.not_lt_of_le (TreeR.le_trans hD (TreeR.le_trans (minus (hs z))
        (ar _ hz))) (pl z1)

theorem exhaust (P : C → C) (e d : F) (hd : 𝟘 < d)
        (h : ∀ r, M (P r) ≤ M (P 𝟘) → M (P r) < e ∨ ∃ u, M (P u)+d ≤ M (P r)) :
        ∃ v, M (P v) < e := by
    have go (k : TreeN) : (∃ v, M (P v) < e) ∨ ∃ r, M (P r)+natR k*d ≤ M (P 𝟘) := by
        induction k with
        | nil =>
            refine .inr ⟨𝟘,?_⟩
            change M (P 𝟘)+natR o*d ≤ _
            rw [show (natR o : F) = 𝟘 from ofQ_zero,zero_mul,add_zero]
            exact refl _
        | cons j k hk =>
            cases j
            rcases hk with ok|⟨r,hr⟩
            · exact .inl ok
            rcases h r (TreeR.le_trans (plus (prod (nnat k) (weak hd))) hr) with f|⟨u,hu⟩
            · exact .inl ⟨r,f⟩
            refine .inr ⟨u,?_⟩
            change M (P u)+natR (s k)*d ≤ _
            rw [nstep,right_distrib,one_mul,← add_assoc]
            exact TreeR.le_trans (ar _ hu) hr
    obtain ⟨k,hk⟩ := exLarge (M (P 𝟘)) hd
    rcases go k with ok|⟨r,hr⟩
    · exact ok
    · exact (TreeR.not_lt_of_le (TreeR.le_trans (plus' (nz _)) hr) hk).elim

theorem residualSmall (ih : Split n) (c : C) (cs : List C) (hn : Word.depth cs = n)
        (e : F) (he : 𝟘 < e) : ∃ v, M (horner 𝟙 (c::cs) v) < e := by
    let P := horner (𝟙:C) (c::cs)
    obtain ⟨B,hB⟩ := sublevel ih c cs hn
    have h0 := TreeR.le_trans (nz _) (hB 𝟘 (refl _))
    let b := 𝟙+B+weight cs+M (P 𝟘)
    have hq : 𝟙+B ≤ b := TreeR.le_trans (plus (wn _)) (plus (nz _))
    have hb := TreeR.le_trans (plus h0) hq
    have hc : Bdd b cs := (weightBound cs).mono (TreeR.le_trans
        (plus' (sums (weak z1) h0)) (plus (nz _)))
    have hm : M (P 𝟘) ≤ b := plus' (sums (sums (weak z1) h0) (wn _))
    have ge := top_ge hb n
    have big := TreeR.le_trans (plus (a:=b) (weak z1)) ge.1
    obtain ⟨a,ha,h2⟩ := smaller he
    obtain ⟨d,hd,drop⟩ := descentAux n o (top b n) a (TreeR.le_trans hb big) ha
    apply exhaust P e d hd
    intro r hr
    rcases lt_cotrans (M (P r)) (TreeR.lt_trans (pl ha) h2) with g|g
    · have br := TreeR.le_trans (hB r hr) (TreeR.le_trans (plus' (weak z1)) hq)
      have hdv := capDiv hb cs hc r br
      rw [hn] at hdv
      obtain ⟨w,_,hw⟩ := drop _ ((divided_depth 𝟙 r cs).trans hn) (hdv.mono ge.2)
          r (P r) (TreeR.le_trans br big) (TreeR.le_trans hr (TreeR.le_trans hm big)) (weak g)
      refine .inr ⟨r+w,?_⟩
      have eq : P (r+w) = P r + pw w (s o) * horner 𝟙 (divided 𝟙 r cs) (r+w) := by
          unfold P
          rw [divide_step 𝟙 (r+w) r,add_right_comm r w,add_neg_cancel,zero_add,add_comm]
          rw [show pw w (s o) = w from mul_one w]
      rw [eq]
      exact hw
    · exact .inl g

end CNNA.WordPolar.Track.FTA
