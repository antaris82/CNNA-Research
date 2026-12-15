import Phase3_0154.ExteriorTwoLetterEntry
-- CL-46 (claim a7b0756568ea4f2ea4b98bd5d10ad2b8): accepted candidate TwoEntryNoise.lean, body verbatim; integrated as comparison module Bridge.EntryNoise.TwoEntryNoise.
-- No import line was renamed; all other lines are unchanged.

open CSR CRing TField TreeR
namespace LocalStar.Rootless.EntryNoise

local notation "twoQ" => (𝟙+𝟙 : QStar)
local notation "sixQ" => ((twoQ+𝟙)*twoQ)
local notation "nQ" => (((sixQ*twoQ)*twoQ)+ -(𝟙+(twoQ*twoQ)))
local notation "dQ" => ((nQ*nQ)+ -𝟙)
local notation "gQ" => (inv (nQ + -𝟙))
local notation "nR" => TreeR.ofQ nQ
local notation "dR" => TreeR.ofQ (inv dQ)
local notation "gR" => TreeR.ofQ gQ
local notation "R" => TreeR QStar

def box (e x : R) : Prop := -e ≤ x ∧ x ≤ e

def row (x y : R) : R := dR * (nR*x + -y)

def read (o : OmegaNode TreeN.zero) (a b : R) : R × R :=
    let z := p3exRunCuts o (ffEnterTwo o) (ffEnterPacket o a b)
    (ffLeftEntryRead o z, ffRightEntryRead o z)

theorem read_eq (o : OmegaNode TreeN.zero) (a b : R) :
    read o a b = (a*nR+b,b*nR+a) := by
    obtain ⟨hl,hr⟩ := ff_two_entry_reads o a b
    change ffLeftEntryRead o _ = _ at hl
    change ffRightEntryRead o _ = _ at hr
    exact Prod.ext hl hr

theorem row_clean (o : OmegaNode TreeN.zero) (a b : R) :
    (row (read o a b).1 (read o a b).2, row (read o a b).2 (read o a b).1) = (a,b) :=
    ff_two_entry_decode o a b

private theorem neg_le_rev {x y : R} (h : x ≤ y) : -y ≤ -x := by
    change RNonneg (-x + -(-y))
    rw [neg_neg, add_comm]
    exact h

private theorem minus_pos : (𝟘 : QStar) < nQ + -𝟙 := by
    decide +kernel

private theorem plus_pos : (𝟘 : QStar) < nQ + 𝟙 := by
    decide +kernel

private theorem n_nonneg : (𝟘 : R) ≤ nR := by
    rw [← TreeR.ofQ_zero]
    apply TreeR.ofQ_le_ofQ
    decide +kernel

private theorem det_factor (n : QStar) : n*n + -𝟙 = (n + -𝟙)*(n+𝟙) := by
    rw [right_distrib n (-𝟙) (n+𝟙), left_distrib n n 𝟙, neg_mul,
      one_mul (n+𝟙), mul_one n, neg_add n 𝟙, ← add_assoc (n*n+n) (-n) (-𝟙),
      add_assoc (n*n) n (-n), add_neg_cancel n, add_zero]

private theorem d_nonneg : (𝟘 : R) ≤ dR := by
    rw [← TreeR.ofQ_zero]
    apply TreeR.ofQ_le_ofQ
    rw [det_factor]
    exact TOField.le_of_lt (TOField.inv_pos (TOField.mul_pos minus_pos plus_pos))

private theorem gain : inv dQ * (nQ + 𝟙) = gQ := by
    have hm := (TOField.ne_of_lt minus_pos).symm
    have hp := (TOField.ne_of_lt plus_pos).symm
    rw [det_factor nQ, TOField.inv_mul_distrib hm hp,
      mul_assoc (inv (nQ + -𝟙)) (inv (nQ+𝟙)) (nQ+𝟙), inv_mul_cancel' hp, mul_one]

private theorem n_gap : (nQ + -𝟙) * gQ = 𝟙 :=
    mul_inv_cancel' ((TOField.ne_of_lt minus_pos).symm)

private theorem row_shuffle (a b c d : R) :
    (a+b)+(c+d) = (a+c)+(b+d) := by
    rw [← add_assoc (a+b) c d, add_assoc a b c, add_comm b c,
      ← add_assoc a c b, add_assoc (a+c) b d]

theorem row_add (x y u v : R) :
    row (x+u) (y+v) = row x y + row u v := by
    unfold row
    rw [left_distrib nR x u, neg_add y v, row_shuffle (nR*x) (nR*u) (-y) (-v),
      left_distrib dR (nR*x + -y) (nR*u + -v)]

private theorem gain_apply (e : R) : dR * (nR*e + e) = gR*e := by
    calc
        _ = dR * ((nR + (𝟙 : R))*e) := by
            rw [right_distrib nR (𝟙 : R) e, one_mul e]
        _ = gR*e := by
            rw [← mul_assoc dR (nR + (𝟙 : R)) e, ← TreeR.ofQ_one (K := QStar),
                ← TreeR.ofQ_add nQ 𝟙, ← TreeR.ofQ_mul (inv dQ) (nQ + 𝟙), gain]

theorem row_sharp (e : R) : row e (-e) = gR*e := by
    rw [row, neg_neg e, gain_apply]

theorem row_noise (e u v : R) (hu : box e u) (hv : box e v) :
    box (gR*e) (row u v) := by
    have hg := gain_apply e
    have hlo := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left n_nonneg hu.1)
        (neg_le_rev hv.2)
    have hhi := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left n_nonneg hu.2)
        (neg_le_rev hv.1)
    rw [neg_neg] at hhi
    refine ⟨?_, ?_⟩
    · have h := TreeR.mul_le_mul_of_nonneg_left d_nonneg hlo
      rwa [mul_neg, ← neg_add, mul_neg, hg] at h
    · exact hg ▸ TreeR.mul_le_mul_of_nonneg_left d_nonneg hhi

theorem decoder_bound (o : OmegaNode TreeN.zero) (a b e u v : R)
    (hu : box e u) (hv : box e v) :
    let p := read o a b
    box (gR*e) (row (p.1+u) (p.2+v) + -a) ∧
    box (gR*e) (row (p.2+v) (p.1+u) + -b) := by
    have ha := congrArg Prod.fst (row_clean o a b)
    have hb := congrArg Prod.snd (row_clean o a b)
    change row (read o a b).1 (read o a b).2 = a at ha
    change row (read o a b).2 (read o a b).1 = b at hb
    dsimp only
    rw [row_add, row_add, ha, hb, add_comm a (row u v), add_assoc (row u v) a (-a),
      add_neg_cancel, add_zero, add_comm b (row v u), add_assoc (row v u) b (-b),
      add_neg_cancel, add_zero]
    exact ⟨row_noise e u v hu hv, row_noise e v u hv hu⟩

theorem indistinguishable (o : OmegaNode TreeN.zero) (e : R) :
    read o (gR*e) (-(gR*e)) = (e,-e) ∧
    read o (-(gR*e)) (gR*e) = (-e,e) := by
    generalize hg : gR*e = t
    have h : t*nR + -t = e := by
      calc
        _ = (nR + -𝟙)*t := by rw [right_distrib nR (-(𝟙 : R)) t, neg_mul (𝟙 : R) t, one_mul t, mul_comm nR t]
        _ = e := by rw [← hg, ← mul_assoc (nR + -(𝟙 : R)) gR e, ← TreeR.ofQ_one (K := QStar),
          ← TreeR.ofQ_neg (𝟙 : QStar), ← TreeR.ofQ_add nQ (-𝟙),
          ← TreeR.ofQ_mul (nQ + -𝟙) gQ, n_gap, TreeR.ofQ_one, one_mul e]
    have k : (-t)*nR + t = -e := by
      calc
        _ = -(t*nR + -t) := by rw [neg_add (t*nR) (-t), neg_neg t, neg_mul t nR]
        _ = -e := congrArg (fun z : R => -z) h
    rw [read_eq, read_eq, h, k]
    exact ⟨rfl,rfl⟩

theorem minimax (o : OmegaNode TreeN.zero) (e r : R) (he : (𝟘 : R) ≤ e)
    (f : R × R → R × R)
    (hf : ∀ a b u v, box e u → box e v →
        let p := read o a b
        box r ((f (p.1+u,p.2+v)).1 + -a) ∧
        box r ((f (p.1+u,p.2+v)).2 + -b)) :
    gR*e ≤ r := by
    have hne : -e ≤ e := TreeR.le_trans
      (by have h := neg_le_rev he; rwa [neg_zero] at h) he
    have hp : box e e := ⟨hne, TreeR.le_refl _⟩
    have hn : box e (-e) := ⟨TreeR.le_refl _, hne⟩
    obtain ⟨hpos,hneg⟩ := indistinguishable o e
    have p := hf (gR*e) (-(gR*e)) (-e) e hn hp
    have q := hf (-(gR*e)) (gR*e) e (-e) hp hn
    dsimp only at p q
    rw [hpos] at p
    rw [hneg] at q
    simp only [add_neg_cancel, neg_add_cancel, neg_neg] at p q
    have lo := TreeR.add_le_add_right (gR*e) p.1.1
    have hi := TreeR.add_le_add_right (-(gR*e)) q.1.2
    rw [add_assoc ((f (𝟘,𝟘)).1) (-(gR*e)) (gR*e), neg_add_cancel, add_zero] at lo
    rw [add_assoc ((f (𝟘,𝟘)).1) (gR*e) (-(gR*e)), add_neg_cancel, add_zero] at hi
    have h := TreeR.le_trans lo hi
    change RNonneg (r + -(gR*e) + -(-r + gR*e)) at h
    rw [neg_add (-r) (gR*e), neg_neg r] at h
    change RNonneg (r + -(gR*e))
    apply rnonneg_of_not_rpos_neg
    intro hn
    exact not_rpos_neg_of_rnonneg h (by
      rw [neg_add]
      exact rpos_add_nonneg hn (rnonneg_of_rpos hn))

#print axioms read_eq
#print axioms row_clean
#print axioms row_add
#print axioms row_sharp
#print axioms row_noise
#print axioms decoder_bound
#print axioms indistinguishable
#print axioms minimax

end LocalStar.Rootless.EntryNoise
