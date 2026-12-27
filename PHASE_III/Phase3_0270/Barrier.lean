import Phase3_0270.ReturnLaw

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)


private theorem decrease {x r y c : F} (h : x+y<𝟘) (g : x+c*y≤𝟘) (hr : r≤x) (hc : c<𝟙) :
    x+y ≤ -((𝟙+ -c)*r) := by
  have t := TreeR.le_trans (TreeR.le_of_lt (margin_neg h)) (negative hr)
  have f := TreeR.add_le_add g (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (ltgap.mpr hc)) t)
  rw [zero_add,mul_neg,right_distrib,one_mul,neg_mul,add_comm y,← add_assoc,add_assoc x,
    add_neg_cancel,add_zero] at f
  exact f

private theorem next (k j p : TreeN) : k+s j*p = k+j*p+p := by
  rw [TreeN.succ_mul,TreeN.add_comm p,TreeN.add_assoc]

theorem noncross {A B : TreeN → TreeN} {a b c : F} {N : TreeN}
    (hs : a+b=𝟙+𝟙) (h : Meter false a A) (g : Meter true b B)
    (ht : ∀ n, L N n → s (A n+B n)=n) (hr : Returns a) (hc : c=a ∨ c=b)
    (hc1 : c<𝟙) (k m : TreeN) (hk : L N (s k)) (hp : 𝟘<drift a (s k) m) :
    𝟘 ≤ drift a (s k) m + margin (s k) := by
  apply TreeR.le_of_not_lt
  intro hn
  let r := drift a (s k) m
  have hv := TreeR.mul_pos (ltgap.mpr hc1) hp
  obtain ⟨e,he,hd,_⟩ := shrink hv hv
  apply hr N e he
  rintro ⟨p,l,_,st⟩
  have chain (j : TreeN) :
      r ≤ drift a (s k+j*p) (m+j*l) ∧
      drift a (s k+j*p) (m+j*l) + margin (s k+j*p)<𝟘 := by
    induction j with
    | nil =>
      rw [show ([] : TreeN) = o from rfl,TreeN.zero_mul,TreeN.zero_mul,TreeN.add_zero,
        TreeN.add_zero]
      exact ⟨TreeR.le_refl _,hn⟩
    | cons d j ih =>
      cases d
      change r ≤ drift a (s k+s j*p) (m+s j*l) ∧
        drift a (s k+s j*p) (m+s j*l)+margin (s k+s j*p)<𝟘
      rw [next,next,drift_add]
      have hnext := TreeR.add_le_add ih.1 st.nonneg
      rw [add_zero] at hnext
      refine ⟨hnext,?_⟩
      have hh := ht _ (TreeN.le_trans hk (TreeN.le_add (s k) (j*p)))
      have hb := decrease ih.2 (safe hs h g hh hc ih.2) ih.1 hc1
      have hz := TreeR.add_le_add (TreeR.add_le_add (TreeR.le_refl
        (drift a (s k+j*p) (m+j*l))) st.small) (st.upper (s k+j*p))
      rw [add_add_add_comm _ e] at hz
      have hu := ltplus hb hd
      rw [neg_add_cancel] at hu
      exact TreeR.lt_of_le_of_lt hz hu
  apply st.escape k
  intro j
  rw [← TreeN.succ_add]
  have hc' := negative (TreeR.le_trans (TreeR.le_of_lt hp) (chain j).1)
  rw [neg_zero] at hc'
  exact TreeR.le_trans (TreeR.le_of_lt (margin_neg (chain j).2)) hc'

end CNNA.PaperECalibration
