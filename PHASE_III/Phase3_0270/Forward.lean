import Phase3_0270.Drift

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


def phaseLine (a : F) (n : TreeN) := num n*(a*H)
def line (a c : F) (n : TreeN) := phaseLine a n + c*margin n

theorem reflected {a b : F} (hs : a+b = 𝟙+𝟙) (n : TreeN) :
    line a b n + b*acc true ideal n = num n := by
  rw [line,linear_form,reverse_margin,mul_neg,add_add_add_comm,add_neg_cancel,add_zero,
    phaseLine,← left_distrib,← right_distrib,hs,right_distrib,one_mul,c109_half_double,mul_one]

theorem direct (a : F) (n : TreeN) : line a a n = a*acc false ideal n :=
  (linear_form _ _ _).symm

theorem tail_recover {A B : TreeN → TreeN} {N k : TreeN} (ht : Tail A B N) (hk : L N k)
    (hg : s (A k+B k) = k) (n : TreeN) (hn : L N n) : s (A n+B n) = n := by
  obtain ⟨m,hm⟩ := TreeN.exists_of_le hk
  obtain ⟨l,hl⟩ := TreeN.exists_of_le hn
  rw [hm,tail_plus ht,← TreeN.succ_add] at hg
  rw [hl,tail_plus ht,← TreeN.succ_add,TreeN.add_right_cancel hg]

private theorem lt_not {m n} (h : ¬ L m n) : TreeN.PathLT n m :=
  (TreeN.le_or_lt m n).resolve_left h

theorem pin {A B : TreeN → TreeN} {a b : F} {n m : TreeN}
    (hs : a+b = 𝟙+𝟙) (h : Meter false a A) (g : Meter true b B)
    (f : ∀ c, c=a ∨ c=b → num m < line a c n ∧ line a c n < num (s m)) :
    s (A n+B n) = n := by
  have ha := f a (Or.inl rfl)
  rw [direct,successor] at ha
  have he : A n = m := by
    apply TreeN.le_antisymm
    · exact TreeN.le_of_lt_succ (lt_not (fun hc =>
        TreeR.not_lt_of_le (TreeR.le_trans (cast_le hc) (h n).1) (by rw [successor]; exact ha.2)))
    · apply TreeN.le_of_lt_succ
      apply lt_not
      intro hc
      have hh := cast_le hc
      rw [successor] at hh
      exact TreeR.not_lt_of_le hh (TreeR.lt_trans ha.1 (h n).2)
  have hb := f b (Or.inr rfl)
  rw [he]
  apply TreeN.le_antisymm
  · apply TreeN.succ_le_of_lt
    apply lt_not
    intro hc
    have hu := cast_le hc
    rw [TreeR.natR_add,← reflected hs] at hu
    exact TreeR.not_lt_of_le hu (pluslt hb.1 (g n).1)
  · apply TreeN.le_of_lt_succ
    apply lt_not
    intro hc
    have hu := cast_le hc
    rw [successor,successor,TreeR.natR_add,add_right_comm (num m),add_assoc,← successor,
      ← reflected hs n] at hu
    exact TreeR.not_lt_of_le hu (pluslt hb.2 (TreeR.le_of_lt (g n).2))

theorem inside {A B : TreeN → TreeN} {a b : F} {n : TreeN}
    (hs : a+b = 𝟙+𝟙) (h : Meter false a A) (g : Meter true b B)
    (ht : s (A n+B n) = n) (c : F) (hc : c=a ∨ c=b) :
    num (A n) ≤ line a c n ∧ line a c n ≤ num (A n)+𝟙 := by
  rcases hc with rfl|rfl
  · rw [direct]
    exact ⟨(h n).1,TreeR.le_of_lt (h n).2⟩
  have hh := reflected hs n
  have hv := congrArg (fun k : TreeN => num k) ht
  rw [successor,TreeR.natR_add] at hv
  rw [← hv] at hh
  have l := TreeR.add_le_add_left (line a c n) (TreeR.le_of_lt (g n).2)
  have r := TreeR.add_le_add_left (line a c n) (g n).1
  rw [hh,add_assoc] at l
  rw [hh,add_right_comm (num (A n))] at r
  have cancel {x y t : F} (hle : x+t ≤ y+t) : x ≤ y := by
    have ht' := TreeR.add_le_add_right (-t) hle
    rwa [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at ht'
  exact ⟨cancel l,cancel r⟩

theorem drift_add (a : F) (n m p j : TreeN) :
    drift a (n+p) (m+j) = drift a n m + drift a p j := by
  rw [drift,drift,drift,TreeR.natR_add,TreeR.natR_add,right_distrib,neg_add,add_add_add_comm]

theorem margin_neg {x y : F} (h : x+y < 𝟘) : y < -x := by
  have g := TreeR.add_lt_add_right (-x) h
  rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at g

theorem safe {A B : TreeN → TreeN} {a b c : F} {n m : TreeN}
    (hs : a+b = 𝟙+𝟙) (h : Meter false a A) (g : Meter true b B)
    (ht : s (A n+B n) = n) (hc : c=a ∨ c=b)
    (hy : drift a n m + margin n < 𝟘) :
    drift a n m + c*margin n ≤ 𝟘 := by
  have hx : TreeN.PathLT (A n) m := by
    apply lt_not
    intro hn
    have f (v : F) (hv : v=a ∨ v=b) : 𝟘 ≤ drift a n m + v*margin n := by
      have t := legap.mpr (TreeR.le_trans (cast_le hn) (inside hs h g ht v hv).1)
      rw [line,add_right_comm] at t
      exact t
    have t := TreeR.add_le_add (f a (Or.inl rfl)) (f b (Or.inr rfl))
    rw [zero_add,add_add_add_comm,← right_distrib,hs,right_distrib,one_mul,add_add_add_comm] at t
    have hh := pluslt hy (TreeR.le_of_lt hy)
    rw [zero_add] at hh
    exact TreeR.not_lt_of_le t hh
  have hh := (inside hs h g ht c hc).2
  rw [← successor] at hh
  have hu := TreeR.le_trans hh (cast_le (TreeN.succ_le_of_lt hx))
  rw [drift,add_right_comm]
  apply suble.mpr
  rw [zero_add]
  exact hu

end CNNA.PaperECalibration
