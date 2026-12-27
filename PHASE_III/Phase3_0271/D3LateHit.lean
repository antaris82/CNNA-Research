import Phase3_0271.D3Schedule
import Phase3_0267.ContactMargin

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit CNNA.PaperECompletion

namespace CNNA.PaperEWaiting.Schedule

local notation "F" => TreeR QStar
local notation "nr" => (TreeR.natR : TreeN → F)
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "T" => TreeN.PathLT
local notation "L" => TreeN.PathLE
local notation "child" => Child (r248Arity o)

def LateStart (k : TreeN) (v : F) : Prop :=
    ∃ i : Bool, eval (input i true k) < nr (book i false k).1 ∧
        v = eval (book i false k).2

theorem late_legal (c : child) : ∀ k v, LateStart k v → 𝟘 < v ∧ v ≤ 𝟙 := by
    rintro k v ⟨i,_,rfl⟩
    obtain ⟨h,h'⟩ := contact_interior c i false k
    exact ⟨h,TreeR.le_of_lt h'⟩

def NearEven (k j : TreeN) (ε : F) : Prop :=
    s k = j+j ∧ ∀ i : Bool, eval (input i false k) < nr j + ε ∧
        eval (input i true k) + ε ≤ eval (input i false k)

theorem even_transfer (c : child) {k j : TreeN} {ε : F} (near : NearEven k j ε) :
    ∃ v : F, LateStart k v ∧ v < ε := by
    have high : ∃ i : Bool, L j (book i false k).1 := by
        rcases TreeN.le_or_lt j (book false false k).1 with ha|ha
        · exact ⟨false,ha⟩
        rcases TreeN.le_or_lt j (book true false k).1 with hb|hb
        · exact ⟨true,hb⟩
        have htot : (book false false k).1 + (book true false k).1 = k :=
            total_after_zero c k
        have h' := TreeN.add_le_add_right (book true false k).1 (TreeN.succ_le_of_lt ha)
        rw [TreeN.succ_add,htot,near.1] at h'
        exact False.elim (TreeN.not_lt_of_le h' (TreeN.add_lt_add_left j hb))
    obtain ⟨i,hi⟩ := high
    have hj : nr j ≤ nr (book i false k).1 := (TreeR.natR_le_iff _ _).1 hi
    have huv := TreeR.lt_of_lt_of_le (near.2 i).1 (TreeR.add_le_add_right ε hj)
    have h := TreeR.add_lt_add_right (-ε) (TreeR.lt_of_le_of_lt (near.2 i).2 huv)
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at h
    have e : nr (book i false k).1 + eval (book i false k).2 = eval (input i false k) :=
        CNNA.PaperELimit.ledger i false k
    rw [← e] at huv
    have a := TreeR.add_lt_add_right (-nr (book i false k).1) huv
    rw [add_right_comm,add_neg_cancel,zero_add,add_right_comm,add_neg_cancel,zero_add] at a
    exact ⟨_,⟨i,h,rfl⟩,a⟩

def EvenReturns (B : F) (m : TreeN) : Prop :=
    ∀ q : TreeN, L m q → ∃ k : TreeN, T k (dyadic q) ∧
        ∃ j : TreeN, ∃ ε : F, NearEven k j ε ∧ amplifier B q * ε < 𝟙

theorem hits_of_even (c : child) {B : F} {m : TreeN} (hb : 𝟙 < B)
    (near : EvenReturns B m) : Hits LateStart B m := by
    intro q hq
    obtain ⟨k,hk,j,ε,hn,hs⟩ := near q hq
    obtain ⟨v,hv,he⟩ := even_transfer c hn
    exact ⟨k,hk,v,hv,TreeR.lt_trans (TreeR.mul_lt_mul_of_pos_left
        (amplifier_pos hb q) he) hs⟩

end CNNA.PaperEWaiting.Schedule
