import Phase3_0154.FirstRecordLocal
import Phase3_0154.ExteriorFixedSibling

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "nineZ" => (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))
local notation "nineQ" => ((TreeQ.ofZ nineZ) : QStar)
local notation "kQ" => r248CEnergy TreeN.zero TreeN.two
local notation "twoQ" => ((𝟙+𝟙) : QStar)
local notation "sixQ" => ((twoQ+𝟙)*twoQ)
local notation "zQ" => (TreeQ.ofZ : TreeZ → QStar)
local notation "fourN" => (TreeN.two * TreeN.two)
local notation "fiveN" => (TreeN.succ (TreeN.two * TreeN.two))

private theorem ff_first_le_zero (m : TreeN) (h : TreeN.PathLE m TreeN.zero) : m = TreeN.zero := by
    cases h
    rfl

private theorem ff_first_le_succ (m k : TreeN) (h : TreeN.PathLE m (TreeN.succ k)) :
    m = TreeN.zero ∨ ∃ j, m = TreeN.succ j ∧ TreeN.PathLE j k := by
    cases h with
    | zero_le _ => exact Or.inl rfl
    | succ_le c d h' =>
        cases c
        exact Or.inr ⟨_,rfl,h'⟩

theorem ff_first_cases_3 (m : TreeN) (h : TreeN.PathLE m (TreeN.succ TreeN.two)) :
    m = TreeN.zero ∨ m = TreeN.one ∨ m = TreeN.two ∨ m = (TreeN.succ TreeN.two) := by

    rcases ff_first_le_succ m TreeN.two h with hz | ⟨m0,he0,hb0⟩
    · rw [hz]
      exact Or.inl rfl
    · rcases ff_first_le_succ m0 TreeN.one hb0 with hz | ⟨m1,he1,hb1⟩
      · rw [he0, hz]
        exact Or.inr (Or.inl rfl)
      · rcases ff_first_le_succ m1 TreeN.zero hb1 with hz | ⟨m2,he2,hb2⟩
        · rw [he0, he1, hz]
          exact Or.inr (Or.inr (Or.inl rfl))
        · have hz := ff_first_le_zero m2 hb2
          rw [he0, he1, he2,hz]
          exact Or.inr (Or.inr (Or.inr rfl))

theorem ff_first_cases_4 (m : TreeN) (h : TreeN.PathLE m (TreeN.two * TreeN.two)) :
    m = TreeN.zero ∨ m = TreeN.one ∨ m = TreeN.two ∨ m = (TreeN.succ TreeN.two) ∨ m = (TreeN.two * TreeN.two) := by

    rcases ff_first_le_succ m (TreeN.succ TreeN.two) h with hz | ⟨m0,he0,hb0⟩
    · rw [hz]
      exact Or.inl rfl
    · rcases ff_first_le_succ m0 TreeN.two hb0 with hz | ⟨m1,he1,hb1⟩
      · rw [he0, hz]
        exact Or.inr (Or.inl rfl)
      · rcases ff_first_le_succ m1 TreeN.one hb1 with hz | ⟨m2,he2,hb2⟩
        · rw [he0, he1, hz]
          exact Or.inr (Or.inr (Or.inl rfl))
        · rcases ff_first_le_succ m2 TreeN.zero hb2 with hz | ⟨m3,he3,hb3⟩
          · rw [he0, he1, he2, hz]
            exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · have hz := ff_first_le_zero m3 hb3
            rw [he0, he1, he2, he3,hz]
            exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem ff_first_read_scaled (n : TreeN) :
    nineQ * ffFirstReadQ (ffFirstState (WordPre.takeT n CNNAExterior.word)) =
      zQ (ffSiblingState n).2.2.1 + zQ (ffSiblingState n).2.2.2.2 * kQ := by
    have h := ff_sibling_scaled_prefix n
    have hc := congrArg (fun s : P3exQ => s.2.2.1) h
    have hv := congrArg (fun s : P3exQ => s.2.2.2.2) h
    change nineQ * (ffFirstState (WordPre.takeT n CNNAExterior.word)).2.2.1 = _ at hc
    change nineQ * (ffFirstState (WordPre.takeT n CNNAExterior.word)).2.2.2.2 = _ at hv
    unfold ffFirstReadQ
    rw [left_distrib,← mul_assoc nineQ,hc,hv] <;> rfl

theorem ff_first_read_prefix_small (n : Child fiveN) :
    ffFirstReadQ (ffFirstState (WordPre.takeT n.idx CNNAExterior.word)) = 𝟘 := by
    have h := ff_first_cases_4 n.idx (TreeN.le_of_lt_succ n.lt)
    have hz : (ffSiblingState n.idx).2.2.1 = 𝟘 ∧ (ffSiblingState n.idx).2.2.2.2 = 𝟘 := by
        rcases h with h | h | h | h | h <;> rw [h] <;> exact ⟨rfl,rfl⟩
    apply eq_zero_of_mul_eq_zero_left ff_nine_ne_zero
    rw [ff_first_read_scaled,hz.1,hz.2]
    change 𝟘 + 𝟘*kQ = 𝟘
    rw [zero_mul,zero_add]

theorem ff_first_fifth_binary_target_zero :
    (ffFirstState (WordPre.takeT fiveN CNNAExterior.word)).2.2.1 = 𝟘 := by
    have h := congrArg (fun s : P3exQ => s.2.2.1) (ff_sibling_scaled_prefix fiveN)
    change nineQ * (ffFirstState (WordPre.takeT fiveN CNNAExterior.word)).2.2.1 = 𝟘 at h
    exact eq_zero_of_mul_eq_zero_left ff_nine_ne_zero h

theorem ff_first_read_prefix_five :
    ffFirstReadQ (ffFirstState (WordPre.takeT fiveN CNNAExterior.word)) = -inv ffFirst18 := by
    have hk : kQ = inv sixQ := by rw [p3ex_quaternary_profile_energy,← ff_six_nat]
    have hd : ffFirst18 = ((TreeQ.ofZ (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two))))) : QStar)) := by exact of_decide_eq_true (inst := decEqK _ _) rfl
    have hn : ffFirst18 ≠ 𝟘 := by
        rw [hd]
        intro h
        exact (show (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two))))) ≠ (𝟘 : TreeZ) from by decide +kernel)
          (TreeQ.ofZ_injective (show zQ (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two))))) = zQ (𝟘 : TreeZ) from h))
    have hs : nineQ * ffFirstReadQ (ffFirstState (WordPre.takeT fiveN CNNAExterior.word)) = -(TreeQ.ofZ (TreeZ.ofN (TreeN.succ TreeN.two)) : QStar)*kQ := by
        rw [ff_first_read_scaled]
        change 𝟘 + (TreeQ.ofZ (-(TreeZ.ofN (TreeN.succ TreeN.two))) : QStar)*kQ = _
        rw [zero_add,ff_ofZ_neg]
    apply mul_left_cancel' ff_nine_ne_zero
    apply mul_left_cancel' ffSix_ne_zero
    calc
      sixQ * (nineQ * ffFirstReadQ (ffFirstState (WordPre.takeT fiveN CNNAExterior.word))) = -(TreeQ.ofZ (TreeZ.ofN (TreeN.succ TreeN.two)) : QStar) := by
        rw [hs,mul_left_comm sixQ,ff_six_k,mul_one]
      _ = sixQ * (nineQ * (-inv ffFirst18)) := by
        have hprod : sixQ*nineQ = (TreeQ.ofZ (TreeZ.ofN (TreeN.succ TreeN.two)) : QStar)*ffFirst18 := by exact of_decide_eq_true (inst := decEqK _ _) rfl
        rw [← mul_assoc,hprod,mul_neg,mul_assoc,mul_inv_cancel' hn,mul_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_first_cases_3
#print axioms LocalStar.Rootless.ff_first_cases_4
#print axioms LocalStar.Rootless.ff_first_read_scaled
#print axioms LocalStar.Rootless.ff_first_read_prefix_small
#print axioms LocalStar.Rootless.ff_first_fifth_binary_target_zero
#print axioms LocalStar.Rootless.ff_first_read_prefix_five
