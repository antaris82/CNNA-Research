import Phase3_0198.GenesisDRPRecordLogic

open CSR CRing TreeR
namespace LocalStar.Rootless

set_option maxRecDepth 8192

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar

def ffXorOcc (s : Bool × Bool) : Prop :=
    FFDRPExactlyOne (s.1 = true) (s.2 = true)

def ffXorSwap (s : Bool × Bool) : Bool × Bool := (s.2,s.1)

def ffXorLeftPriority (s : Bool × Bool) : Bool × Bool := (s.1, !s.1 && s.2)
def ffXorRightPriority (s : Bool × Bool) : Bool × Bool := (s.1 && !s.2,s.2)

private theorem ff_xor_both_false {p q : Prop} (hp : p) (hq : q) : ¬ FFDRPExactlyOne p q := by
    intro hx
    cases hx with
    | inl h => exact h.2 hq
    | inr h => exact h.2 hp

theorem ff_xor_inflationary_translation (p q : Prop) (j k : Prop → Prop)
    (hj : p → j p) (hk : q → k q) (hp : p) (hq : q) : ¬ FFDRPExactlyOne (j p) (k q) :=
    ff_xor_both_false (hj hp) (hk hq)

theorem ff_xor_swap_fixed (select : Bool × Bool → Bool × Bool)
    (hs : ∀ s, select (ffXorSwap s) = ffXorSwap (select s)) :
    ¬ ffXorOcc (select (true,true)) := by
    have hh := hs (true,true)
    change select (true,true) = ffXorSwap (select (true,true)) at hh
    have he := congrArg Prod.fst hh
    change (select (true,true)).1 = (select (true,true)).2 at he
    unfold ffXorOcc
    rw [he]
    intro hx
    cases hx with
    | inl hi => exact hi.2 hi.1
    | inr hi => exact hi.2 hi.1

def ffXorSound (select : Bool × Bool → Bool × Bool) : Prop :=
    ∀ s, ((select s).1 = true → s.1 = true) ∧ ((select s).2 = true → s.2 = true)

def ffXorLive (select : Bool × Bool → Bool × Bool) : Prop :=
    ∀ s, s.1 = true ∨ s.2 = true → ffXorOcc (select s)

theorem ff_xor_left_priority_sound : ffXorSound ffXorLeftPriority := by
    rintro ⟨l,r⟩
    cases l <;> cases r <;> decide

theorem ff_xor_left_priority_live : ffXorLive ffXorLeftPriority := by
    rintro ⟨l,r⟩
    cases l <;> cases r <;> unfold ffXorOcc FFDRPExactlyOne <;> decide

theorem ff_xor_right_priority_sound : ffXorSound ffXorRightPriority := by
    rintro ⟨l,r⟩
    cases l <;> cases r <;> decide

theorem ff_xor_right_priority_live : ffXorLive ffXorRightPriority := by
    rintro ⟨l,r⟩
    cases l <;> cases r <;> unfold ffXorOcc FFDRPExactlyOne <;> decide

theorem ff_xor_lost_positive (select : Bool × Bool → Bool × Bool)
    (hl : ffXorLive select) :
    (select (true,true) = (true,false)) ∨ (select (true,true) = (false,true)) := by
    have h := hl (true,true) (Or.inl rfl)
    cases he : select (true,true) with
    | mk l r =>
      rw [he] at h
      cases l <;> cases r <;> first | exact Or.inl rfl | exact Or.inr rfl |
        exact False.elim ((by unfold ffXorOcc FFDRPExactlyOne; decide : ¬ ffXorOcc (_, _)) h)

def ffXorInfoLE (s t : Bool × Bool) : Prop :=
    (s.1 = true → t.1 = true) ∧ (s.2 = true → t.2 = true)

theorem ff_xor_no_monotone_completion (select : Bool × Bool → Bool × Bool)
    (hl : (select (true,false)).1 = true) (hr : (select (false,true)).2 = true)
    (hm : ∀ s t, ffXorInfoLE s t → ffXorInfoLE (select s) (select t)) :
    ¬ ffXorOcc (select (true,true)) := by
    have h1 : ffXorInfoLE (true,false) (true,true) := ⟨fun _ => rfl, fun _ => rfl⟩
    have h2 : ffXorInfoLE (false,true) (true,true) := ⟨fun _ => rfl, fun _ => rfl⟩
    exact ff_xor_both_false ((hm _ _ h1).1 hl) ((hm _ _ h2).2 hr)

def ffXorBitAmp (b : Bool) : F := if b then 𝟙 else 𝟘

def ffXorNativeE (p : N) (g : FFLateralSite) (n : TreeN) (l r lane : Bool) : F :=
    ffDRPRecordE p g TreeN.one (ffXorBitAmp l) (ffXorBitAmp r) n lane

theorem ff_xor_native_energy_bits (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (l r : Bool) :
    ffXorNativeE p g n l r false = ffDRPRecordGain g TreeN.one * ffXorBitAmp l ∧
      ffXorNativeE p g n l r true = ffDRPRecordGain g TreeN.one * ffXorBitAmp r := by
    have hf : TreeN.PathLE g.arity TreeN.one := by rw [h]; decide
    obtain ⟨hl,hr⟩ := ff_drp_source_calibrated_register_energy p g h TreeN.one hf
      (ffXorBitAmp l) (ffXorBitAmp r) n
    change ffXorNativeE p g n l r false = ffDRPRecordGain g TreeN.one*
      (ffXorBitAmp l * ffXorBitAmp l) at hl
    change ffXorNativeE p g n l r true = ffDRPRecordGain g TreeN.one*
      (ffXorBitAmp r * ffXorBitAmp r) at hr
    have hb (b : Bool) : ffXorBitAmp b * ffXorBitAmp b = ffXorBitAmp b := by
      cases b
      · exact zero_mul _
      · exact one_mul _
    rw [hb] at hl hr
    exact ⟨hl,hr⟩

theorem ff_xor_native_truth_table (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (l r : Bool) :
    (𝟘 < ffXorNativeE p g n l r false ↔ l = true) ∧
      (𝟘 < ffXorNativeE p g n l r true ↔ r = true) := by
    have ⟨hl,hr⟩ := ff_xor_native_energy_bits p g h n l r
    rw [hl,hr]
    have hg := ff_logic_gain_positive p g h
    have hh (b : Bool) : 𝟘 < ffDRPRecordGain g TreeN.one * ffXorBitAmp b ↔ b = true := by
      cases b
      · change 𝟘 < ffDRPRecordGain g TreeN.one * (𝟘 : F) ↔ false = true
        rw [mul_zero]
        exact ⟨fun h => False.elim (TreeR.lt_irrefl _ h), fun h => nomatch h⟩
      · change 𝟘 < ffDRPRecordGain g TreeN.one * (𝟙 : F) ↔ true = true
        rw [mul_one]
        exact ⟨fun _ => rfl, fun _ => hg⟩
    exact ⟨hh l,hh r⟩

theorem ff_xor_native_both_survive_translation (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (j k : Prop → Prop) (hj : ∀ a, a → j a) (hk : ∀ a, a → k a) :
    ¬ FFDRPExactlyOne (j (𝟘 < ffXorNativeE p g n true true false))
      (k (𝟘 < ffXorNativeE p g n true true true)) := by
    have ⟨hl,hr⟩ := ff_xor_native_truth_table p g h n true true
    exact ff_xor_inflationary_translation _ _ j k (hj _) (hk _) (hl.mpr rfl) (hr.mpr rfl)

theorem ff_xor_native_context_free_obstruction (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (l r : Bool → Bool)
    (hl : l true = true) (hr : r true = true)
    (correct : ∀ a b, (𝟘 < ffXorNativeE p g n a b false ∨ 𝟘 < ffXorNativeE p g n a b true) →
      ffXorOcc (l a, r b)) : False := by
    have h11 := (ff_xor_native_truth_table p g h n true true).1.mpr rfl
    have hh := correct true true (Or.inl h11)
    change FFDRPExactlyOne (l true = true) (r true = true) at hh
    exact ff_xor_both_false hl hr hh

theorem ff_xor_native_swap_obstruction (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (select : Bool × Bool → Bool × Bool)
    (hs : ∀ s, select (ffXorSwap s) = ffXorSwap (select s))
    (correct : ∀ a b, (𝟘 < ffXorNativeE p g n a b false ∨ 𝟘 < ffXorNativeE p g n a b true) →
      ffXorOcc (select (a,b))) : False := by
    have hl := (ff_xor_native_truth_table p g h n true true).1.mpr rfl
    exact ff_xor_swap_fixed select hs (correct true true (Or.inl hl))

theorem ff_xor_native_no_monotone_resolution (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (select : Bool × Bool → Bool × Bool)
    (hs : ffXorSound select)
    (hm : ∀ s t, ffXorInfoLE s t → ffXorInfoLE (select s) (select t))
    (correct : ∀ a b, (𝟘 < ffXorNativeE p g n a b false ∨ 𝟘 < ffXorNativeE p g n a b true) →
      ffXorOcc (select (a,b))) : False := by
    have hl := (ff_xor_native_truth_table p g h n true false).1.mpr rfl
    have hr := (ff_xor_native_truth_table p g h n false true).2.mpr rfl
    have h11 := (ff_xor_native_truth_table p g h n true true).1.mpr rfl
    have hl' : (select (true,false)).1 = true := by
      cases correct true false (Or.inl hl) with
      | inl he => exact he.1
      | inr he => exact nomatch (hs (true,false)).2 he.1
    have hr' : (select (false,true)).2 = true := by
      cases correct false true (Or.inr hr) with
      | inl he => exact nomatch (hs (false,true)).1 he.1
      | inr he => exact he.1
    exact ff_xor_no_monotone_completion select hl' hr' hm (correct true true (Or.inl h11))

theorem ff_xor_native_energy_monotone_obstruction (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (select : F → F → Bool × Bool)
    (hl : (select (ffXorNativeE p g n true false false) (ffXorNativeE p g n true false true)).1 = true)
    (hr : (select (ffXorNativeE p g n false true false) (ffXorNativeE p g n false true true)).2 = true)
    (hm : ∀ a b c d, a ≤ c → b ≤ d → ffXorInfoLE (select a b) (select c d)) :
    ¬ ffXorOcc (select (ffXorNativeE p g n true true false) (ffXorNativeE p g n true true true)) := by
    let J := ffDRPRecordGain g TreeN.one
    have hp : (𝟘 : F) ≤ J := TreeR.le_of_lt (ff_logic_gain_positive p g h)
    have h10 := ff_xor_native_energy_bits p g h n true false
    have h01 := ff_xor_native_energy_bits p g h n false true
    have h11 := ff_xor_native_energy_bits p g h n true true
    simp only [ffXorBitAmp,Bool.false_eq_true,ite_true,ite_false,mul_one,mul_zero] at h10 h01 h11
    rw [h10.1,h10.2] at hl
    rw [h01.1,h01.2] at hr
    rw [h11.1,h11.2]
    exact ff_xor_both_false ((hm J 𝟘 J J (TreeR.le_refl _) hp).1 hl)
      ((hm 𝟘 J J J hp (TreeR.le_refl _)).2 hr)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_xor_inflationary_translation
#print axioms LocalStar.Rootless.ff_xor_swap_fixed
#print axioms LocalStar.Rootless.ff_xor_left_priority_sound
#print axioms LocalStar.Rootless.ff_xor_left_priority_live
#print axioms LocalStar.Rootless.ff_xor_right_priority_sound
#print axioms LocalStar.Rootless.ff_xor_right_priority_live
#print axioms LocalStar.Rootless.ff_xor_lost_positive
#print axioms LocalStar.Rootless.ff_xor_native_truth_table
#print axioms LocalStar.Rootless.ff_xor_native_both_survive_translation
#print axioms LocalStar.Rootless.ff_xor_native_context_free_obstruction
#print axioms LocalStar.Rootless.ff_xor_native_swap_obstruction
#print axioms LocalStar.Rootless.ff_xor_no_monotone_completion
#print axioms LocalStar.Rootless.ff_xor_native_no_monotone_resolution
#print axioms LocalStar.Rootless.ff_xor_native_energy_bits
#print axioms LocalStar.Rootless.ff_xor_native_energy_monotone_obstruction
