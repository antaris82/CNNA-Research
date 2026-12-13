import Phase3_0154.FirstRecordStations
import Phase3_0154.FirstRecordNumeric
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "S" => omegaHaarCompletion_scale

def ffFirstWeight (p o : N) (b : Bool) (ts : List (Bool × CNNAExterior.Letter))
    (a c : TreeR QStar) : TreeR QStar := E p (ffFirstProbe p o b ts a c)

theorem ff_first_target_unit (p o : N) (b : Bool) :
    E p (ffFirstTarget p o b) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self,ffFirstTarget,r252_rebase_pair]
    exact r249_eval_unit _ _ _ _

theorem ff_first_weight_formula (p o : N) (b : Bool) (ts : List (Bool × CNNAExterior.Letter))
    (a c : TreeR QStar) :
    ffFirstWeight p o b ts a c =
      (if b then c else a) * ((if b then c else a) *
        (TreeR.ofQ (ffFirstReadQ (ffFirstState (ffLaneLetters b ts))) *
         TreeR.ofQ (ffFirstReadQ (ffFirstState (ffLaneLetters b ts))))) := by
    rw [ffFirstWeight,ff_first_probe_formula,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right]
    cases h : ffForeignParity b ts
    · simp only [ffSigned,Bool.false_eq_true,ite_false]
      rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_self,ff_first_target_unit,mul_one]
    · simp only [ffSigned,ite_true]
      rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg,
          omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_self,ff_first_target_unit,mul_one]

theorem ff_first_paired_equal (p o : N) (start : Bool) (gs : List CNNAExterior.Letter)
    (a : TreeR QStar) :
    ffFirstWeight p o false (ffFirstPaired start gs) a a =
      ffFirstWeight p o true (ffFirstPaired start gs) a a := by
    rw [ff_first_weight_formula,ff_first_weight_formula,ff_first_paired_letters,ff_first_paired_letters]
    rfl

theorem ff_first_dark_pairs (p o : N) (start b : Bool) (n : Child (TreeN.succ (TreeN.two * TreeN.two))) (a c : TreeR QStar) :
    ffFirstWeight p o b (ffFirstPaired start (WordPre.takeT n.idx CNNAExterior.word)) a c = 𝟘 := by
    rw [ff_first_weight_formula,ff_first_paired_letters,ff_first_read_prefix_small,TreeR.ofQ_zero,
        mul_zero,mul_zero,mul_zero]

def ffFirstOdd (start : Bool) (n : TreeN) : List (Bool × CNNAExterior.Letter) :=
    ffFirstPaired start (WordPre.takeT n CNNAExterior.word) ++
      (if TreeN.PathLT n (LocalStar.countL CNNAExterior.word) then
        (WordPre.takeT TreeN.one (WordPre.takeT (TreeN.succ n) CNNAExterior.word).reverse).map (fun g => (start,g))
       else [])

theorem ff_first_odd_small_letters (start b : Bool) (n : Child (TreeN.two * TreeN.two)) :
    ffLaneLetters b (ffFirstOdd start n.idx) =
      WordPre.takeT (n.idx + if b = start then TreeN.one else TreeN.zero) CNNAExterior.word := by
    have h := ff_first_cases_3 n.idx (TreeN.le_of_lt_succ n.lt)
    rcases h with h | h | h | h <;> rw [h] <;> cases b <;> cases start <;> rfl

theorem ff_first_dark_odd (p o : N) (start b : Bool) (n : Child (TreeN.two * TreeN.two)) (a c : TreeR QStar) :
    ffFirstWeight p o b (ffFirstOdd start n.idx) a c = 𝟘 := by
    let m : Child (TreeN.succ (TreeN.two * TreeN.two)) := ⟨n.idx + if b = start then TreeN.one else TreeN.zero, by
        by_cases h : b = start
        · simp only [h,ite_true,TreeN.add_one]
          exact TreeN.lt_of_le_of_lt (TreeN.succ_le_of_lt n.lt) (TreeN.lt_succ_self _)
        · simp only [h,ite_false,TreeN.add_zero]
          exact TreeN.lt_trans n.lt (TreeN.lt_succ_self _)⟩
    rw [ff_first_weight_formula,ff_first_odd_small_letters]
    change _ * (_ * (TreeR.ofQ (ffFirstReadQ (ffFirstState (WordPre.takeT m.idx CNNAExterior.word))) * _)) = _
    rw [ff_first_read_prefix_small m,TreeR.ofQ_zero,mul_zero,mul_zero,mul_zero]

theorem ff_first_lengths (o : N) (start : Bool) :
    LocalStar.countL (ffTagCuts o (ffFirstOdd start (TreeN.two * TreeN.two))) = (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two))) ∧
    LocalStar.countL (ffTagCuts o (ffFirstPaired start (WordPre.takeT (TreeN.succ (TreeN.two * TreeN.two)) CNNAExterior.word))) = (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two))) := by
    cases start <;> exact ⟨rfl,rfl⟩

abbrev ffFirstAmplitude : TreeR QStar := TreeR.ofQ (-inv ffFirst18)

theorem ff_first_ninth (p o : N) (start : Bool) :
    ffFirstWeight p o start (ffFirstOdd start (TreeN.two * TreeN.two)) 𝟙 𝟙 = ffFirstAmplitude*ffFirstAmplitude ∧
    ffFirstWeight p o (!start) (ffFirstOdd start (TreeN.two * TreeN.two)) 𝟙 𝟙 = 𝟘 := by
    have h₁ : ffLaneLetters start (ffFirstOdd start (TreeN.two * TreeN.two)) = WordPre.takeT (TreeN.succ (TreeN.two * TreeN.two)) CNNAExterior.word := by
        cases start <;> rfl
    have h₂ : ffLaneLetters (!start) (ffFirstOdd start (TreeN.two * TreeN.two)) = WordPre.takeT (TreeN.two * TreeN.two) CNNAExterior.word := by
        cases start <;> rfl
    constructor
    · rw [ff_first_weight_formula,h₁,ff_first_read_prefix_five,ite_self,one_mul,one_mul]
    · rw [ff_first_weight_formula,h₂,ff_first_read_prefix_small (⟨(TreeN.two * TreeN.two),by decide +kernel⟩ : Child (TreeN.succ (TreeN.two * TreeN.two))),
          ite_self,TreeR.ofQ_zero,mul_zero,mul_zero,mul_zero]

theorem ff_first_tenth (p o : N) (start b : Bool) :
    ffFirstWeight p o b (ffFirstPaired start (WordPre.takeT (TreeN.succ (TreeN.two * TreeN.two)) CNNAExterior.word)) 𝟙 𝟙 =
      ffFirstAmplitude*ffFirstAmplitude := by
    rw [ff_first_weight_formula,ff_first_paired_letters,ff_first_read_prefix_five,
        ite_self,one_mul,one_mul]

theorem ff_first_full (p o : N) (start b : Bool) :
    ffFirstWeight p o b (ffFirstPaired start CNNAExterior.word) 𝟙 𝟙 = 𝟙 := by
    rw [ff_first_weight_formula,ff_first_paired_letters,ff_first_read_full,
        ite_self,one_mul,one_mul,TreeR.ofQ_neg,TreeR.ofQ_one,neg_mul,one_mul,neg_neg]

theorem ff_first_amplitude_ne_zero : ffFirstAmplitude ≠ 𝟘 := by
    have hq : ffFirst18 ≠ 𝟘 := by
        intro h
        have hk : @decide (ffFirst18 = (𝟘 : QStar)) (decEqK _ _) = false := rfl
        have hh := @decide_eq_true (ffFirst18 = (𝟘 : QStar)) (decEqK _ _) h
        rw [hk] at hh
        cases hh
    intro h
    have he := TreeR.ofQ_injective (h.trans TreeR.ofQ_zero.symm)
    have h₁ := congrArg (fun q : QStar => -q) he
    rw [neg_neg,neg_zero] at h₁
    exact TOField.inv_ne_zero hq h₁

theorem ff_first_weight_ne_zero : ffFirstAmplitude*ffFirstAmplitude ≠ 𝟘 :=
    mul_ne_zero' ff_first_amplitude_ne_zero ff_first_amplitude_ne_zero

theorem ff_first_exchange_obstruction (p : N) (l r : OmegaHaarAnchorIndex)
    (J U : H p → H p) (x : H p)
    (hJ : ∀ y, E p (J y) = E p y)
    (hread : ∀ y, omegaHaarCompletion_reminimize p r (J y) =
      J (omegaHaarCompletion_reminimize p l y))
    (hcomm : ∀ y, J (U y) = U (J y)) (hx : J x = x) :
    E p (omegaHaarCompletion_reminimize p r (U x)) =
      E p (omegaHaarCompletion_reminimize p l (U x)) := by
    have hu : J (U x) = U x := by rw [hcomm,hx]
    calc
      _ = E p (omegaHaarCompletion_reminimize p r (J (U x))) :=
        congrArg (fun y => E p (omegaHaarCompletion_reminimize p r y)) hu.symm
      _ = _ := by rw [hread,hJ]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_first_target_unit
#print axioms LocalStar.Rootless.ff_first_weight_formula
#print axioms LocalStar.Rootless.ff_first_paired_equal
#print axioms LocalStar.Rootless.ff_first_dark_pairs
#print axioms LocalStar.Rootless.ff_first_odd_small_letters
#print axioms LocalStar.Rootless.ff_first_dark_odd
#print axioms LocalStar.Rootless.ff_first_lengths
#print axioms LocalStar.Rootless.ff_first_ninth
#print axioms LocalStar.Rootless.ff_first_tenth
#print axioms LocalStar.Rootless.ff_first_full
#print axioms LocalStar.Rootless.ff_first_amplitude_ne_zero
#print axioms LocalStar.Rootless.ff_first_weight_ne_zero

#print axioms LocalStar.Rootless.ff_first_exchange_obstruction
