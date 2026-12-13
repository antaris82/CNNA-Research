import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_PeriodArithmetic
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_ExceptionArithmetic
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_QuarterResponse

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem r250_exception_path_six (o : OmegaNode TreeN.zero) (x : Child (r248Arity TreeN.zero))
    (ρ : R248Word TreeN.zero) (hk : Word.depth (x::ρ) = TreeN.succ TreeN.one) (X : R174Vector o) :
    r250PathIter o TreeN.zero r250FourN (x::ρ) r247Six X = X := by
  apply r250_quarter_global_six o TreeN.zero r250FourN (TreeN.zero_le _) x ρ
  rw [hk]
  exact r250_quarter_exception_value

theorem r250_nonexception_no_period (o : OmegaNode TreeN.zero) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (x : Child (r248Arity b)) (ρ : R248Word b)
    (hne : ¬ (b = TreeN.zero ∧ d = r250FourN ∧ Word.depth (x::ρ) = TreeN.succ TreeN.one)) (n : TreeN) :
    ¬ (∀ X : R174Vector o, r250PathIter o b d (x::ρ) (TreeN.succ n) X = X) := by
  apply r250_path_no_period o b d hlt x ρ _ n
  intro hl
  exact hne (r250_quarter_parameters b d (Word.depth (x::ρ)) hlt (TreeN.zero_lt_succ _) hl)

theorem r250_finite_period_iff_exception (o : OmegaNode TreeN.zero) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) :
    (∃ n : TreeN, ∀ X : R174Vector o, r250PathIter o b d (x::ρ) (TreeN.succ n) X = X) ↔
      b = TreeN.zero ∧ d = r250FourN ∧ Word.depth (x::ρ) = TreeN.succ TreeN.one := by
  constructor
  · rintro ⟨n,hn⟩
    cases decEqK (r249Lambda b d (Word.depth (x::ρ))) r242QuarterQ with
    | isTrue hl => exact r250_quarter_parameters b d _ hlt (TreeN.zero_lt_succ _) hl
    | isFalse hl => exact False.elim (r250_path_no_period o b d hlt x ρ hl n hn)
  · intro he
    have hl := (r250_quarter_iff_parameters b d _ hlt (TreeN.zero_lt_succ _)).mpr he
    refine ⟨TreeN.succ (TreeN.succ r247Three),?_⟩
    exact r250_quarter_global_six o b d (TreeN.le_of_lt hlt) x ρ hl

end LocalStar.Rootless
