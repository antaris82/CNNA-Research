import H11Algebra
import FiniteEmpty
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperETracking
open CNNA.PaperEBarrier CNNA.DotWindowCounting
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperELimit CNNA.PaperEEmpty
namespace CNNA.PaperEAlgorithm
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "q" => CNNA.PaperEPrototype.ideal

def pricePair := qconst (qGain + qGain)

theorem price_eval : eval pricePair = P := by
    rw [pricePair,eval_const,ofQ_add,price,site_gain.1]

def base (i : Bool) (k : TreeN) := product pricePair (weightPrefix (feed i) k)
def pulse (i : Bool) (k : TreeN) := product pricePair (CNNA.PaperELimit.input i true k)

def source (i : Bool) : TreeN → TreeN → TreeN → Quad
  | [],k,_ => base i k
  | _::_,k,[] => base i k
  | _::_,k,[_] => base i k
  | _::_,k,[_,_] => base i k
  | _::_,k,[_,_,_] => pulse i k
  | _::n,k,_::_::_::_::t => source i n (s k) t

def wave (i : Bool) (n : TreeN) : TreeN → TreeN → Quad
  | [],t => source i n o t
  | _::_,[] => qconst 𝟘
  | _::a,_::t => wave i n a t

theorem base_eval (i : Bool) (k : TreeN) : eval (base i k) = P * acc i q k := by
    rw [base,product_eval,price_eval,ideal_history]

theorem pulse_eval (i : Bool) (k : TreeN) : eval (pulse i k) = P * earlyInput q i k := by
    rw [pulse,product_eval,price_eval,← crossing_input]
    rfl

theorem source_eval (p : N) (i : Bool) (n k t : TreeN) :
    eval (source i n k t) = stock p q (k+n) (tick k+t) i := by
    induction n generalizing k t with
    | nil =>
        change eval (base i k) = stock p q (k+o) (tick k+t) i
        rw [TreeN.add_zero,final_stock,settled p q (TreeN.le_refl k),base_eval]
        rfl
    | cons h n ih =>
        cases h
        have hk : L (s k) (k+s n) := by
            rw [TreeN.add_succ]
            exact TreeN.PathLE.succ_le _ _ (TreeN.le_add k n)
        obtain ⟨h₁,h₂,h₃,_⟩ := substeps p q hk i
        dsimp only at h₁ h₂ h₃
        have h₀ : stock p q (k+s n) (tick k) i = eval (base i k) := by
            rw [settled p q (TreeN.le_add k (s n)),base_eval]
            rfl
        rcases t with _|⟨d₀,_|⟨d₁,_|⟨d₂,_|⟨d₃,t⟩⟩⟩⟩
        · change eval (base i k) = stock p q (k+s n) (tick k+o) i
          rw [TreeN.add_zero,h₀]
        · cases d₀
          change eval (base i k) = stock p q (k+s n) (tick k+s o) i
          rw [TreeN.add_succ (tick k),TreeN.add_zero,h₁,h₀]
        · cases d₀
          cases d₁
          change eval (base i k) = stock p q (k+s n) (tick k+s (s o)) i
          rw [TreeN.add_succ (tick k),TreeN.add_succ (tick k),TreeN.add_zero,h₂,h₀]
        · cases d₀
          cases d₁
          cases d₂
          change eval (pulse i k) = stock p q (k+s n) (tick k+s (s (s o))) i
          rw [TreeN.add_succ (tick k),TreeN.add_succ (tick k),TreeN.add_succ (tick k),TreeN.add_zero,h₃,pulse_eval]
          rfl
        · cases d₀
          cases d₁
          cases d₂
          cases d₃
          change eval (source i n (s k) t) = stock p q (k+s n) (tick k+s (s (s (s t)))) i
          rw [ih,tick_step]
          simp only [TreeN.add_succ,TreeN.succ_add]

theorem wave_delay (i : Bool) (n a t : TreeN) :
    wave i n a (t+a) = source i n o t := by
    induction a with
    | nil =>
        change wave i n o (t+o) = _
        rw [TreeN.add_zero]
        rfl
    | cons h a ih =>
        cases h
        change wave i n (s a) (t+s a) = _
        rw [TreeN.add_succ]
        exact ih

theorem wave_before (i : Bool) (n a t : TreeN) (ht : TreeN.PathLT t a) :
    wave i n a t = qconst 𝟘 := by
    induction a generalizing t with
    | nil => exact False.elim (TreeN.not_lt_zero t ht)
    | cons h a ih =>
        cases h
        cases t with
        | nil => rfl
        | cons d t =>
            cases d
            exact ih t (TreeN.lt_of_succ_le (TreeN.le_of_lt_succ ht))

theorem received_eval {p : N} {c : Site} {n a : TreeN} {W : H p → H p}
    {z : TreeZ} {i : Bool} (hc : Captures p c q n W z i a) (t : TreeN) :
    eval (wave i n a t) = received p c W n z i t := by
    rw [received,CNNA.PaperEActivation.drive,current_bank hc]
    rcases TreeN.le_or_lt a t with h|h
    · obtain ⟨r,hr⟩ := TreeN.exists_of_le h
      rw [hr,TreeN.add_comm a,wave_delay,source_eval p,CNNA.PaperETrain.delay,
          TreeN.zero_add,show tick o = o from rfl,TreeN.zero_add]
    · rw [wave_before i n a t h,eval_const,ofQ_zero,
          before_input p q n i a t (TreeN.le_of_lt h)]

end CNNA.PaperEAlgorithm
