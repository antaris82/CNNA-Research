import H11Marks
import UniformSweep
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

local notation "Lt" => TreeN.PathLT
local notation "u" => TreeN.one
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne

def Quadratic (x : F) : Prop := ∃ k : Quad, x = eval k

theorem rational (r : QStar) : Quadratic (ofQ r) :=
    ⟨qconst r,(eval_const r).symm⟩

theorem unscale {K : F} (h : Quadratic (K*P)) : Quadratic K := by
    obtain ⟨k,hk⟩ := h
    refine ⟨product k (qconst (inv (qGain+qGain))),?_⟩
    rw [product_eval,eval_const,← hk]
    change K = K*P*unitK
    rw [mul_assoc,mul_comm P,unitK_valid.2,mul_one]

def Blank (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p)
    (K : F) (m : TreeN) (z : TreeZ) (a b n w : TreeN) :=
    ∃ k, L n k ∧ Lt k (n+w) ∧ ∀ l, L (station a (s k)) l → L (station b (s k)) l →
       Quiet p c g W K m z false a l k ∧ Quiet p c g W K m z true b l k

def EmptyBound (K : F) (w : TreeN) :=
    ∀ {p : N} {c : Site} (g : FFLateralSite) {m : TreeN} {W : H p → H p}
      {z : TreeZ} {a b n : TreeN},
      Captures p c q m W z false a → Captures p c q m W z true b →
      L u n → L (n+w) m → Blank p c g W K m z a b n w

variable {p : N} {c : Site} {W : H p → H p} {z : TreeZ} {m a b n w : TreeN} {K : F}

theorem extend_blank {g : FFLateralSite} (h : Blank p c g W K m z a b n w) :
    Blank p c g W K m z a b n (s w) := by
    obtain ⟨k,hk,hl,hh⟩ := h
    exact ⟨k,hk,TreeN.lt_of_lt_of_le hl (TreeN.add_le_add_left _ (TreeN.le_succ w)),hh⟩

theorem automatically_marked (g : FFLateralSite) (hq : Quadratic K) {i : Bool}
    (hc : Captures p c q m W z i a) (t : TreeN) :
    MarkedThrough p g K (received p c W m z i) t := by
    obtain ⟨k,hk⟩ := hq
    rw [hk]
    exact captured_marking g hc k t

theorem uniform_empty (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hq : Quadratic K) :
    ∃ w, EmptyBound K (s w) := by
    obtain ⟨B,h,δ,hu,hc⟩ := CNNA.PaperESweep.uniform_budget hg
    refine ⟨B*h,?_⟩
    intro p c g m W z a b n ha hb hn hm
    apply extend_blank
    exact finite_empty ha hb hk hg hn
        (TreeN.le_trans (TreeN.add_le_add_left n (TreeN.le_succ (B*h))) hm)
        (fun hh => hh (hc n _ hn)) hu
        (automatically_marked g hq ha _) (automatically_marked g hq hb _)

theorem real_empty (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) :
    ∃ w : TreeN, ∀ {p : N} {c : Site} (g : FFLateralSite)
      {m : TreeN} {W : H p → H p} {z : TreeZ} {a b n : TreeN},
      Captures p c q m W z false a → Captures p c q m W z true b →
      L u n → L (n+s w) m → ¬¬ Blank p c g W K m z a b n (s w) := by
    obtain ⟨B,h,δ,hu,hc⟩ := CNNA.PaperESweep.uniform_budget hg
    refine ⟨B*h,?_⟩
    intro p c g m W z a b n ha hb hn hm hf
    apply real_marking g p K (received p c W m z false) (station a (n+B*h))
    intro hl
    apply real_marking g p K (received p c W m z true) (station b (n+B*h))
    intro hr
    exact hf (extend_blank (finite_empty ha hb hk hg hn
        (TreeN.le_trans (TreeN.add_le_add_left n (TreeN.le_succ (B*h))) hm)
        (fun hh => hh (hc n _ hn)) hu hl hr))

theorem both_settings {T R : H p → H p} (hh : Native p c U U T R)
    (g : FFLateralSite) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hq : Quadratic (K*P)) :
    ∃ w : TreeN, ∀ m n x d : TreeN, L u n → L (n+s w) m →
        let r := x+d
        let V := recordStep p c T (Z r) (-Z r)
        Blank p c g V K m 𝟘 r r n (s w) ∧ Blank p c g V K m (-Z d) x (r+d) n (s w) := by
    obtain ⟨w,hw⟩ := uniform_empty hk hg (unscale hq)
    refine ⟨w,fun m n x d hn hm => ?_⟩
    obtain ⟨ha,hb,hc,hd⟩ := capture_switch hh q m x d
    exact ⟨hw g ha hb hn hm,hw g hc hd hn hm⟩

end CNNA.PaperEAlgorithm
