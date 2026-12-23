import H11Wave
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

local notation "out" => CNNA.PaperEActivation.output

structure Reading where
    total : Quad
    full : TreeN
    rest : Quad

def release (K y : Quad) (v : Reading) : Quad :=
    fraction (product K (qadd y (qneg (product (qadd v.total (qconst 𝟙)) pricePair))))

def update (K y : Quad) (v : Reading) : Reading :=
    let x := release K y v
    letI := decideGEOne x
    if 𝟙 ≤ eval x then ⟨qadd x v.total,s v.full,v.rest⟩
    else ⟨qadd x v.total,v.full,qadd v.rest x⟩

def compute (K : Quad) (i : Bool) (n a : TreeN) : TreeN → Reading
  | [] => ⟨qconst 𝟘,o,qconst 𝟘⟩
  | _::t => update K (wave i n a (s t)) (compute K i n a t)

variable {p : N} {c : Site} {n a : TreeN} {W : H p → H p}
    {z : TreeZ} {i : Bool} (g : FFLateralSite)

theorem lamp_eq (K : F) (y : TreeN → F) (p : N) (t : TreeN) :
    lamp p g (out p g P K y t) =
       yield (K*(y (s t) + -((mass p g (walk p g P K y t)+𝟙)*P))) := by
    rw [CNNA.PaperEActivation.output,CNNA.PaperEActivation.fresh,fresh_lamp]

theorem lamp_bounded (K : F) (y : TreeN → F) (p : N) (t : TreeN) :
    lamp p g (out p g P K y t) ≤ 𝟙 := by
    rw [lamp_eq]
    exact yield_le_one _

theorem computed (hc : Captures p c q n W z i a) (K : Quad) (t : TreeN) :
    let b := compute K i n a t
    let y := received p c W n z i
    eval b.total = mass p g (walk p g P (eval K) y t) ∧
    Marking p g (eval K) y t b.full (eval b.rest) := by
    induction t with
    | nil =>
        change eval (qconst 𝟘) = 𝟘 ∧ Marking _ _ _ _ o o (eval (qconst 𝟘))
        rw [eval_const,ofQ_zero]
        exact ⟨rfl,.start⟩
    | cons h t ih =>
        cases h
        let b := compute K i n a t
        let y := received p c W n z i
        let x := release K (wave i n a (s t)) b
        have hx : eval x = lamp p g (out p g P (eval K) y t) := by
            rw [lamp_eq]
            unfold x release
            rw [fraction_eval,product_eval,eval_add,eval_neg,product_eval,
                eval_add,eval_const,ofQ_one,price_eval,received_eval hc]
            rw [show eval b.total = mass p g (walk p g P (eval K) y t) from ih.1]
        have bounded : eval x ≤ 𝟙 := by rw [hx]; exact lamp_bounded g _ _ _ _
        have hm : eval (qadd x b.total) = mass p g (walk p g P (eval K) y (s t)) := by
            rw [eval_add,hx,fresh_mass]
            exact congrArg (fun r : F => lamp p g (out p g P (eval K) y t) + r) ih.1
        let b' := update K (wave i n a (s t)) b
        change eval b'.total = mass p g (walk p g P (eval K) y (s t)) ∧
            Marking p g (eval K) y (s t) b'.full (eval b'.rest)
        letI := decideGEOne x
        by_cases h₁ : 𝟙 ≤ eval x
        · have e : b' = ⟨qadd x b.total,s b.full,b.rest⟩ := ite_eq_left h₁
          have he : lamp p g (out p g P (eval K) y t) = 𝟙 :=
              hx.symm.trans (TreeR.le_antisymm bounded h₁)
          rw [e]
          refine ⟨hm,?_⟩
          change Marking p g (eval K) y (s t) (s b.full) (eval b.rest)
          rw [← TreeN.add_one b.full]
          exact .complete ih.2 he
        · have e : b' = ⟨qadd x b.total,b.full,qadd b.rest x⟩ := ite_eq_right h₁
          have he := strict_low x bounded h₁
          rw [hx] at he
          rw [e]
          refine ⟨hm,?_⟩
          change Marking p g (eval K) y (s t) b.full (eval (qadd b.rest x))
          rw [eval_add,hx]
          exact .short ih.2 he

theorem captured_marking (hc : Captures p c q n W z i a) (K : Quad) (t : TreeN) :
    MarkedThrough p g (eval K) (received p c W n z i) t :=
    ⟨_,_,(computed g hc K t).2⟩

theorem real_marking (p : N) (K : F) (y : TreeN → F) (t : TreeN) :
    ¬¬ MarkedThrough p g K y t := by
    induction t with
    | nil => exact fun h => h ⟨_,_,.start⟩
    | cons j t ih =>
        cases j
        intro h
        apply ih
        rintro ⟨m,e,hm⟩
        have hu : 𝟙 ≤ lamp p g (out p g P K y t) :=
            TreeR.le_of_not_lt (fun hl => h ⟨_,_,.short hm hl⟩)
        exact h ⟨_,_,.complete hm (TreeR.le_antisymm (lamp_bounded g K y p t) hu)⟩

end CNNA.PaperEAlgorithm
