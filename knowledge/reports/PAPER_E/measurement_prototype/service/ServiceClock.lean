import ServicePair
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion
namespace CNNA.PaperEService
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "Ready" => ffDRPPhaseReady
local notation "num" => (TreeR.natR : TreeN → F)
variable (p : N) (g : FFLateralSite)

open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
def heat (κ u : Quad) : TreeN → Quad
  | [] => u
  | _::d =>
      let v := heat κ u d
      qadd v (product (qadd (qconst 𝟙) (qneg v)) (fraction (product κ v)))

theorem heat_exact (k u : Quad) {v : H p} (h : Live p g v)
    (hu : eval u = lamp p g v) (d : TreeN) :
    eval (heat k u d) = lamp p g (orbit p g (eval k) v d) := by
    induction d with
    | nil => exact hu
    | cons h' d ih =>
        cases h'
        rw [heat,eval_add,product_eval,eval_add,eval_const,ofQ_one,eval_neg,
            fraction_eval,product_eval,ih,orbit,renew,contact_balance p g _ _
            (live_orbit p g (eval k) h d)]

def excess (y m : Quad) :=
    qadd y (qneg (product (qadd m (qconst 𝟙)) pricePair))

def permission (k l y m : Quad) : TreeN → Bool
  | [] => @decide _ (decideNonneg (qneg (excess y m)))
  | _::d =>
      @decide _ (decideGEOne (product k (heat k (fraction (product l (excess y m))) d)))

theorem permission_iff (k l y m : Quad) {xs : List (H p)} (hm : eval m = mass p g xs)
    (d : TreeN) :
    permission k l y m d = true ↔ Release p g (eval k) (eval l) (eval y) xs d := by
    have e : eval (excess y m) = eval y + -((mass p g xs+𝟙)*P) := by
        rw [excess,eval_add,eval_neg,product_eval,eval_add,eval_const,ofQ_one,hm,price_eval]
    cases d with
    | nil =>
        letI := decideNonneg (qneg (excess y m))
        rw [permission,decide_eq_true_iff,eval_neg,e,neg_add,neg_neg,add_comm,
            CNNA.PaperECalibration.legap]
        rfl
    | cons h d =>
        have a : Live p g (fresh p g P (eval l) (eval y) xs) :=
            live_contact p g _ _ (ready_live p g)
        have b : eval (fraction (product l (excess y m))) =
            lamp p g (fresh p g P (eval l) (eval y) xs) := by
            rw [fraction_eval,product_eval,e,fresh,fresh_lamp]
        letI := decideGEOne (product k (heat k (fraction (product l (excess y m))) d))
        rw [permission,decide_eq_true_iff,product_eval,heat_exact p g k _ a b]
        rfl

def probe (f : TreeN → Bool) : TreeN → Option TreeN
  | [] => if f o then some o else none
  | _::d =>
      match probe f d with
      | some r => some r
      | none => if f (s d) then some (s d) else none

theorem probe_sound (f : TreeN → Bool) (b : TreeN) :
    (∀ d, probe f b = some d → f d = true) ∧
    (f b = true → ∃ d, probe f b = some d) := by
    induction b with
    | nil =>
        change (∀ d, (if f o then some o else none) = some d → f d = true) ∧
            (f o = true → ∃ d, (if f o then some o else none) = some d)
        cases h : f o with
        | false => exact ⟨fun _ h => (by cases h),fun h => by cases h⟩
        | true => exact ⟨fun d e => by cases e; exact h,fun _ => ⟨o,rfl⟩⟩
    | cons i b ih =>
        cases i
        change (∀ d, probe f (s b) = some d → f d = true) ∧ (f (s b) = true → ∃ d, probe f (s b) = some d)
        rw [show s b = UnitChild.only :: b from rfl,probe]
        cases he : probe f b with
        | some d => exact ⟨fun _ e => by cases e; exact ih.1 d he,fun _ => ⟨d,rfl⟩⟩
        | none =>
            rw [show UnitChild.only :: b = s b from rfl]
            cases h : f (s b) with
            | false => exact ⟨fun _ e => (by cases e),fun e => by cases e⟩
            | true => exact ⟨fun _ e => by cases e; exact h,fun _ => ⟨s b,rfl⟩⟩

end CNNA.PaperEService
