import Phase3_0271.TrainBridge
import Phase3_0270.Calibration

/-!
Physical register cuts at all four contact stages, in the unscaled
protected energy. This layer makes no count or threshold assumption.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
namespace CNNA.PaperETrain

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "g" => apparatus
local notation "G" => ffDRPRecordGain g u
local notation "L" => TreeN.PathLE
local notation "len" => MemoryOrigin.length
local notation "E" => omegaHaarCompletion_energy
local notation "Proj" => omegaHaarCompletion_reminimize
local notation "num" => (TreeR.natR : TreeN → F)
open TrainLedger

variable (p : N) (q : C)

def stock (n t : TreeN) (i : Bool) :=
  E p (Proj p (ffDRPRegisterCut g i) (state p q n t))

theorem price_token (k j : TreeN) (i : Bool) :
    price (token p q k j) i = omegaRealTwo *
      square (fresh p g u (turn q k).1 (-(turn q k).2) i j) := by
  rw [price,signed,mul_comm]
  rfl

theorem prices (k : TreeN) (i : Bool) :
    let a := fun j => price (token p q k j) i
    let d := (G+G)*deposit i (turn q k)
    a o = 𝟘 ∧ a u = 𝟘 ∧ a two = ofQ earlyQ*d ∧ a (s two) = ofQ lateQ*d := by
  have he := write_split p (turn q k).1 (-(turn q k).2) i
  dsimp only at he ⊢
  rw [hardware p q k o i] at he
  have z : price (𝟘,𝟘) i = 𝟘 := by
    have hz : MemoryTrain.channel (𝟘,𝟘) i = 𝟘 := by cases i <;> rfl
    rw [price,hz,zero_mul,zero_mul]
  rw [(silent p q k).1,(silent p q k).2,z,price_token,price_token]
  exact ⟨rfl,rfl,he⟩

theorem prefix_stock {n : TreeN} {xs ys : List C} (h : program p q n = xs ++ ys) (i : Bool) :
    stock p q n (len xs) i = ledger i xs.reverse := by
  rw [stock,state,h,AutonomousWrites.prefix_cut p g u rfl (TreeN.zero_le u),ledger_exact p g rfl]

theorem allocation (k : TreeN) (i : Bool) :
    ledger i (program p q k).reverse = (G+G)*acc i q k := by
  induction k with
  | nil => exact (mul_zero _).symm
  | cons d k ih =>
    cases d
    obtain ⟨a,b,c,e⟩ := prices p q k i
    dsimp only at a b c e
    change ledger i (program p q (s k)).reverse =
      (G+G)*(acc i q k + deposit i (turn q k))
    rw [snoc,List.reverse_append]
    change ledger i (token p q k (s two) :: token p q k two :: token p q k u ::
      token p q k o :: (program p q k).reverse) = _
    rw [ledger,ledger,ledger,ledger,a,b,c,e,zero_add,zero_add,ih,← add_assoc,← right_distrib,
      add_comm (ofQ lateQ),← ofQ_add,splitQ,ofQ_one,one_mul,left_distrib,add_comm]

theorem settled {k n : TreeN} (h : L k n) (i : Bool) :
    stock p q n (tick k) i = (G+G)*acc i q k := by
  obtain ⟨_,he⟩ := initial_segment p q h
  rw [← length_program p q k,prefix_stock p q he,allocation]

theorem substeps {k n : TreeN} (h : L (s k) n) (i : Bool) :
    let v := fun t => stock p q n t i
    v (s (tick k)) = v (tick k) ∧ v (s (s (tick k))) = v (tick k) ∧
    v (s (s (s (tick k)))) = (G+G)*earlyInput q i k ∧
    v (tick (s k)) = (G+G)*acc i q (s k) := by
  obtain ⟨ys,he⟩ := next_block p q h
  let xs := program p q k
  let v := token p q k
  have e₀ : program p q n = xs ++ v o :: v u :: v two :: v (s two) :: ys := he
  have e₁ : program p q n = (xs ++ [v o]) ++ v u :: v two :: v (s two) :: ys := by
    rw [List.append_assoc,List.singleton_append,e₀]
  have e₂ : program p q n = (xs ++ [v o,v u]) ++ v two :: v (s two) :: ys := by
    rw [List.append_assoc,List.cons_append,List.singleton_append,e₀]
  have e₃ : program p q n = (xs ++ [v o,v u,v two]) ++ v (s two) :: ys := by
    rw [List.append_assoc,List.cons_append,List.cons_append,List.singleton_append,e₀]
  have t₀ := prefix_stock p q e₀ i
  have t₁ := prefix_stock p q e₁ i
  have t₂ := prefix_stock p q e₂ i
  have t₃ := prefix_stock p q e₃ i
  obtain ⟨a,b,c,_⟩ := prices p q k i
  simp only [length_add,xs,length_program,MemoryOrigin.length,TreeN.add_succ,TreeN.add_zero,
    List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,ledger,v,a,b,c,zero_add,allocation] at t₀ t₁ t₂ t₃
  refine ⟨t₁.trans t₀.symm,t₂.trans t₀.symm,t₃.trans ?_,settled p q h i⟩
  rw [earlyInput,left_distrib,mul_left_comm (G+G) (ofQ earlyQ),add_comm]

def contact (k : TreeN) (early : Bool) :=
  if early then s (s (s (tick k))) else tick (s k)

theorem measured {k n : TreeN} (h : L (s k) n) (i e : Bool) :
    stock p q n (contact k e) i = (G+G)*crossing q i e k := by
  cases e
  · exact settled p q h i
  · exact (substeps p q h i).2.2.1

theorem total (n t : TreeN) :
    E p (state p q n t) = num n*((G+G)*capacity q) := by
  have conserved := AutonomousWrites.ledger p g u rfl (TreeN.zero_le u) (program p q n)
  have he := (conserved t).trans (conserved (len (program p q n))).symm
  rw [AutonomousWrites.finish p g u rfl (TreeN.zero_le u),total_ledger p g rfl,
    allocation,allocation,← left_distrib,total_input,mul_left_comm] at he
  exact he

theorem complete (n : TreeN) :
    stock p q n (tick n) false + stock p q n (tick n) true = E p (state p q n o) := by
  rw [settled p q (TreeN.le_refl n),settled p q (TreeN.le_refl n),← left_distrib,
    total_input,total,mul_left_comm]

end CNNA.PaperETrain
