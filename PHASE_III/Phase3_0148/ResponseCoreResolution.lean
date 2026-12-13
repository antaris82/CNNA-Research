import Phase3_0148.ResponseComplementNet
import Foundation.RealListSums

open CSR CRing TField TOField TreeR ListOps LocalStar.SComplex
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "ip" => omegaHaarCompletion_pair
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "S" => omegaStep TreeN.zero

def p3ncrSynthesis (u : N) (b : TreeN) (a : Child (r248Arity b) → TreeR QStar) :
    List (Child (r248Arity b)) → H u
  | [] => Z u
  | c::cs => ad u (sc u (a c) (r249Eval u b [] c)) (p3ncrSynthesis u b a cs)

theorem p3ncr_synthesis_pair (u : N) (b : TreeN) (a : Child (r248Arity b) → TreeR QStar)
    (cs : List (Child (r248Arity b))) (x : H u) :
    ip u (p3ncrSynthesis u b a cs) x = sumRL cs (fun c => a c * ip u (r249Eval u b [] c) x) := by
  induction cs with
  | nil => exact omegaHaarCompletion_pair_zero_left _ _
  | cons c cs ih =>
    rw [p3ncrSynthesis,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,ih]
    rfl

theorem p3ncr_synthesis_sector (u : N) (b : TreeN) (a : Child (r248Arity b) → TreeR QStar)
    (cs : List (Child (r248Arity b))) :
    P u (A u b) (p3ncrSynthesis u b a cs) = p3ncrSynthesis u b a cs := by
  induction cs with
  | nil => exact omegaHaarCompletion_reminimize_zero _ _
  | cons c cs ih => rw [p3ncrSynthesis,omegaHaarCompletion_reminimize_add,
      omegaHaarCompletion_reminimize_scale,r249_eval_fixed,ih]

theorem p3ncr_enum_rational_sum (b : TreeN) (f : Child (r248Arity b) → QStar) :
    sumRL (Child.enum (r248Arity b)) (fun c => TreeR.ofQ (f c)) =
      TreeR.ofQ (FinSum.sumC (r248Arity b) f) := by
  rw [sumRL_ofQ,sumL_eq_sumList,FinSum.sumC_eq_fold]

theorem p3ncr_root_synthesis_exact (u : N) (b : TreeN) (a : TreeN → QStar)
    (ha : FinSum.sumC (r248Arity b) (fun c => a c.idx) = 𝟘) :
    r249Block u b [] a =
    p3ncrSynthesis u b (fun c => TreeR.ofQ ((𝟙 + -inv (r249P b))*a c.idx)) (Child.enum (r248Arity b)) := by
  apply (omegaHaarCompletion_difference_zero_iff u _ _).mp
  apply r249_zero_of_block_orth u b
  · rw [omegaHaarCompletion_reminimize_difference,r228_block_fixed,p3ncr_synthesis_sector]
  · intro w q hq
    rw [omegaHaarCompletion_pair_difference_left,p3ncr_synthesis_pair]
    cases w with
    | nil =>
      rw [r249_block_pair_same _ _ _ a q ha hq]
      have he := sumRL_congr (f := fun c =>
        TreeR.ofQ ((𝟙 + -inv (r249P b))*a c.idx) * ip u (r249Eval u b [] c) (r249Block u b [] q))
        (g := fun c => TreeR.ofQ ((𝟙 + -inv (r249P b))*(a c.idx*q c.idx)))
        (Child.enum (r248Arity b)) (fun c _ => by
          rw [omegaHaarCompletion_pair_comm _ (r249Eval u b [] c),r249_eval_pair _ _ _ _ q hq,
            ← TreeR.ofQ_mul,mul_assoc])
      rw [he,p3ncr_enum_rational_sum,FinSum.sumC_mul_left,add_neg_cancel]
    | cons h w =>
      rw [r249_block_pair_distinct u b [] (h::w) a q ha hq (by intro he; cases he)]
      rw [sumRL_eq_zero _ (fun c _ => by rw [r249_eval_block_off u b [] (h::w) c q hq
        (by intro he; cases he),mul_zero]),neg_zero,add_zero]

theorem p3ncr_core_eval_tests_complete (u : N) (b : TreeN) (x : H u)
    (hx : p3netNodeCore u u b x = x)
    (ht : ∀ c : Child (r248Arity b), ip u x (r249Eval u b [] c) = 𝟘) : x = Z u := by
  apply p3net_core_root_tests_complete u b x hx
  intro a ha
  rw [omegaHaarCompletion_pair_comm _ x,p3ncr_root_synthesis_exact u b a ha,p3ncr_synthesis_pair]
  exact sumRL_eq_zero _ (fun c _ => by
    rw [omegaHaarCompletion_pair_comm _ (r249Eval u b [] c),ht,mul_zero])

theorem p3ncr_mixed_profile_root_projection (u : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (c : Child (r248Arity b)) :
    P u (A u b) (r249Profile u b f h [c]) =
      sc u (TreeR.ofQ (r248CEnergy b f)) (r249Eval u b [] c) := by
  have he := r249_profile_projection u b f h [] c []
  change _ = sc u (TreeR.ofQ (r248CEnergy b f)) (r249Eta u b [c]) at he
  rw [r249_eta_cons] at he
  change _ = sc u _ (ad u (sc u _ (Z u)) (r249Eval u b [] c)) at he
  have hz (t : TreeR QStar) : sc u t (Z u) = Z u := by
    apply omegaHaarCompletion_pair_ext u
    intro w
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]
  rw [hz,omegaHaarCompletion_zero_add] at he
  exact he

theorem p3ncr_root_core_two_stages_disjoint (u : N) (b f : TreeN) (h : TreeN.PathLT b f) (x : H u)
    (hb : p3netNodeCore u u b x = x) (hf : p3netNodeCore u u f x = x) : x = Z u := by
  apply p3ncr_core_eval_tests_complete u b x hb
  intro c
  have hle := TreeN.le_of_lt h
  let d : Child (r248Arity f) :=
    ⟨c.idx,TreeN.lt_of_lt_of_le c.lt (TreeN.le_of_lt (TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _ h)))⟩
  let y := r249Profile u b f hle [c]
  have hx := ((p3net_node_core_iff u u b x).mp hb).1
  have hd := ((p3net_node_core_iff u u f x).mp hf).2 d
  change P u (A (S u c.idx) f) x = Z u at hd
  have hy : P u (A (S u c.idx) f) y = y := r249_profile_fixed u b f hle [c]
  have hz : ip u x y = 𝟘 := by
    have he := omegaHaarCompletion_reminimize_selfAdjoint u (A (S u c.idx) f) x y
    rw [hd,hy,omegaHaarCompletion_pair_zero_left] at he
    exact he.symm
  have he := omegaHaarCompletion_reminimize_selfAdjoint u (A u b) x y
  change ip u (P u (A u b) x) y = ip u x (P u (A u b) (r249Profile u b f hle [c])) at he
  rw [hx,hz,p3ncr_mixed_profile_root_projection,omegaHaarCompletion_pair_scale_right] at he
  have hne : TreeR.ofQ (r248CEnergy b f) ≠ 𝟘 := by
    intro hz'
    have hpos := TreeR.ofQ_lt_ofQ (r249C_energy_pos b f h)
    rw [TreeR.ofQ_zero,hz'] at hpos
    exact TreeR.lt_irrefl _ hpos
  exact TreeR.mul_left_cancel_of_ne hne (he.symm.trans (mul_zero _).symm)

theorem p3ncr_core_frame_reconstruction (u : N) (b : TreeN) (x : H u)
    (hx : p3netNodeCore u u b x = x) :
    x = p3ncrSynthesis u b (fun c =>
      TreeR.ofQ (𝟙 + -inv (r249P b)) * ip u x (r249Eval u b [] c)) (Child.enum (r248Arity b)) := by
  let β := TreeR.ofQ (𝟙 + -inv (r249P b))
  let a := fun c : Child (r248Arity b) => β * ip u x (r249Eval u b [] c)
  obtain ⟨hp,hc⟩ := (p3net_node_core_iff u u b x).mp hx
  apply (omegaHaarCompletion_difference_zero_iff u _ _).mp
  apply r249_zero_of_block_orth u b
  · rw [omegaHaarCompletion_reminimize_difference,hp,p3ncr_synthesis_sector]
  · intro w q hq
    rw [omegaHaarCompletion_pair_difference_left,p3ncr_synthesis_pair]
    rcases r228_word_empty_or_suffix w with rfl | ⟨v,c,rfl⟩
    · have hq' := congrArg (fun y => ip u y x) (p3ncr_root_synthesis_exact u b q hq)
      rw [omegaHaarCompletion_pair_comm _ (r249Block u b [] q) x,p3ncr_synthesis_pair] at hq'
      have hs := sumRL_congr (f := fun c =>
        a c * ip u (r249Eval u b [] c) (r249Block u b [] q))
        (g := fun c =>
          TreeR.ofQ ((𝟙+-inv (r249P b))*q c.idx) * ip u (r249Eval u b [] c) x)
        (Child.enum (r248Arity b)) (fun c _ => by
          unfold a β
          rw [omegaHaarCompletion_pair_comm _ (r249Eval u b [] c) (r249Block u b [] q),
            r249_eval_pair u b [] c q hq,TreeR.ofQ_mul,
            omegaHaarCompletion_pair_comm _ (r249Eval u b [] c) x,mul_right_comm])
      change ip u x (r249Block u b [] q) +
        -sumRL (Child.enum (r248Arity b)) (fun c => a c * ip u (r249Eval u b [] c) (r249Block u b [] q)) = 𝟘
      rw [hs,← hq',add_neg_cancel]
    · have hf := r249_block_below_fixed u b b (TreeN.le_refl b) [c] v q hq
      change P u (A (S u c.idx) b) (r249Block u b (appL v [c]) q) = _ at hf
      have he := omegaHaarCompletion_reminimize_selfAdjoint u (A (S u c.idx) b) x
        (r249Block u b (appL v [c]) q)
      rw [hc c,hf,omegaHaarCompletion_pair_zero_left] at he
      rw [← he,sumRL_eq_zero _ (fun j _ => by
        rw [r249_eval_block_off u b [] (appL v [c]) j q hq
          (fun hn => by cases v <;> cases hn),mul_zero]),neg_zero,add_zero]

theorem p3ncr_core_frame_energy (u : N) (b : TreeN) (x : H u)
    (hx : p3netNodeCore u u b x = x) :
    ip u x x = TreeR.ofQ (𝟙 + -inv (r249P b)) *
      sumRL (Child.enum (r248Arity b)) (fun c => ip u x (r249Eval u b [] c) * ip u x (r249Eval u b [] c)) := by
  have he := congrArg (fun y => ip u y x) (p3ncr_core_frame_reconstruction u b x hx)
  rw [p3ncr_synthesis_pair] at he
  refine he.trans ?_
  have h := sumRL_congr (f := fun c =>
    (TreeR.ofQ (𝟙 + -inv (r249P b)) * ip u x (r249Eval u b [] c)) *
      ip u (r249Eval u b [] c) x)
    (g := fun c => TreeR.ofQ (𝟙 + -inv (r249P b)) *
      (ip u x (r249Eval u b [] c) * ip u x (r249Eval u b [] c)))
    (Child.enum (r248Arity b)) (fun c _ => by
      rw [omegaHaarCompletion_pair_comm _ (r249Eval u b [] c),mul_assoc])
  exact h.trans (sumRL_mul_left _ _ _)

theorem p3ncr_profile_reads_core (u : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (x : H u) (hx : p3netNodeCore u u b x = x) (c : Child (r248Arity b)) :
    ip u x (r249Profile u b f h [c]) =
      TreeR.ofQ (r248CEnergy b f) * ip u x (r249Eval u b [] c) := by
  have hp := ((p3net_node_core_iff u u b x).mp hx).1
  have he := omegaHaarCompletion_reminimize_selfAdjoint u (A u b) x (r249Profile u b f h [c])
  rw [hp,p3ncr_mixed_profile_root_projection,omegaHaarCompletion_pair_scale_right] at he
  exact he

theorem p3ncr_profile_energy_transfer (u : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (x : H u) (hx : p3netNodeCore u u b x = x) :
    TreeR.ofQ (𝟙 + -inv (r249P b)) * sumRL (Child.enum (r248Arity b))
      (fun c => ip u x (r249Profile u b f h [c]) * ip u x (r249Profile u b f h [c])) =
    (TreeR.ofQ (r248CEnergy b f) * TreeR.ofQ (r248CEnergy b f)) * ip u x x := by
  let e := TreeR.ofQ (r248CEnergy b f)
  have he := sumRL_congr
    (f := fun c => ip u x (r249Profile u b f h [c]) * ip u x (r249Profile u b f h [c]))
    (g := fun c => (e*e)*(ip u x (r249Eval u b [] c)*ip u x (r249Eval u b [] c)))
    (Child.enum (r248Arity b)) (fun c _ => by
      rw [p3ncr_profile_reads_core u b f h x hx]
      exact mul_mul_mul_comm _ _ _ _)
  rw [he,sumRL_mul_left,p3ncr_core_frame_energy u b x hx]
  let β := TreeR.ofQ (𝟙 + -inv (r249P b))
  let s := sumRL (Child.enum (r248Arity b))
    (fun c => ip u x (r249Eval u b [] c) * ip u x (r249Eval u b [] c))
  change β * ((e*e)*s) = (e*e)*(β*s)
  rw [← mul_assoc β,← mul_assoc (e*e),mul_comm β (e*e)]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3ncr_synthesis_pair
#print axioms LocalStar.Rootless.p3ncr_synthesis_sector
#print axioms LocalStar.Rootless.p3ncr_enum_rational_sum
#print axioms LocalStar.Rootless.p3ncr_root_synthesis_exact
#print axioms LocalStar.Rootless.p3ncr_core_eval_tests_complete
#print axioms LocalStar.Rootless.p3ncr_mixed_profile_root_projection
#print axioms LocalStar.Rootless.p3ncr_root_core_two_stages_disjoint
#print axioms LocalStar.Rootless.p3ncr_core_frame_reconstruction
#print axioms LocalStar.Rootless.p3ncr_core_frame_energy
#print axioms LocalStar.Rootless.p3ncr_profile_reads_core
#print axioms LocalStar.Rootless.p3ncr_profile_energy_transfer
