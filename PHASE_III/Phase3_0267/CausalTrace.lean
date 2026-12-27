import Phase3_0267.CausalRead
import Phase3_0267.RegisterHistory

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.CausalRead
open PortBridge

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "R" => TreeR QStar
local notation "four" => s (s TreeN.two)

variable (p : N) (g : FFLateralSite) (f : TreeN)
local notation "c" => ffRecordSelfAmplitude g f
local notation "F" => fresh p g f
local notation "T" => trace p g f

private theorem support_indices (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (n k : TreeN)
    (ha : F a b false n ≠ 𝟘) (hb : F a b true (s k+n) ≠ 𝟘) :
    n = TreeN.two ∧ k = o := by
  obtain ⟨hl,hm,_,_,_⟩ := all_writes p g f h hf a b false
  have hr := (all_writes p g f h hf a b true).2.2.2.2
  cases n with
  | nil => exact (ha hl).elim
  | cons i n =>
    cases i
    cases n with
    | nil => exact (ha hm).elim
    | cons i n =>
      cases i
      change F a b true (s k+s (s n)) ≠ 𝟘 at hb
      rw [TreeN.succ_add,TreeN.add_succ,TreeN.add_succ] at hb
      cases he : k+n with
      | nil =>
        have hk := TreeN.eq_zero_of_add_eq_zero_left he
        have hn := TreeN.eq_zero_of_add_eq_zero_right he
        rw [hk,hn]
        exact ⟨rfl,rfl⟩
      | cons i m =>
        cases i
        rw [he] at hb
        exact (hb (hr m)).elim

theorem pulse_values (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) :
    F a b false TreeN.two = c*c*c*a ∧ F a b true (s TreeN.two) = c*b := by
  have ha := (all_writes p g f h hf a b false).2.2.1
  have hb := (all_writes p g f h hf a b true).2.2.2.1
  change F a b true (s TreeN.two) = -((-c)*b) at hb
  rw [neg_mul,neg_neg] at hb
  exact ⟨ha,hb⟩

theorem strict_write_support (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (n k : TreeN) :
    F a b false n ≠ 𝟘 ∧ F a b true (s k+n) ≠ 𝟘 ↔
      n = TreeN.two ∧ k = o ∧ c ≠ 𝟘 ∧ a ≠ 𝟘 ∧ b ≠ 𝟘 := by
  obtain ⟨hl,hr⟩ := pulse_values p g f h hf a b
  constructor
  · intro hm
    obtain ⟨hn,hk⟩ := support_indices p g f h hf a b n k hm.1 hm.2
    rw [hn,hk,hl,TreeN.succ_add,TreeN.zero_add,hr] at hm
    refine ⟨hn,hk,?_,?_,?_⟩
    · intro he
      exact hm.2 (by rw [he,zero_mul])
    · intro he
      exact hm.1 (by rw [he,mul_zero])
    · intro he
      exact hm.2 (by rw [he,mul_zero])
  · rintro ⟨hn,hk,hc,ha,hb⟩
    rw [hn,hk,hl,TreeN.succ_add,TreeN.zero_add,hr]
    exact ⟨TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (TreeR.mul_ne_zero' hc hc) hc) ha,
      TreeR.mul_ne_zero' hc hb⟩

theorem strict_trace_support (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (n k j : TreeN) :
    let t := j+s (s k+n)
    let u := lead g false (j+s k)
    let v := lead g true j
    (T a b false t (j+s k) ≠ 𝟘 ∧ T a b true t j ≠ 𝟘 ↔
       n = TreeN.two ∧ omegaHeight o u = omegaHeight o v + TreeZ.ofN TreeN.two ∧
       c ≠ 𝟘 ∧ a ≠ 𝟘 ∧ b ≠ 𝟘) ∧ TreeZ.LT (defect u v) 𝟘 := by
  obtain ⟨hl,hr,_,_,hd⟩ := lag_read p g h f (ffDRPSourceOnly p g f a b) n (s k) j
  refine ⟨?_,hd⟩
  dsimp only [trace,run]
  rw [hl,hr]
  have hw := strict_write_support p g f h hf a b n k
  unfold fresh run at hw
  rw [hw]
  have ht : omegaHeight o (lead g false (j+s k)) =
      omegaHeight o (lead g true j) + TreeZ.ofN TreeN.two ↔ k = o := by
    refine (lag_from_height g (s k) j TreeN.one).trans ?_
    constructor
    · intro he
      exact TreeN.succ_injective he
    · intro he
      rw [he]
      rfl
  rw [ht]

theorem calibrated_lag (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (j : TreeN) :
    let u := lead g false (s j)
    let v := lead g true j
    T a b false (four+j) (s j) = c*c*c*a ∧
    T a b true (four+j) j = c*b ∧
    omegaHeight o u = omegaHeight o v + TreeZ.ofN TreeN.two ∧
    omegaComputedDistance u v = s (ffDRPBurstAge (s j)) + s (ffDRPBurstAge j) ∧
    TreeZ.LT (defect u v) 𝟘 := by
  obtain ⟨hl,hr,hh,hd,hs⟩ := lag_read p g h f (ffDRPSourceOnly p g f a b)
    TreeN.two TreeN.one j
  obtain ⟨hv,hw⟩ := pulse_values p g f h hf a b
  have he : j+TreeN.one = s j := (TreeN.add_comm j TreeN.one).trans rfl
  rw [he,TreeN.add_comm j] at hl
  rw [TreeN.add_comm j] at hr
  rw [he] at hh hd hs
  exact ⟨hl.trans hv,hr.trans hw,hh,hd,hs⟩

end LocalStar.Rootless.CausalRead
