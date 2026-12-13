import Phase3_0193.GenesisDRPRecordPullback

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy

def ffDRPFourRead (p : N) (u v : H p) (a b : F) : F :=
    E p (A p (S p a u) (S p b v))

def ffDRPFourPair (p : N) (u v : H p) (a b : F) : F :=
    ffDRPFourRead p u v a b + ffDRPFourRead p u v a (-b)

local notation "Q" => ffDRPFourRead
local notation "M" => ffDRPFourPair

theorem ff_drp_four_source_read_native (p : N) (cut : OmegaHaarAnchorIndex)
    (T : H p → H p) (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ (c : F) x, T (S p c x) = S p c (T x))
    (u v : H p) (a b : F) :
    E p (P p cut (T (A p (S p a u) (S p b v)))) =
        Q p (P p cut (T u)) (P p cut (T v)) a b := by
    unfold ffDRPFourRead
    rw [ha,hs,hs,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale]

theorem ff_drp_four_source_pair_energies (p : N) (u v : H p) (a b : F) :
    M p u v a b = ((a*a)*E p u+(a*a)*E p u)+((b*b)*E p v+(b*b)*E p v) := by
    have hz : A p (S p a u) (S p (-b) v) = D p (S p a u) (S p b v) := by
        apply omegaHaarCompletion_pair_ext p
        intro w
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_mul]
    unfold ffDRPFourPair ffDRPFourRead
    rw [hz,add_comm,omegaHaarCompletion_parallelogram,
        omegaHaarCompletion_energy_scale,omegaHaarCompletion_energy_scale]

private def v₀ : PE := PE.var o
private def v₁ : PE := PE.var (s o)
private def v₂ : PE := PE.var (s (s o))
private def v₃ : PE := PE.var (s (s (s o)))
private def v₄ : PE := PE.var (s (s (s (s o))))
private def v₅ : PE := PE.var (s (s (s (s (s o)))))
private def pp (a b x y : PE) : PE := (a*x+a*x)+(b*y+b*y)
private def double : PE := PE.one+PE.one
private def base : PE := (pp v₀ v₁ v₂ v₃+pp v₀ v₁ v₄ v₅)+(pp v₁ v₀ v₂ v₃+pp v₁ v₀ v₄ v₅)
private theorem four_cert :
    polyCheck (pp v₀ v₁ v₄ v₅+pp v₁ v₀ v₂ v₃)
      ((v₁*base+double*(v₀ + -v₁)*(v₄+v₃))+double*v₁*(PE.one+ -(v₀+v₁))*((v₂+v₃)+(v₄+v₅))) = true := by
    decide +kernel

theorem ff_drp_four_source_excess_identity (p : N) (lu lv ru rv : H p) (a b : F)
    (hn : a*a+b*b = 𝟙) :
    let total := (M p lu lv a b+M p ru rv a b)+(M p lu lv b a+M p ru rv b a)
    M p ru rv a b+M p lu lv b a =
      (b*b)*total+(𝟙+𝟙)*(a*a + -(b*b))*(E p ru+E p lv) := by
    dsimp only
    simp only [ff_drp_four_source_pair_energies]
    have h := polyCheck_sound (ρ := lookup [a*a,b*b,E p lu,E p lv,E p ru,E p rv]) four_cert
    change _ = _ + (𝟙+𝟙)*(b*b)*(𝟙+ -(a*a+b*b))*((E p lu+E p lv)+(E p ru+E p rv)) at h
    rw [hn,add_neg_cancel,mul_zero,zero_mul,add_zero] at h
    exact h

theorem ff_drp_four_source_excess_lower (p : N) (lu lv ru rv : H p) (a b : F)
    (hn : a*a+b*b = 𝟙) (hab : b*b ≤ a*a) :
    let total := (M p lu lv a b+M p ru rv a b)+(M p lu lv b a+M p ru rv b a)
    (b*b)*total ≤ M p ru rv a b+M p lu lv b a := by
    dsimp only
    rw [ff_drp_four_source_excess_identity p lu lv ru rv a b hn]
    have h₀ : (𝟘 : F) ≤ (𝟙+𝟙) :=
        TreeR.add_le_add (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
    have h₁ : 𝟘 ≤ a*a + -(b*b) := (TreeR.nonneg_iff _).2 hab
    have h₂ : 𝟘 ≤ E p ru+E p lv :=
        TreeR.add_le_add (omegaHaarCompletion_energy_nonneg p ru) (omegaHaarCompletion_energy_nonneg p lv)
    have ht : 𝟘 ≤ (𝟙+𝟙)*(a*a + -(b*b))*(E p ru+E p lv) := by
        have h₃ := TreeR.mul_le_mul_of_nonneg_left h₀ h₁
        rw [mul_zero] at h₃
        have h₄ := TreeR.mul_le_mul_of_nonneg_left h₃ h₂
        rw [mul_zero] at h₄
        exact h₄
    have h := TreeR.add_le_add_left
      ((b*b)*((M p lu lv a b+M p ru rv a b)+(M p lu lv b a+M p ru rv b a))) ht
    rw [add_zero] at h
    exact h

theorem ff_drp_four_source_equality_iff_dark (p : N) (lu lv ru rv : H p) (a b : F)
    (hn : a*a+b*b = 𝟙) (hab : b*b < a*a) :
    let total := (M p lu lv a b+M p ru rv a b)+(M p lu lv b a+M p ru rv b a)
    M p ru rv a b+M p lu lv b a = (b*b)*total ↔ (E p ru = 𝟘 ∧ E p lv = 𝟘) := by
    dsimp only
    rw [ff_drp_four_source_excess_identity p lu lv ru rv a b hn]
    have hpos : (𝟘 : F) < a*a + -(b*b) := (TreeR.pos_iff _).2 hab
    have htwo : (𝟘 : F) < 𝟙+𝟙 := by
        have h := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
        rw [zero_add] at h
        exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one (TreeR.le_of_lt h)
    have hne : (𝟙+𝟙)*(a*a + -(b*b)) ≠ 𝟘 := by
        intro h
        have hp := TreeR.mul_pos htwo hpos
        rw [h] at hp
        exact TreeR.not_lt_of_le (TreeR.le_refl (𝟘 : F)) hp
    constructor
    · intro h
      have hh := add_left_cancel (h.trans (add_zero _).symm)
      have hz := TreeR.eq_zero_of_mul_eq_zero_of_ne hne hh
      have hR := TreeR.add_le_add_right (E p ru) (omegaHaarCompletion_energy_nonneg p lv)
      have hL := TreeR.add_le_add_left (E p lv) (omegaHaarCompletion_energy_nonneg p ru)
      rw [zero_add,add_comm (E p lv) (E p ru),hz] at hR
      rw [add_zero,add_comm (E p lv) (E p ru),hz] at hL
      exact ⟨TreeR.le_antisymm hR (omegaHaarCompletion_energy_nonneg p ru),
          TreeR.le_antisymm hL (omegaHaarCompletion_energy_nonneg p lv)⟩
    · intro h
      rw [h.1,h.2,add_zero,mul_zero,add_zero]

private theorem four_add_lt {x y u v : F} (h : x < y) (k : u < v) : x+u < y+v :=
    TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right u h)
      (by
        have h' := TreeR.add_le_add_right y (TreeR.le_of_lt k)
        rw [add_comm u y,add_comm v y] at h'
        exact h')

theorem ff_drp_four_source_not_all_strict (p : N) (lu lv ru rv : H p) (a b : F)
    (hn : a*a+b*b = 𝟙) (hab : b*b ≤ a*a)
    (hx : ∀ t : F, t = b ∨ t = -b →
        Q p ru rv a t < (b*b)*(Q p lu lv a t+Q p ru rv a t))
    (hy : ∀ t : F, t = a ∨ t = -a →
        Q p lu lv b t < (b*b)*(Q p lu lv b t+Q p ru rv b t)) : False := by
    have h₁ := four_add_lt (hx b (Or.inl rfl)) (hx (-b) (Or.inr rfl))
    have h₂ := four_add_lt (hy a (Or.inl rfl)) (hy (-a) (Or.inr rfl))
    have h := four_add_lt h₁ h₂
    rw [← left_distrib,← left_distrib,← left_distrib,
        add_add_add_comm (Q p lu lv a b) (Q p ru rv a b),
        add_add_add_comm (Q p lu lv b a) (Q p ru rv b a)] at h
    exact (TreeR.not_lt_of_le (ff_drp_four_source_excess_lower p lu lv ru rv a b hn hab)) h

theorem ff_drp_four_source_actual_sharp (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (n : TreeN) (a b : F)
    (hn : a*a+b*b = 𝟙) (sig : Bool) :
    let inv := if sig then -b else b
    let jnv := if sig then -a else a
    let R := ffDRPRecordE p g f a inv n true
    let L := ffDRPRecordE p g f b jnv n false
    R = (b*b)*(ffDRPRecordE p g f a inv n false+R) ∧
    L = (b*b)*(L+ffDRPRecordE p g f b jnv n true) := by
    let bv : F := if sig then -b else b
    let av : F := if sig then -a else a
    change ffDRPRecordE p g f a bv n true =
        (b*b)*(ffDRPRecordE p g f a bv n false+ffDRPRecordE p g f a bv n true) ∧
      ffDRPRecordE p g f b av n false =
        (b*b)*(ffDRPRecordE p g f b av n false+ffDRPRecordE p g f b av n true)
    have hb : bv*bv = b*b := by
        cases sig with
        | false => rfl
        | true =>
            change (-b)*(-b) = b*b
            rw [neg_mul,mul_neg,neg_neg]
    have ha : av*av = a*a := by
        cases sig with
        | false => rfl
        | true =>
            change (-a)*(-a) = a*a
            rw [neg_mul,mul_neg,neg_neg]
    obtain ⟨hl,hr⟩ := ff_drp_source_calibrated_register_energy p g h f hf a bv n
    obtain ⟨hl',hr'⟩ := ff_drp_source_calibrated_register_energy p g h f hf b av n
    unfold ffDRPRecordE
    rw [hl,hr,hl',hr',hb,ha,← left_distrib,hn,mul_one,
        ← left_distrib,add_comm (b*b) (a*a),hn,mul_one]
    exact ⟨mul_comm _ _,mul_comm _ _⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_four_source_read_native
#print axioms LocalStar.Rootless.ff_drp_four_source_pair_energies
#print axioms LocalStar.Rootless.ff_drp_four_source_excess_identity
#print axioms LocalStar.Rootless.ff_drp_four_source_excess_lower
#print axioms LocalStar.Rootless.ff_drp_four_source_actual_sharp
#print axioms LocalStar.Rootless.ff_drp_four_source_not_all_strict
#print axioms LocalStar.Rootless.ff_drp_four_source_equality_iff_dark
