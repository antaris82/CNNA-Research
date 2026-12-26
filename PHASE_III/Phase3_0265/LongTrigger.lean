import Phase3_0265.WeakTrain
import Phase3_0265.SmallTurns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ContactTreeN (turn turn_one)
open CNNA.SixArm (Site)
open CNNA.LoadedContact

namespace CNNA.WeakTrain

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
local notation "ep" => (fun k : TreeN => ofQ (eps (K := QStar) k))
local notation "M" => r173RotationMul
local infix:50 " ≤ₚ " => TreeN.PathLE
variable (p : N) (c : Site) (b : TreeN) (d k : TreeN)
local notation "O" => orbit p c b
local notation "R" => loaded p c
local notation "g" => c.g.second
local notation "W" => ffLateralIn p g
local notation "f" => SmallTurns.step k
local notation "m₀" => twoPow k

def packet := train p c d f m₀

theorem deep (a : TreeN) (ha : a ≤ₚ d) :
    P p (FullReturn.inletCut c.toPorts a) (packet p c d k) = packet p c d k := by
    have hh (n : TreeN) :
            P p (FullReturn.inletCut c.toPorts a) (train p c d f n) = train p c d f n := by
        induction n with
        | nil => exact omegaHaarCompletion_reminimize_zero p _
        | cons i n ih =>
            have hf : P p (FullReturn.inletCut c.toPorts a) (W (d+n)) = W (d+n) :=
                ff_window_front_contains p c.g.second.node c.g.second.arity c.g.second.inlet
                    a (d+n) (TreeN.le_trans ha (TreeN.le_add d n))
            rw [train,omegaHaarCompletion_reminimize_add,ih,omegaHaarCompletion_reminimize_scale,hf]
    exact hh _

theorem small : E p (packet p c d k) ≤ ep k := by
    have h := budget p c d f k (SmallTurns.cost k) m₀
    rw [← mul_assoc,natCast_twoPow_mul_eps,one_mul] at h
    exact h

theorem distance (r : F) : D p (A p (R r 𝟙) (packet p c d k)) (R r 𝟙) = packet p c d k := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        c109_add_neg_cancel_left]

theorem release (r : F) (j : TreeN) :
    meter p c (O (A p (R r 𝟙) (packet p c d k)) (s (d+m₀)+j)) = (𝟘,r) := by
    have he := track p c b d f r m₀ (SmallTurns.path k) (SmallTurns.path_zero k)
        (SmallTurns.advance k) m₀ (TreeN.le_refl _)
    rw [SmallTurns.path_end,turn_one] at he
    refine (steady p c b d f r m₀ j).trans (he.trans ?_)
    change (𝟘*r + -(𝟙*𝟘),𝟙*r+𝟘*𝟘) = _
    rw [zero_mul,one_mul,one_mul,zero_mul,neg_zero,add_zero,add_zero]

theorem arbitrarily_weak (r : F) :
    ∃ x : V p, E p (D p x (R r 𝟙)) ≤ ep k ∧
        E p x = (r*r+𝟙)+E p (D p x (R r 𝟙)) ∧
        (∀ n, n ≤ₚ s d → meter p c (O x n) = (r,𝟘)) ∧
        (∀ j, meter p c (O x (s (d+m₀)+j)) = (𝟘,r)) ∧
        (∀ j, E p (O x j) = E p x) ∧
        (∀ n, O (R r 𝟙) n = R r 𝟙) := by
    refine ⟨A p (R r 𝟙) (packet p c d k),?_⟩
    rw [distance]
    exact ⟨small p c d k,total p c d f r m₀,waiting p c b d f r m₀,release p c b d k r,
        orbit_energy p c b _,fixed_ready p c b _ _⟩

theorem no_uniform_threshold (r e : F) (hr : 𝟘 < r*r) (he : 𝟘 < e) :
    ∃ x : V p, E p (D p x (R r 𝟙)) < e ∧
        (∀ n, n ≤ₚ s d → outlet p c (O x n) = 𝟘) ∧
        ∃ n, ∀ j, outlet p c (O x (n+j)) = r*r ∧ 𝟘 < outlet p c (O x (n+j)) := by
    obtain ⟨w,hw,hw'⟩ := TreeR.exists_rat_between he
    rw [← ofQ_zero] at hw
    obtain ⟨i,hi⟩ := TOField.exists_eps_lt (TreeR.lt_of_ofQ_lt hw)
    obtain ⟨x,hx,_,hb,ht,_⟩ := arbitrarily_weak p c b d i r
    refine ⟨x,TreeR.lt_of_le_of_lt hx (TreeR.lt_trans (ofQ_lt_ofQ hi) hw'),?_,s (d+twoPow i),?_⟩
    · intro n hn
      rw [outlet,hb n hn]
      exact zero_mul _
    · intro j
      rw [outlet,ht]
      exact ⟨rfl,hr⟩

end CNNA.WeakTrain
