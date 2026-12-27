import OrbitReadout

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open LocalStar.Rootless.StarResonance LocalStar.Rootless.Interleave

namespace CNNA.StarTriangle

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "F" => TreeR QStar
variable (p : OmegaNode o) (i : Child (r248Arity o))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "J" => childMirror p o k
local notation "R" => lost p i
local notation "L" => reading p i
set_option maxHeartbeats 90000
set_option maxRecDepth 4096

local notation "X" => a p i
local notation "Y" => b p i
local notation "T" => c p i
local notation "A" => omegaHaarCompletion_add p
local notation "S" => omegaHaarCompletion_scale p
local notation "r" => HaarScreen.root

open StarCompression
variable (j : Child (r248Arity o))
local notation "W" => ReverseRead.witness p i
local notation "W'" => ReverseRead.witness p j
local notation "R'" => lost p j
local notation "t" => omegaRealTwo
local notation "I" => ffMCSibV p o i
local notation "I'" => ffMCSibV p o j
local notation "m" => StarSampling.seven
local notation "proj" => omegaHaarCompletion_reminimize p

local notation "P" => oddParent p i
local notation "P'" => second p i (oddParent p i)
local notation "Q" => oddChild p i
local notation "E" => evenChild p i

def synth (u v w h l : F) := A (S u X) (A (S v E) (A (S w P) (A (S h P') (S l Q))))
local notation "f" => synth p i

theorem row (z : H) (u v w h l : F) :
    B z (f u v w h l) = u * B z X + (v * B z E + (w * B z P + (h * B z P' + l * B z Q))) := by
    simp only [synth,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]

theorem cancel_read {x u v : F} (hx : x ≠ 𝟘) (h : u*x = v*x) : u = v := by
    apply TreeR.mul_left_cancel_of_ne hx
    rw [mul_comm x u,mul_comm x v,h]

theorem cancel_two {u v w h : F} (hp : u + v = w + h) (hm : u + -v = w + -h) :
    u = w ∧ v = h := by
    have g : (u + v) + (u + -v) = (w + h) + (w + -h) := by rw [hp,hm]
    rw [add_add_add_comm,add_neg_cancel,add_zero,add_add_add_comm,add_neg_cancel,add_zero,
        ← omegaRealTwo_mul_eq_add,← omegaRealTwo_mul_eq_add] at g
    have hu := TreeR.mul_left_cancel_of_ne two_ne g
    rw [hu] at hp
    exact ⟨hu,CRing.add_left_cancel hp⟩

theorem recover (hji : j ≠ i) (u v w h l u' v' w' h' l' : F)
    (h1 : B W (f u v w h l) = B W (f u' v' w' h' l'))
    (h2 : B W' (f u v w h l) = B W' (f u' v' w' h' l'))
    (h3 : B R (f u v w h l) = B R (f u' v' w' h' l'))
    (h4 : B R' (f u v w h l) = B R' (f u' v' w' h' l'))
    (h5 : B Q (f u v w h l) = B Q (f u' v' w' h' l')) :
    u = u' ∧ v = v' ∧ w = w' ∧ h = h' ∧ l = l' := by
    have hu : u = u' := by
        simp only [row,witness_odd,witness_shift,(witness_silent p i).1,
            (witness_silent p i).2,mul_zero,add_zero] at h1
        apply cancel_read _ h1
        rw [omegaHaarCompletion_pair_comm,witness_axis]
        exact twice_active out_nonzero
    have hv : v = v' := by
        simp only [row,hu,witness_odd,witness_shift,(sibling_even p i j hji).2,mul_zero,add_zero] at h2
        exact cancel_read (sibling_even p i j hji).1 (CRing.add_left_cancel h2)
    have hm : w + -h = w' + -h' := by
        simp only [row,hu,hv,(hidden_even p i).2,(hidden_shift p i).2,mul_zero,add_zero] at h3
        have g := CRing.add_left_cancel (CRing.add_left_cancel h3)
        rw [mul_neg,mul_neg,← neg_mul,← neg_mul,← right_distrib,← right_distrib] at g
        exact cancel_read (hidden_shift p i).1 g
    have hp : w + h = w' + h' := by
        simp only [row,hu,hv,(other_even p i j hji).2,(other_shift p i j hji).2,mul_zero,add_zero] at h4
        have g := CRing.add_left_cancel (CRing.add_left_cancel h4)
        rw [← right_distrib,← right_distrib] at g
        exact cancel_read (other_shift p i j hji).1 g
    obtain ⟨hw,hh⟩ := cancel_two hp hm
    refine ⟨hu,hv,hw,hh,?_⟩
    rw [row,row,hu,hv,hw,hh] at h5
    apply cancel_read _ (CRing.add_left_cancel (CRing.add_left_cancel
        (CRing.add_left_cancel (CRing.add_left_cancel h5))))
    intro e
    exact (child_distinct p i).2.2 ((omegaHaarCompletion_difference_zero_iff p _ _).mp
        ((omegaHaarCompletion_pair_definite p _).mp e))

theorem sibling_exists : ∃ j : Child (r248Arity o), j ≠ i := by
    by_cases h : Interleave.left = i
    · refine ⟨Interleave.right,fun g => ?_⟩
      have e : TreeN.one = TreeN.zero := congrArg Child.idx (g.trans h.symm)
      have he : TreeN.PathLT o k := TreeN.zero_lt_succ _
      rw [e] at he
      exact TreeN.lt_irrefl _ he
    · exact ⟨Interleave.left,h⟩

theorem five (u v w h l u' v' w' h' l' : F) (e : f u v w h l = f u' v' w' h' l') :
    u = u' ∧ v = v' ∧ w = w' ∧ h = h' ∧ l = l' := by
    obtain ⟨j,hji⟩ := sibling_exists i
    exact recover p i j hji u v w h l u' v' w' h' l'
        (congrArg (B W) e) (congrArg (B (ReverseRead.witness p j)) e)
        (congrArg (B R) e) (congrArg (B (lost p j)) e) (congrArg (B Q) e)

theorem forced (carrier : H → Prop) (hx : carrier X) (hu : ∀ x, carrier x → carrier (U x))
    (hv : ∀ x, carrier x → carrier (V x)) (ha : ∀ x y, carrier x → carrier y → carrier (A x y))
    (hd : ∀ x y, carrier x → carrier y → carrier (D x y)) (hs : ∀ s x, carrier x → carrier (S s x))
    (u v w h l : F) : carrier (f u v w h l) := by
    have hy : carrier Y := (rotate p i).1 ▸ hu X hx
    have ht : carrier T := (rotate p i).2.1 ▸ hu Y hy
    have hp : carrier P := hd Y T hy ht
    have hg := hv X hx
    have he := hv _ hg
    have hc : carrier E := ha _ _ hx (ha _ _ hg he)
    have hq : carrier Q := hd _ _ hg he
    have hb : carrier P' := by
        rw [second,triple]
        exact hv _ (hv _ (hv _ hp))
    exact ha _ _ (hs u _ hx) (ha _ _ (hs v _ hc)
        (ha _ _ (hs w _ hp) (ha _ _ (hs h _ hb) (hs l _ hq))))

end CNNA.StarTriangle
