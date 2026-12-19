import Phase3_0180.GenesisRegionPreservingPhase
import Phase3_0104.BinaryAtoms
import Phase3_0154.ExteriorPackets
import Phase3_0158.GenesisCutCertificate
import Phase3_0212.CL104Outlet

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.RegionalRecordRotation

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "G" => omegaHaarCompletion_neg
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "J" => omegaHaarCompletion_rebase
local notation "g" => ffRegionalSeparationSite
local notation "C" => ffPhaseOutput g
local notation "u" => OmegaHaarAnchorIndex.root C
local notation "c" => p3daBinaryChild
local notation "X" => ffLateralOut
local notation "W" => ffReturningPhaseStep
local notation "x₀" => (fun p : N => X p g o)
local notation "x₁" => (fun p : N => X p g (s o))
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def qa : QStar := natCast (s (s TreeN.one))*inv (natCast (s (s (s (s TreeN.one)))))
def qb : QStar := natCast (s (s (s TreeN.one)))*inv (natCast (s (s (s (s TreeN.one)))))
abbrev a : F := ofQ qa
abbrev b : F := ofQ qb

theorem a_pos : 𝟘 < a := by
    rw [← ofQ_zero]
    apply TreeR.ofQ_lt_ofQ
    decide +kernel

theorem b_pos : 𝟘 < b := by
    rw [← ofQ_zero]
    apply TreeR.ofQ_lt_ofQ
    decide +kernel

theorem a_ne : a ≠ 𝟘 := fun h => TreeR.lt_irrefl 𝟘 (h ▸ a_pos)
theorem b_ne : b ≠ 𝟘 := fun h => TreeR.lt_irrefl 𝟘 (h ▸ b_pos)

variable (p : N)

def childCut : OmegaHaarAnchorIndex := r249Deep u o o [c]

theorem child_le : OmegaHaarAnchorLE childCut C := by
    change OmegaHaarAnchorLE (r249Deep u o o [c]) (r249Deep u o o [])
    refine ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mpr ⟨r248WordIncl o o (TreeN.zero_le _) [c], ?_⟩⟩
    change omegaSelectedWordNode o u (r248WordIncl o o (TreeN.zero_le _) [c]) = omegaSelectedWordNode o u [c]
    exact congrArg (omegaDescend o u) (r248C_wordOmega_incl o o (TreeN.zero_le _) [c])

theorem axes_gram :
    B p (x₀ p) (x₀ p) = 𝟙 ∧ B p (x₁ p) (x₁ p) = 𝟙 ∧
        B p (x₀ p) (x₁ p) = 𝟘 ∧ B p (x₁ p) (x₀ p) = 𝟘 :=
    ⟨cl104_gVV p g o,cl104_gVV p g (s o),
        cl104_gVVne p g o (s o) (fun h => TreeN.succ_ne_zero o h.symm),
        cl104_gVVne p g (s o) o (TreeN.succ_ne_zero o)⟩

theorem axes_inside : P p C (x₀ p) = x₀ p ∧ P p C (x₁ p) = x₁ p :=
    ⟨ff_buffer_read_same p ffRegionalSeparationSite.node ffRegionalSeparationSite.arity ffRegionalSeparationSite.out o,
        ff_buffer_read_same p ffRegionalSeparationSite.node ffRegionalSeparationSite.arity ffRegionalSeparationSite.out (s o)⟩

theorem mix_pair (x y : V p) : B p (W p x) (W p y) = B p x y :=
    p3db_five_pair p _ _ x y

theorem mix_add (x y : V p) : W p (A p x y) = A p (W p x) (W p y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← ff_returning_phase_self_adjoint,omegaHaarCompletion_pair_add_right,
        ff_returning_phase_self_adjoint,ff_returning_phase_self_adjoint,
        omegaHaarCompletion_pair_add_right]

theorem mix_scale (t : F) (x : V p) : W p (S p t x) = S p t (W p x) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← ff_returning_phase_self_adjoint,omegaHaarCompletion_pair_scale_right,
        ff_returning_phase_self_adjoint,omegaHaarCompletion_pair_scale_right]

theorem mix_left : W p (x₀ p) = A p (S p (-a) (x₀ p)) (S p b (x₁ p)) := by
    obtain ⟨h0,h1⟩ := ff_returning_modes_on_outlet p
    change W p (X p g o) = A p (S p (-a) (X p g o)) (S p b (X p g (s o)))
    rw [h0,← ff_returning_phase_rebase]
    change J u p (ffHaarPacketB u) =
        A p (S p (-a) (J u p (p3daBinaryMode u []))) (S p b (x₁ p))
    have hh := ff_haar_packet_b_exact u
    change ffHaarPacketB u = A u (S u (ofQ (-qa)) (p3daBinaryMode u []))
        (S u b (p3daBinaryMode u [c])) at hh
    rw [hh,ofQ_neg,omegaHaarCompletion_rebase_add,omegaHaarCompletion_rebase_scale,
        omegaHaarCompletion_rebase_scale,← h1]

theorem unit_coeff : a*a+b*b = 𝟙 := by
    obtain ⟨hl,hr,hlr,hrl⟩ := axes_gram ffRegionalSeparationSite.node
    have hh := mix_pair ffRegionalSeparationSite.node (x₀ ffRegionalSeparationSite.node) (x₀ ffRegionalSeparationSite.node)
    rw [mix_left ffRegionalSeparationSite.node,hl] at hh
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        hl,hr,hlr,hrl,mul_one,mul_zero,add_zero,zero_add,neg_mul_neg] at hh
    exact hh

theorem mix_right : W p (x₁ p) = A p (S p b (x₀ p)) (S p a (x₁ p)) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    have hh := congrArg (W p) (mix_left p)
    rw [ff_returning_phase_involutive,mix_add,mix_scale,mix_scale] at hh
    have he := congrArg (B p z) hh.symm
    change B p z (A p (S p (-a) (W p (x₀ p))) (S p b (W p (x₁ p)))) = B p z (x₀ p) at he
    rw [mix_left p] at he
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right] at he
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right]
    apply TreeR.mul_left_cancel_of_ne b_ne
    let x := B p z (x₀ p)
    let y := B p z (x₁ p)
    let t := B p z (W p (x₁ p))
    change b*t = b*(b*x+a*y)
    change (-a)*((-a)*x+b*y)+b*t = x at he
    have hh' := congrArg (fun w : F => w + -((-a)*((-a)*x+b*y))) he
    change ((-a)*((-a)*x+b*y)+b*t)+ -((-a)*((-a)*x+b*y)) = _ at hh'
    rw [add_comm ((-a)*((-a)*x+b*y)) (b*t),add_assoc,add_neg_cancel,add_zero] at hh'
    rw [hh']
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    have hp := polyCheck_sound (lookup [a,b,x,y]) (show polyCheck
        ((i*i+j*j)*k + -((-i)*((-i)*k+j*l))) (j*(j*k+i*l)) = true from by decide +kernel)
    change (a*a+b*b)*x + -((-a)*((-a)*x+b*y)) = b*(b*x+a*y) at hp
    rw [unit_coeff,one_mul] at hp
    exact hp

theorem sign_left : R p childCut (x₀ p) = G p (x₀ p) := by
    have hp := (ff_returning_modes_on_outlet p).1
    change R p childCut (X p g o) = G p (X p g o)
    rw [hp,← omegaHaarCompletion_reflection_rebase,← omegaHaarCompletion_rebase_neg]
    apply congrArg (J u p)
    apply r234_reflection_zero_mode
    exact p3da_binary_project_above u [] c []

theorem sign_right : R p childCut (x₁ p) = x₁ p := by
    have hp := (ff_returning_modes_on_outlet p).2
    change R p childCut (X p g (s o)) = X p g (s o)
    rw [hp,← omegaHaarCompletion_reflection_rebase]
    apply congrArg (J u p)
    apply r234_reflection_fixed
    exact p3da_binary_project_below u [] [c]

def turn (x : V p) : V p := W p (R p childCut x)

def turnWord : List OmegaHaarAnchorIndex := ffReturningPhaseWord ++ [childCut]

theorem actual_word (x : V p) : p3wlEvalLetters p turnWord x = turn p x := rfl
theorem actual_length : turnWord.length = 6 := rfl

theorem turn_pair (x y : V p) : B p (turn p x) (turn p y) = B p x y := by
    unfold turn
    rw [mix_pair,omegaHaarCompletion_reflection_pair]

theorem turn_add (x y : V p) : turn p (A p x y) = A p (turn p x) (turn p y) := by
    unfold turn
    rw [ff_reflection_add,mix_add]

theorem turn_scale (t : F) (x : V p) : turn p (S p t x) = S p t (turn p x) := by
    unfold turn
    rw [ff_reflection_scale,mix_scale]

theorem turn_left : turn p (x₀ p) = A p (S p a (x₀ p)) (S p (-b) (x₁ p)) := by
    unfold turn
    rw [sign_left p]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← ff_returning_phase_self_adjoint,omegaHaarCompletion_pair_neg_right,
        ff_returning_phase_self_adjoint,mix_left p,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_add,
        neg_mul,neg_neg,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,neg_mul]

theorem turn_right : turn p (x₁ p) = A p (S p b (x₀ p)) (S p a (x₁ p)) := by
    rw [turn,sign_right,mix_right]

theorem reads (x : V p) :
    B p (x₀ p) (turn p x) = a*B p (x₀ p) x + b*B p (x₁ p) x ∧
    B p (x₁ p) (turn p x) = (-b)*B p (x₀ p) x + a*B p (x₁ p) x := by
    unfold turn
    rw [← ff_returning_phase_self_adjoint p (x₀ p),mix_left p,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,← omegaHaarCompletion_reflection_selfAdjoint,
        ← omegaHaarCompletion_reflection_selfAdjoint p childCut (x₁ p),sign_left,sign_right,
        omegaHaarCompletion_pair_neg_left,neg_mul_neg]
    rw [← ff_returning_phase_self_adjoint p (x₁ p),mix_right p,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,← omegaHaarCompletion_reflection_selfAdjoint,
        ← omegaHaarCompletion_reflection_selfAdjoint p childCut (x₁ p),sign_left,sign_right,
        omegaHaarCompletion_pair_neg_left,mul_neg,neg_mul]
    exact ⟨rfl,rfl⟩

theorem child_commutes (x : V p) :
    P p C (R p childCut x) = R p childCut (P p C x) := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_nested_up p childCut C child_le,
        omegaHaarCompletion_reminimize_nested_down p childCut C child_le]

theorem turn_commutes (x : V p) : P p C (turn p x) = turn p (P p C x) := by
    unfold turn
    rw [ff_returning_phase_commutes,child_commutes]

theorem regional_pair (x y : V p) :
    B p (P p C (turn p x)) (P p C (turn p y)) = B p (P p C x) (P p C y) := by
    rw [turn_commutes,turn_commutes,turn_pair]

def coeff (z : F × F) : F × F := (a*z.1+b*z.2,(-b)*z.1+a*z.2)
def packet (r t : F) : V p := A p (S p r (x₀ p)) (S p t (x₁ p))

theorem packet_reads (r t : F) :
    B p (x₀ p) (packet p r t) = r ∧ B p (x₁ p) (packet p r t) = t := by
    obtain ⟨h0,h1,h01,h10⟩ := axes_gram p
    unfold packet
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        h0,h1,h01,h10,mul_one,mul_zero,add_zero,zero_add,and_self]

theorem packet_energy (r t : F) : B p (packet p r t) (packet p r t) = r*r+t*t := by
    obtain ⟨h₀,h₁⟩ := packet_reads p r t
    change B p (A p (S p r (x₀ p)) (S p t (x₁ p))) (packet p r t) = _
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,h₀,h₁]

theorem packet_inside (r t : F) : P p C (packet p r t) = packet p r t := by
    unfold packet
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,(axes_inside p).1,(axes_inside p).2]

theorem turn_packet (r t : F) : turn p (packet p r t) = packet p (coeff (r,t)).1 (coeff (r,t)).2 := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold packet coeff
    rw [turn_add,turn_scale,turn_scale,turn_left,turn_right]
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    let m := PE.var (s (s (s (s o))))
    let n := PE.var (s (s (s (s (s o)))))
    exact polyCheck_sound (lookup [a,b,r,t,B p z (x₀ p),B p z (x₁ p)]) (show polyCheck
        (k*(i*m+(-j)*n)+l*(j*m+i*n)) ((i*k+j*l)*m+((-j)*k+i*l)*n) = true from by decide +kernel)

def orbit (z : V p) (n : TreeN) : V p := cnnaMemory_iter p (turn p) n z

theorem orbit_commutes (z : V p) (n : TreeN) : P p C (orbit p z n) = orbit p (P p C z) n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change P p C (turn p (orbit p z n)) = turn p (orbit p (P p C z) n)
        rw [turn_commutes,ih]

theorem orbit_pair (x y : V p) (n : TreeN) : B p (orbit p x n) (orbit p y n) = B p x y := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p (turn p (orbit p x n)) (turn p (orbit p y n)) = _
        rw [turn_pair,ih]

theorem orbit_regional_pair (x y : V p) (n : TreeN) :
    B p (P p C (orbit p x n)) (P p C (orbit p y n)) = B p (P p C x) (P p C y) := by
    rw [orbit_commutes,orbit_commutes,orbit_pair]

theorem orbit_inside (z : V p) (hz : P p C z = z) (n : TreeN) :
    P p C (orbit p z n) = orbit p z n := by
    rw [orbit_commutes,hz]

theorem orbit_packet (r t : F) (n : TreeN) :
    ∃ k l : F, orbit p (packet p r t) n = packet p k l := by
    induction n with
    | nil => exact ⟨r,t,rfl⟩
    | cons h n ih =>
        cases h
        obtain ⟨k,l,he⟩ := ih
        refine ⟨(coeff (k,l)).1,(coeff (k,l)).2,?_⟩
        change turn p (orbit p (packet p r t) n) = _
        rw [he,turn_packet]

theorem orbit_add (x y : V p) (n : TreeN) :
    orbit p (A p x y) n = A p (orbit p x n) (orbit p y n) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change turn p (orbit p (A p x y) n) = _
        rw [ih,turn_add]
        rfl

theorem orbit_complement_energy (z : V p) (n : TreeN) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_residual p C (orbit p z n)) =
        omegaHaarCompletion_energy p (omegaHaarCompletion_residual p C z) := by
    have h₀ := omegaHaarCompletion_reminimize_pythagoras p C z
    have h₁ := omegaHaarCompletion_reminimize_pythagoras p C (orbit p z n)
    rw [← omegaHaarCompletion_pair_self,orbit_pair,omegaHaarCompletion_pair_self] at h₁
    have hr := orbit_regional_pair p z z n
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at hr
    rw [hr] at h₁
    exact add_left_cancel (h₁.symm.trans h₀)

theorem outside_edit_invisible (x y : V p) (hy : P p C y = Z p) (n : TreeN) :
    P p C (orbit p (A p x y) n) = P p C (orbit p x n) := by
    rw [orbit_commutes,omegaHaarCompletion_reminimize_add,hy,
        omegaHaarCompletion_add_zero,orbit_commutes]

theorem exterior_probe_dark (z f : V p) (hz : P p C z = z) (hf : P p C f = Z p) (n : TreeN) :
    B p f (orbit p z n) = 𝟘 := by
    calc
        _ = B p f (P p C (orbit p z n)) := congrArg (B p f) (orbit_inside p z hz n).symm
        _ = B p (P p C f) (orbit p z n) := (omegaHaarCompletion_reminimize_selfAdjoint p C f _).symm
        _ = _ := by rw [hf,omegaHaarCompletion_pair_zero_left]

theorem two_dark_implies_pair_dark (z : V p)
    (h₀ : B p (x₀ p) z = 𝟘) (h₁ : B p (x₀ p) (turn p z) = 𝟘) :
    B p (x₁ p) z = 𝟘 := by
    rw [(reads p z).1,h₀,mul_zero,zero_add] at h₁
    apply TreeR.mul_left_cancel_of_ne b_ne
    rw [h₁,mul_zero]

theorem phase_dark (r : F) :
    B p (x₀ p) (turn p (packet p (b*r) ((-a)*r))) = 𝟘 := by
    obtain ⟨hl,hr⟩ := packet_reads p (b*r) ((-a)*r)
    rw [(reads p _).1,hl,hr,← mul_assoc,← mul_assoc,mul_neg,mul_comm b a,neg_mul,add_neg_cancel]

theorem phase_dark_partner (r : F) :
    B p (x₁ p) (turn p (packet p (b*r) ((-a)*r))) = -r := by
    obtain ⟨hl,hr⟩ := packet_reads p (b*r) ((-a)*r)
    rw [(reads p _).2,hl,hr]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    have hh := polyCheck_sound (lookup [a,b,r]) (show polyCheck
        ((-j)*(j*k)+i*((-i)*k)) (-((i*i+j*j)*k)) = true from by decide +kernel)
    change (-b)*(b*r)+a*((-a)*r) = -((a*a+b*b)*r) at hh
    rw [unit_coeff,one_mul] at hh
    exact hh

theorem phase_reappears (r : F) :
    B p (x₀ p) (turn p (turn p (packet p (b*r) ((-a)*r)))) = -(b*r) := by
    rw [(reads p _).1,phase_dark,phase_dark_partner,mul_zero,zero_add,mul_neg]

theorem phase_energy (r : F) :
    B p (packet p (b*r) ((-a)*r)) (packet p (b*r) ((-a)*r)) = r*r := by
    rw [packet_energy]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    have hh := polyCheck_sound (lookup [a,b,r]) (show polyCheck
        ((j*k)*(j*k)+((-i)*k)*((-i)*k)) ((i*i+j*j)*(k*k)) = true from by decide +kernel)
    change (b*r)*(b*r)+((-a)*r)*((-a)*r) = (a*a+b*b)*(r*r) at hh
    rw [unit_coeff,one_mul] at hh
    exact hh

theorem matched_phase_energy (r : F) :
    B p (packet p (b*r) (a*r)) (packet p (b*r) (a*r)) =
        B p (packet p (b*r) ((-a)*r)) (packet p (b*r) ((-a)*r)) := by
    rw [packet_energy,packet_energy,neg_mul,neg_mul_neg]

theorem matched_phase_read (r : F) :
    B p (x₀ p) (turn p (packet p (b*r) (a*r))) = a*(b*r)+b*(a*r) := by
    obtain ⟨hl,hr⟩ := packet_reads p (b*r) (a*r)
    rw [(reads p _).1,hl,hr]

theorem intermediate_crossing :
    ∃ z : V u, P u C z = z ∧
        P u C (R u childCut z) = R u childCut z ∧
        P u C (R u ffReturningPhasePartner (R u childCut z)) ≠
            R u ffReturningPhasePartner (R u childCut z) ∧
        P u C (turn u z) = turn u z := by
    obtain ⟨x,hx,hcross⟩ := ff_returning_phase_first_letter_crosses
    let z := R u childCut x
    have hz : P u C z = z := by
        change P u C (R u childCut x) = _
        rw [child_commutes,hx]
    have hr : R u childCut z = x := omegaHaarCompletion_reflection_involution u childCut x
    refine ⟨z,hz,?_,?_,?_⟩
    · rw [hr,hx]
    · rw [hr]
      exact hcross
    · rw [turn_commutes,hz]

end CNNA.RegionalRecordRotation
