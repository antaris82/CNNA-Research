import Phase3_0255.CR20b40093RealAnalyzer
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PairedRadiation CNNA.LoopCharacters CNNA.PhasePackets
namespace CNNA.PacketCorrelation

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "R" => r173RotationNorm
local notation "O" => ((𝟘,𝟘) : C)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)

def covar (x y : Space p) : C :=
    (B p x.1 y.1 + B p x.2 y.2, B p x.1 y.2 + -(B p x.2 y.1))
def join (x y : C) : C := (x.1+y.1,x.2+y.2)
def weight (a : K) (z : C) : C := (a*z.1,a*z.2)
def moment (x y : Plane) : C :=
    (RealAnalyzer.dot x.1 y.1 + RealAnalyzer.dot x.2 y.2,
     RealAnalyzer.dot x.1 y.2 + -(RealAnalyzer.dot x.2 y.1))

local notation "Q" => covar p
local notation "A" => PhasePackets.plus p
local notation "W" => PhasePackets.put p c
local notation "X" => packet p c
local notation "T" => PhasePackets.step p c b t weak

theorem covar_left (x y z : Space p) : Q (A x y) z = join (Q x z) (Q y z) := by
    apply Prod.ext <;> simp only [covar,plus,join,omegaHaarCompletion_pair_add_left,neg_add] <;>
        rw [add_add_add_comm]

theorem covar_right (x y z : Space p) : Q x (A y z) = join (Q x y) (Q x z) := by
    apply Prod.ext <;> simp only [covar,plus,join,omegaHaarCompletion_pair_add_right,neg_add] <;>
        rw [add_add_add_comm]

theorem at_cell (v : Plane) (x : Space p) (j : TreeN) :
    Q (W j v) x = moment v (observe p c x j) := by
    simp only [covar,put,read_pair,moment,observe,RealAnalyzer.dot]

theorem early (z : C) (v w : Plane) (j n : TreeN) :
    Q (W j w) (X z v (s j) n) = O ∧ Q (X z v (s j) n) (W j w) = O := by
    have e := observe_before p c z v j (s j) n (TreeN.lt_succ_self j)
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    change atOut p c (X z v (s j) n).1 j = O at h₁
    change atOut p c (X z v (s j) n).2 j = O at h₂
    constructor
    · rw [at_cell,e]
      simp only [moment,RealAnalyzer.dot,mul_zero,zero_add,neg_zero]
    · unfold covar
      rw [omegaHaarCompletion_pair_comm _ _ (W j w).1,omegaHaarCompletion_pair_comm _ _ (W j w).2,
          omegaHaarCompletion_pair_comm _ (X z v (s j) n).1 (W j w).2,
          omegaHaarCompletion_pair_comm _ (X z v (s j) n).2 (W j w).1]
      simp only [put,read_pair,h₁,h₂,mul_zero,zero_add,neg_zero]

theorem phase_moment (z : C) (v : Plane) : moment v (times z v) = weight (size v) z := by
    let a := PE.var o
    let b' := PE.var (s o)
    let d := PE.var (s (s o))
    let e := PE.var (s (s (s o)))
    let f := PE.var (s (s (s (s o))))
    let g := PE.var (s (s (s (s (s o)))))
    let vals := lookup [v.1.1,v.1.2,v.2.1,v.2.2,z.1,z.2]
    let m := a*a+b'*b'+(d*d+e*e)
    let h := f*a+ -(g*d)
    let i := f*b'+ -(g*e)
    let j := g*a+f*d
    let k := g*b'+f*e
    apply Prod.ext
    · exact fast_sound vals (show fastCheck (a*h+b'*i+(d*j+e*k)) (m*f) = true from by decide +kernel)
    · exact fast_sound vals (show fastCheck (a*j+b'*k+ -(d*h+e*i)) (m*g) = true from by decide +kernel)

theorem overlap (z : C) (hz : r173RotationUnit z) (v : Plane) (j n : TreeN) :
    Q (X z v j n) (X z v j (s n)) = weight (natR n*size v) z := by
    induction n generalizing j with
    | nil =>
        change Q (omegaHaarCompletion_zero p,omegaHaarCompletion_zero p) _ =
            weight (ofQ (𝟘 : QStar)*size v) z
        simp only [covar,omegaHaarCompletion_pair_zero_left,zero_add,neg_zero,weight,ofQ_zero,zero_mul]
    | cons h n ih =>
        cases h
        change Q (X z v j (s n)) (X z v j (s (s n))) = weight (natR (s n)*size v) z
        have hn : (natR (s n) : K) = 𝟙 + natR n := by
            rw [show s n = TreeN.one + n from by rw [show TreeN.one = s o from rfl,TreeN.succ_add,TreeN.zero_add],
                natR_add,natR_one]
        rw [packet_succ p c z v j n,covar_left,at_cell,observe_head,phase_succ,phase_moment,
            size_phase z hz,packet_succ p c z v j (s n),covar_right,
            (early p c z v _ j n).2,ih,hn,right_distrib,one_mul]
        simp only [weight,join,zero_add,right_distrib]

theorem measured (z : C) (hz : r173RotationUnit z) (v : Plane) (j n : TreeN) :
    let x := X z v j (s n)
    Q x (T x) = weight (natR n*size v) z := by
    dsimp only
    rw [step_packet,packet_succ p c z v j n,covar_left,(early p c z v _ j (s n)).1,overlap p c z hz]
    simp only [join,zero_add]

theorem decode (z : C) (hz : r173RotationUnit z) (v : Plane) (hv : 𝟘 < size v)
    (j n : TreeN) (u : C) :
    let x := X z v j (s (s n))
    Q x (T x) = weight (mass p x + -size v) u ↔ u = z := by
    have hn : (natR (s (s n)) : K) = 𝟙 + natR (s n) := by
        rw [show s (s n) = TreeN.one + s n from by
            rw [show TreeN.one = s o from rfl,TreeN.succ_add,TreeN.zero_add],natR_add,natR_one]
    have hnz := r171Positive_ne_zero _ (TreeR.mul_pos (positive_length n) hv)
    dsimp only
    rw [measured p c b t weak z hz,mass_packet p c z hz,hn,right_distrib,one_mul,
        add_comm (size v),add_assoc,add_neg_cancel,add_zero]
    constructor
    · intro he
      exact Prod.ext (TreeR.mul_left_cancel_of_ne hnz (congrArg Prod.fst he.symm))
          (TreeR.mul_left_cancel_of_ne hnz (congrArg Prod.snd he.symm))
    · intro he
      rw [he]

theorem equal_weight (z u : C) (hz : r173RotationUnit z) (hu : r173RotationUnit u)
    (v : Plane) (j n : TreeN) :
    mass p (X z v j n) = mass p (X u v j n) := by
    rw [mass_packet p c z hz,mass_packet p c u hu]

theorem no_mass_decoder (z u : C) (hz : r173RotationUnit z) (hu : r173RotationUnit u)
    (h : z ≠ u) (v : Plane) (j n : TreeN) :
    ¬ ∃ d : K → C, ∀ q : C, r173RotationUnit q → d (mass p (X q v j n)) = q := by
    rintro ⟨d,hd⟩
    exact h ((hd z hz).symm.trans ((congrArg d (equal_weight p c z u hz hu v j n)).trans (hd u hu)))

theorem one_cell (z : C) (v : Plane) (j : TreeN) :
    X z v j (s o) = W j v := by
    rw [packet_succ]
    change A (W j v) (omegaHaarCompletion_zero p,omegaHaarCompletion_zero p) = W j v
    simp only [plus,omegaHaarCompletion_add_zero]

theorem phase_and_increment (z : C) (hz : r173RotationUnit z) (v : Plane) (j n : TreeN) :
    let x := X z v j (s n)
    let g := Q x (T x)
    let a := natR n * size v
    (g.2 = a*z.2 ∧ R g = a*a) ∧
        mass p (PhasePackets.sub p (T x) x) =
        size v + size v + (a+a)*(𝟙+ -z.1) := by
    have hn : (natR (s n) : K) = 𝟙 + natR n := by
        rw [show s n = TreeN.one + n from by
            rw [show TreeN.one = s o from rfl,TreeN.succ_add,TreeN.zero_add],natR_add,natR_one]
    dsimp only
    constructor
    · rw [measured p c b t weak z hz]
      refine ⟨rfl,?_⟩
      change z.1*z.1+z.2*z.2=𝟙 at hz
      simp only [weight,r173RotationNorm]
      rw [mul_mul_mul_comm _ z.1,mul_mul_mul_comm _ z.2,← left_distrib,hz,mul_one]
    · have h (x y : Space p) :
          mass p (PhasePackets.sub p y x) =
          mass p y+mass p x+ -((Q x y).1+(Q x y).1) := by
          simp only [mass,PhasePackets.sub,omegaHaarCompletion_pair_difference_left,
              omegaHaarCompletion_pair_difference_right,covar]
          rw [omegaHaarCompletion_pair_comm _ y.1 x.1,omegaHaarCompletion_pair_comm _ y.2 x.2]
          let a := PE.var o
          let d := PE.var (s o)
          let e := PE.var (s (s o))
          let f := PE.var (s (s (s o)))
          let g := PE.var (s (s (s (s o))))
          let l := PE.var (s (s (s (s (s o)))))
          exact fast_sound (lookup [B p y.1 y.1,B p y.2 y.2,B p x.1 x.1,B p x.2 x.2,
              B p x.1 y.1,B p x.2 y.2]) (show fastCheck
                  ((a+ -g+ -(g+ -e))+(d+ -l+ -(l+ -f))) ((a+d)+(e+f)+ -((g+l)+(g+l))) = true from by decide +kernel)
      rw [h,measured p c b t weak z hz,step_packet,mass_packet p c z hz,mass_packet p c z hz,
          hn,right_distrib,one_mul,add_add_add_comm]
      dsimp only [weight]
      rw [add_assoc,left_distrib _ 𝟙,mul_one,mul_neg,right_distrib]
end CNNA.PacketCorrelation
