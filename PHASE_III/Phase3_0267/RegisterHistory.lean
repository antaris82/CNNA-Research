import Phase3_0267.PortBridge
import Phase3_0247.CR56640a52MemoryTrain

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PortBridge

local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion

variable (p : N) (g : FFLateralSite) (f : TreeN)
local notation "c" => ffRecordSelfAmplitude g f
local notation "D" => ffDRPRecordCoordinates p g
local notation "U" => ffDRPProtectedRound p g f
local notation "W" => ffDRPProtectedRounds p g f
local notation "X" => ffDRPSourceOnly p g f

def run (a b : R) (n : TreeN) : H p := W (X a b) n

def packets (a b : R) : List (R × R) :=
    [((-c)*a,-((-c)*b)),((c*c*c)*a,-((c*c*c)*b))]

theorem finished (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a b : R) (n : TreeN) :
    run p g f a b (four+n) =
        ffDRPStoredTrain p g (ffDRPBurstAge n) (packets g f a b) := by
    rw [run,ff_drp_source_calibrated_vectors p g h f hf,packets,
        ffDRPStoredTrain,ffDRPStoredTrain,ffDRPStoredTrain,omegaHaarCompletion_add_zero]

theorem snapshot (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a b : R) (d : Bool) (j : TreeN) :
    D (run p g f a b four) d j = MemoryTrain.profile (packets g f a b) d j := by
    have e := finished p g f h hf a b o
    rw [TreeN.add_zero] at e
    rw [e]
    exact MemoryTrain.read_all p g h _ _ _

def fresh (a b : R) (d : Bool) (n : TreeN) : R :=
    ffDRPSourceCoordinate p g (run p g f a b n) d

theorem write (h : g.arity = o) (a b : R) (d : Bool) (n : TreeN) :
    D (run p g f a b (s n)) d o = fresh p g f a b d n := by
    change D (U (run p g f a b n)) d o = _
    rw [ff_drp_exact_regional_update p g h]
    rfl

theorem older (h : g.arity = o) (a b : R) (d : Bool) (n j : TreeN) :
    D (run p g f a b (s n)) d (s j) = D (run p g f a b n) d j := by
    change D (U (run p g f a b n)) d (s j) = _
    rw [ff_drp_exact_regional_update p g h]
    rfl

theorem all_writes (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a b : R) (d : Bool) :
    let z := fresh p g f a b d
    z o = 𝟘 ∧ z TreeN.one = 𝟘 ∧
    z TreeN.two = MemoryTrain.channel ((c*c*c)*a,-((c*c*c)*b)) d ∧
    z (s TreeN.two) = MemoryTrain.channel ((-c)*a,-((-c)*b)) d ∧
    ∀ n, z (four+n) = 𝟘 := by
    dsimp only
    have e := snapshot p g f h hf a b d
    refine ⟨?_,?_,?_,?_,?_⟩
    · have r := e (s (s (s o)))
      rw [older p g f h,older p g f h,older p g f h] at r
      exact (write p g f h a b d o).symm.trans r
    · have r := e (s (s o))
      rw [older p g f h,older p g f h,write p g f h] at r
      exact r
    · have r := e (s o)
      rw [older p g f h,write p g f h] at r
      exact r
    · have r := e o
      rw [write p g f h] at r
      exact r
    · intro n
      rw [fresh,finished p g f h hf]
      exact MemoryTrain.source_dark p g h _ _ _

theorem same_inputs (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a : R) (n : TreeN) :
    fresh p g f a (-a) false n = fresh p g f a (-a) true n := by
    obtain ⟨l₀,l₁,l₂,l₃,lt⟩ := all_writes p g f h hf a (-a) false
    obtain ⟨r₀,r₁,r₂,r₃,rt⟩ := all_writes p g f h hf a (-a) true
    match n with
    | [] => exact l₀.trans r₀.symm
    | [_] => exact l₁.trans r₁.symm
    | [_,_] =>
        refine l₂.trans (Eq.trans ?_ r₂.symm)
        change c*c*c*a = -(c*c*c*(-a))
        rw [mul_neg,neg_neg]
    | [_,_,_] =>
        refine l₃.trans (Eq.trans ?_ r₃.symm)
        change (-c)*a = -((-c)*(-a))
        rw [mul_neg,neg_neg]
    | _ :: _ :: _ :: _ :: k =>
        have r := (lt k).trans (rt k).symm
        rw [TreeN.succ_add,TreeN.succ_add,TreeN.two,TreeN.succ_add,TreeN.one_add] at r
        exact r

theorem blank (h : g.arity = o) (a b : R) (d : Bool) (j : TreeN) :
    D (run p g f a b o) d j = 𝟘 := by
    change D (X a b) d j = _
    rw [← ff_drp_record_coords_regional p g,ff_drp_source_initial_register_dark p g h,
        ffDRPRecordCoordinates,omegaHaarCompletion_pair_zero_right,mul_zero]

def trace (a b : R) (d : Bool) (n j : TreeN) := D (run p g f a b n) d j

theorem same_trace (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a : R) :
    trace p g f a (-a) false = trace p g f a (-a) true := by
    funext n j
    unfold trace
    induction n generalizing j with
    | nil => exact (blank p g f h a (-a) false j).trans (blank p g f h a (-a) true j).symm
    | cons i n ih =>
        cases i
        cases j with
        | nil =>
            exact (write p g f h a (-a) false n).trans ((same_inputs p g f h hf a n).trans
                (write p g f h a (-a) true n).symm)
        | cons i j =>
            cases i
            exact (older p g f h a (-a) false n j).trans ((ih j).trans
                (older p g f h a (-a) true n j).symm)

theorem no_exclusive_trace (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a : R)
    (test : (TreeN → TreeN → R) → Prop) :
    ¬ FFDRPExactlyOne (test (trace p g f a (-a) false)) (test (trace p g f a (-a) true)) := by
    rw [same_trace p g f h hf]
    intro hx
    rcases hx with hx | hx
    · exact hx.2 hx.1
    · exact hx.2 hx.1

theorem both_nonzero (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (hg : ffDRPRecordGain g f ≠ 𝟘) (a : R) (ha : a ≠ 𝟘) (n : TreeN) :
    let e := ffDRPRecordE p g f a (-a) n
    e false = e true ∧ e false ≠ 𝟘 ∧ e true ≠ 𝟘 := by
    have eq := ff_drp_source_calibrated_register_energy p g h f hf a (-a) n
    change ffDRPRecordE p g f a (-a) n false = ffDRPRecordGain g f*(a*a) ∧
        ffDRPRecordE p g f a (-a) n true = ffDRPRecordGain g f*((-a)*(-a)) at eq
    dsimp only
    rw [eq.1,eq.2,neg_mul,mul_neg a a,neg_neg]
    have hn := TreeR.mul_ne_zero' hg (TreeR.mul_ne_zero' ha ha)
    exact ⟨rfl,hn,hn⟩

theorem phase_control (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a : R) (n : TreeN) (d : Bool) :
    ffDRPRecordE p g f a a n d = ffDRPRecordE p g f a (-a) n d := by
    have e := ff_drp_source_calibrated_register_energy p g h f hf a a n
    have v := ff_drp_source_calibrated_register_energy p g h f hf a (-a) n
    unfold ffDRPRecordE
    cases d
    · exact e.1.trans v.1.symm
    · rw [e.2,v.2,neg_mul,mul_neg a a,neg_neg]

theorem opposite_write (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a : R) :
    fresh p g f a a false (s TreeN.two) = (-c)*a ∧
    fresh p g f a a true (s TreeN.two) = -((-c)*a) :=
    ⟨(all_writes p g f h hf a a false).2.2.2.1,(all_writes p g f h hf a a true).2.2.2.1⟩

end LocalStar.Rootless.PortBridge
