import Phase3_0267.PairReadout

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless.PortBridge

local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "two" => omegaRealTwo
local notation "N" => OmegaNode o
variable (p : N) (g : FFLateralSite) (f : TreeN)
local notation "c" => ffRecordSelfAmplitude g f
local notation "T" => trace p g f
local notation "D" => ffDRPRecordCoordinates p g
local notation "G" => ffDRPRecordGain g f

theorem ledger_support (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (i : Bool) (n : TreeN) :
    let r := T a b i (four+n)
    r n = MemoryTrain.channel ((-c)*a,-((-c)*b)) i ∧
    r (s n) = MemoryTrain.channel ((c*c*c)*a,-((c*c*c)*b)) i ∧
    ∀ j, j ≠ n → j ≠ s n → r j = 𝟘 := by
    dsimp only
    induction n with
    | nil =>
        rw [show (four : TreeN)+([] : TreeN) = four from TreeN.add_zero _]
        have e (j : TreeN) := snapshot p g f h hf a b i j
        refine ⟨e o,e TreeN.one,?_⟩
        intro j hn hs
        match j with
        | [] => exact False.elim (hn rfl)
        | [i₀] => cases i₀; exact False.elim (hs rfl)
        | i₀ :: i₁ :: k =>
            refine (e _).trans ?_
            rfl
    | cons u n ih =>
        cases u
        obtain ⟨l,r,v⟩ := ih
        have step (j : TreeN) : T a b i (four+s n) (s j) = T a b i (four+n) j := by
            rw [TreeN.add_succ]
            exact older p g f h a b i _ j
        refine ⟨(step n).trans l,(step (s n)).trans r,?_⟩
        intro j hn hs
        cases j with
        | nil =>
            change T a b i (four+s n) o = 𝟘
            rw [TreeN.add_succ]
            exact (write p g f h a b i _).trans ((all_writes p g f h hf a b i).2.2.2.2 n)
        | cons unit j =>
            cases unit
            exact (step j).trans (v j (fun e => hn (congrArg TreeN.succ e))
                (fun e => hs (congrArg TreeN.succ e)))

def tally (r : TreeN → R) : TreeN → R
    | [] => 𝟘
    | _ :: k => tally r k + square (r k)

theorem tally_shift (r v : TreeN → R) (hz : r o = 𝟘)
    (he : ∀ j, r (s j) = v j) (n : TreeN) : tally r (s n) = tally v n := by
    induction n with
    | nil =>
        change 𝟘 + square (r o) = 𝟘
        rw [hz,square,zero_mul,zero_add]
    | cons u n ih =>
        cases u
        change tally r (s n) + square (r (s n)) = tally v n + square (v n)
        rw [ih,he]

theorem tally_packet (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (i : Bool) (n : TreeN) :
    tally (T a b i (four+n)) (s (s n)) =
      square (MemoryTrain.channel ((-c)*a,-((-c)*b)) i) +
      square (MemoryTrain.channel ((c*c*c)*a,-((c*c*c)*b)) i) := by
    induction n with
    | nil =>
        obtain ⟨l,r,_⟩ := ledger_support p g f h hf a b i o
        change (𝟘 + square (T a b i (four+o) o)) + square (T a b i (four+o) (s o)) = _
        rw [zero_add,l,r]
    | cons u n ih =>
        cases u
        change tally (T a b i (four+s n)) (s (s (s n))) = _
        rw [TreeN.add_succ]
        exact (tally_shift _ (T a b i (four+n))
            ((write p g f h a b i _).trans ((all_writes p g f h hf a b i).2.2.2.2 n))
            (older p g f h a b i (four+n)) (s (s n))).trans ih

theorem finite_ledger (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (i : Bool) (n : TreeN) :
    ffDRPRecordE p g f a b n i = two*tally (T a b i (four+n)) (s (s n)) := by
    rw [tally_packet p g f h hf]
    have key (z : R) : G*(z*z) = two*(square ((-c)*z)+square (c*c*c*z)) := by
        let x := PE.var o
        let y := PE.var TreeN.one
        let t := PE.one + PE.one
        let w := x*x*x
        let k := -x*y
        let m := w*y
        have e : polyCheck ((x*x*t+w*w*t)*(y*y)) (t*(k*k+m*m)) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [c,z]) e
    have e := ff_drp_source_calibrated_register_energy p g h f hf a b n
    unfold ffDRPRecordE
    cases i with
    | false => exact e.1.trans (key a)
    | true =>
        have neg (z : R) : square (-z) = square z := by rw [square,square,neg_mul,mul_neg,neg_neg]
        rw [e.2]
        change G*(b*b) = two*(square (-((-c)*b))+square (-(c*c*c*b)))
        rw [neg,neg,key]

end LocalStar.Rootless.PortBridge
