import Phase3_0267.ConcreteRun
import Phase3_0267.PacketClock
import Phase3_0267.RelativeClock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ModeClock CNNA.RelativeClock
namespace LocalStar.Rootless.PortBridge.PacketTime

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "N" => OmegaNode o
local notation "D" => r173RotationNorm
local notation "J" => CNNA.ModeClock.current
local notation "T" => CNNA.ModeClock.compareRate
open CNNA.ModeClock renaming total → sumH

theorem profile_defect (xs : List C) :
    sumH ahead xs * sumH behind xs = sumH T xs * sumH T xs + spread xs := by
    have hr : sumH ahead xs = sumH D xs + sumH J xs ∧
              sumH behind xs = sumH D xs + -(sumH J xs) := by
        induction xs with
        | nil => simp only [sumH, neg_zero, add_zero, and_self]
        | cons z zs ih =>
            constructor
            · rw [sumH, sumH, sumH, ih.1, (readings z).1, add_add_add_comm]
            · rw [sumH, sumH, sumH, ih.2, (readings z).2, neg_add, add_add_add_comm]
    have hm (x y : F) : (x+y)*(x + -y) = x*x + -(y*y) := by
        let X := PE.var o
        let Y := PE.var (s o)
        exact polyCheck_sound (lookup [x,y]) (show polyCheck
            ((X+Y)*(X + -Y)) (X*X + -(Y*Y)) = true from by decide +kernel)
    rw [hr.1,hr.2,hm,packet_clock,add_assoc (sumH J xs * sumH J xs),
        add_comm _ (-(sumH J xs * sumH J xs)),← add_assoc,neg_add_cancel,zero_add]

variable (p : N) (g : FFLateralSite) (f : TreeN)
local notation "c" => ffRecordSelfAmplitude g f
local notation "G" => ffDRPRecordGain g f
local notation "E" => ffDRPRecordE p g f

def row (a b : F) (n j : TreeN) : C :=
    (trace p g f a b false (four+n) j, trace p g f a b true (four+n) j)

def rows (a b : F) (n : TreeN) : List C := [row p g f a b n n,row p g f a b n (s n)]

local notation "R" => row p g f
local notation "W" => rows p g f

theorem read_rows (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : F) (n : TreeN) :
    W a b n = packets g f a b ∧ ∀ j, j ≠ n → j ≠ s n → R a b n j = (𝟘,𝟘) := by
    obtain ⟨l,r,v⟩ := ledger_support p g f h hf a b false n
    obtain ⟨l',r',v'⟩ := ledger_support p g f h hf a b true n
    constructor
    · unfold rows row
      rw [l,r,l',r']
      rfl
    · exact fun j hj hk => Prod.ext (v j hj hk) (v' j hj hk)

theorem weights (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : F) (n : TreeN) :
    sumH ahead (W a b n) = E a b n false ∧ sumH behind (W a b n) = E a b n true := by
    rw [(read_rows p g f h hf a b n).1,finite_ledger p g f h hf,
        finite_ledger p g f h hf,tally_packet p g f h hf,tally_packet p g f h hf]
    have pair (x y : F) : (x*x+x*x) + (y*y+y*y) =
            omegaRealTwo*(square x + square y) := by
        rw [square,square,omegaRealTwo_mul_eq_add,add_add_add_comm]
    unfold packets
    rw [sumH,sumH,sumH,add_zero,sumH,sumH,sumH,add_zero]
    exact ⟨pair _ _,pair _ _⟩

theorem aligned (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : F) (n : TreeN) :
    R a b n (s n) = scale (-(c*c)) (R a b n n) := by
    obtain ⟨l,r,_⟩ := ledger_support p g f h hf a b false n
    obtain ⟨l',r',_⟩ := ledger_support p g f h hf a b true n
    have he (z : F) : (c*c*c)*z = -(c*c)*((-c)*z) := by
        rw [← mul_assoc,neg_mul,mul_neg,neg_neg]
    unfold row
    rw [l,r,l',r']
    change (c*c*c*a,-(c*c*c*b)) = (-(c*c)*((-c)*a),-(c*c)*(-((-c)*b)))
    rw [he,he b,mul_neg]

theorem spread_zero (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : F) (n : TreeN) : spread (W a b n) = 𝟘 := by
    have hz (x : C) (k : F) : det2 x (scale k x) = 𝟘 := by
        unfold det2 scale
        dsimp only
        rw [mul_left_comm x.1 k,mul_left_comm x.2 k,mul_comm x.2 x.1,add_neg_cancel,add_zero]
    unfold rows
    rw [aligned p g f h hf]
    simp only [spread,sumH,hz,zero_mul,add_zero]

theorem saturated (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : F) (n : TreeN) :
    E a b n false * E a b n true = sumH T (W a b n) * sumH T (W a b n) := by
    obtain ⟨ha,hb⟩ := weights p g f h hf a b n
    rw [← ha,← hb,profile_defect,spread_zero p g f h hf,add_zero]

theorem port_difference (xs : List C) :
    sumH (fun z => CNNA.JointStep.plus z + -CNNA.JointStep.minus z) xs = sumH T xs :=
    congrArg (fun f => sumH f xs) (funext rate_from_ports)

theorem signed_rate (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : F) (n : TreeN) :
    sumH T (W a b n) = -(G*(a*b)) := by
    rw [(read_rows p g f h hf a b n).1,packets,sumH,sumH,sumH,add_zero]
    let X := PE.var o
    let A := PE.var (s o)
    let B := PE.var (s (s o))
    let Y := X*X*X
    let U := ((-X)*A)*(-((-X)*B))
    let V := (Y*A)*(-(Y*B))
    let K := X*X*(PE.one+PE.one)+Y*Y*(PE.one+PE.one)
    exact polyCheck_sound (lookup [c,a,b]) (show polyCheck
        ((U+U)+(V+V)) (-(K*(A*B))) = true from by decide +kernel)

def crossLag (a b : F) (n : TreeN) : F :=
    let x := R a b n n
    let y := R a b n (s n)
    x.1*y.2 + x.2*y.1

theorem lag_law (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : F) (n : TreeN) :
    let x := R a b n n
    let y := R a b n (s n)
    x.1*y.2 = x.2*y.1 ∧
    (𝟙+(c*c)*(c*c))*crossLag p g f a b n = -(c*c) * sumH T (W a b n) := by
    have eq (x : C) (k : F) :
            x.1*(k*x.2) = x.2*(k*x.1) ∧
            (𝟙 + k*k)*(x.1*(k*x.2) + x.2*(k*x.1)) = k * (T x + T (scale k x)) := by
        constructor
        · rw [mul_left_comm x.1 k,mul_left_comm x.2 k,mul_comm x.2 x.1]
        · let X := PE.var o
          let Y := PE.var (s o)
          let K := PE.var (s (s o))
          let U := (K*X)*(K*Y)
          exact polyCheck_sound (lookup [x.1,x.2,k]) (show polyCheck
              ((PE.one + K*K)*(X*(K*Y)+Y*(K*X))) (K*((X*Y+X*Y)+(U+U))) = true
              from by decide +kernel)
    have he := eq (R a b n n) (-(c*c))
    have sq (z : F) : (-z)*(-z) = z*z := by rw [neg_mul,mul_neg,neg_neg]
    rw [sq] at he
    dsimp only [crossLag,rows]
    rw [aligned p g f h hf,sumH,sumH,sumH,add_zero]
    exact he

private theorem scaled_reads (x : C) (k : F) :
    let xs := [x,scale k x]
    sumH T xs = (𝟙+k*k)*T x ∧
    sumH ahead xs = (𝟙+k*k)*ahead x ∧
    sumH behind xs = (𝟙+k*k)*behind x := by
    have pair (a b : F) :
            (a*b+a*b) + (k*a*(k*b)+k*a*(k*b)) = (𝟙+k*k)*(a*b+a*b) := by
        rw [mul_mul_mul_comm k a k,← left_distrib (k*k),right_distrib,one_mul]
    dsimp only
    simp only [sumH, add_zero]
    exact ⟨pair _ _,pair _ _,pair _ _⟩

theorem register_boost (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : F) (n : TreeN) (ht : 𝟘 < sumH T (W a b n)) :
    ∃ L : ResponseCone.Boost,
        ResponseCone.boost L (T (R a b n n), T (R a b n n)) =
            (ahead (R a b n n),behind (R a b n n)) ∧
        ResponseCone.boost L (sumH T (W a b n),sumH T (W a b n)) =
            (E a b n false,E a b n true) := by
    let x := R a b n n
    let k := -(c*c)
    have hw : W a b n = [x,scale k x] := by
        unfold rows
        rw [aligned p g f h hf]
    have hk : 𝟘 < 𝟙+k*k := by
        have h₀ := TreeR.add_le_add_right 𝟙 (c109_mul_self_nonneg k)
        rw [zero_add,add_comm] at h₀
        exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one h₀
    obtain ⟨htx,hax,hbx⟩ := scaled_reads x k
    rw [hw,htx,mul_comm] at ht
    obtain ⟨L,hl,hr⟩ := native_boost x (c109_pos_of_mul_pos hk ht)
    refine ⟨L,Prod.ext hl hr,?_⟩
    obtain ⟨ha,hb⟩ := weights p g f h hf a b n
    rw [← ha,← hb,hw,htx,hax,hbx]
    apply Prod.ext
    · change L.u*((𝟙+k*k)*T x) = _
      rw [mul_left_comm,hl]
    · change L.v*((𝟙+k*k)*T x) = _
      rw [mul_left_comm,hr]

theorem polarity (n : TreeN) :
    let rate := fun b => sumH T (rows basePoint apparatus TreeN.one 𝟙 b n)
    let e := fun b => ffDRPRecordE basePoint apparatus TreeN.one 𝟙 b n
    (∀ i, e 𝟙 i = e (-𝟙) i) ∧ rate (-𝟙) = ofQ qGain ∧
        rate 𝟙 = -(ofQ qGain) ∧ 𝟘 < rate (-𝟙) ∧ rate 𝟙 < 𝟘 := by
    have hf : TreeN.PathLE apparatus.arity TreeN.one := TreeN.zero_le _
    refine ⟨phase_control basePoint apparatus TreeN.one rfl hf 𝟙 n,?_⟩
    dsimp only
    rw [signed_rate basePoint apparatus TreeN.one rfl hf,
        signed_rate basePoint apparatus TreeN.one rfl hf,one_mul,mul_neg,mul_one,
        neg_neg,one_mul,mul_one]
    have he := site_gain.2
    have hneg := TreeR.add_lt_add_right (-(ffDRPRecordGain apparatus TreeN.one)) he
    rw [zero_add,add_neg_cancel] at hneg
    exact ⟨site_gain.1,congrArg Neg.neg site_gain.1,he,hneg⟩

theorem same_intensities (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a b : F) :
    intensity p g f a b = intensity p g f a (-b) := by
    have input (i : Bool) (k : TreeN) :
            square (fresh p g f a b i k) = square (fresh p g f a (-b) i k) := by
        have pair (z : F) :
                square (MemoryTrain.channel (z*a,-(z*b)) i) =
                square (MemoryTrain.channel (z*a,-(z*(-b))) i) := by
            cases i
            · rfl
            · change square (-(z*b)) = square (-(z*(-b)))
              rw [mul_neg,neg_neg,square,square,neg_mul,mul_neg,neg_neg]
        obtain ⟨l₀,l₁,l₂,l₃,lt⟩ := all_writes p g f h hf a b i
        obtain ⟨r₀,r₁,r₂,r₃,rt⟩ := all_writes p g f h hf a (-b) i
        match k with
        | [] => exact congrArg square (l₀.trans r₀.symm)
        | [_] => exact congrArg square (l₁.trans r₁.symm)
        | [_,_] => exact (congrArg square l₂).trans ((pair _).trans (congrArg square r₂).symm)
        | [_,_,_] => exact (congrArg square l₃).trans ((pair _).trans (congrArg square r₃).symm)
        | _ :: _ :: _ :: _ :: k =>
            have he := (lt k).trans (rt k).symm
            rw [TreeN.succ_add,TreeN.succ_add,TreeN.two,TreeN.succ_add,TreeN.one_add] at he
            exact congrArg square he
    funext i m j
    unfold intensity trace
    induction m generalizing j with
    | nil => exact congrArg square ((blank p g f h a b i j).trans (blank p g f h a (-b) i j).symm)
    | cons l m ih =>
        cases l
        cases j with
        | nil =>
            exact (congrArg square (write p g f h a b i m)).trans
                ((input i m).trans (congrArg square (write p g f h a (-b) i m)).symm)
        | cons d j =>
            cases d
            exact (congrArg square (older p g f h a b i m j)).trans
                ((ih j).trans (congrArg square (older p g f h a (-b) i m j)).symm)

theorem no_rate_decoder (n : TreeN)
    (decode : (Bool → TreeN → TreeN → F) → F) :
    ¬ ∀ b : F, decode (intensity basePoint apparatus TreeN.one 𝟙 b) =
        sumH T (rows basePoint apparatus TreeN.one 𝟙 b n) := by
    intro hd
    have he := (hd 𝟙).symm.trans ((congrArg decode
        (same_intensities basePoint apparatus TreeN.one rfl (TreeN.zero_le _) 𝟙 𝟙)).trans
        (hd (-𝟙)))
    obtain ⟨_,_,_,hp,hm⟩ := polarity n
    dsimp only at hm
    rw [he] at hm
    exact TreeR.lt_irrefl _ (TreeR.lt_trans hp hm)

end LocalStar.Rootless.PortBridge.PacketTime
