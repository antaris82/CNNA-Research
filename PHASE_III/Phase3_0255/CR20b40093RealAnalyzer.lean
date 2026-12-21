import Phase3_0255.CR20b40093BlindCircular

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.LoopCharacters CNNA.PhasePackets CNNA.BlindCircular

namespace CNNA.RealAnalyzer

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "R" => r173RotationNorm
local notation "P" => r173RotationMul
local notation "M" => r173RotationInv
local notation "h" => c109Half
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

variable (p : N) (c : Ports)

def dot (u x : C) := u.1*x.1 + u.2*x.2
def det (u v : C) := u.1*v.2 + -(u.2*v.1)
def tap (u v x y : C) := dot u x + dot v y
def read (u v : C) (x y : Plane) : C := (tap u v x.1 y.1,tap u v x.2 y.2)

theorem bilinear (u x y : C) (a b : K) :
    dot u (a*x.1 + b*y.1,a*x.2 + b*y.2) = a*dot u x + b*dot u y := by
    simp only [dot,left_distrib]
    rw [add_add_add_comm,mul_left_comm u.1 a,mul_left_comm u.2 a,
        mul_left_comm u.1 b,mul_left_comm u.2 b]

theorem dot_real (u z : C) (x : Plane) :
    dot u (times z x).1 = z.1*dot u x.1 + -(z.2*dot u x.2) := by
    have hh := bilinear u x.1 x.2 z.1 (-z.2)
    simp only [neg_mul] at hh
    exact hh

theorem dot_imag (u z : C) (x : Plane) :
    dot u (times z x).2 = z.2*dot u x.1 + z.1*dot u x.2 :=
    bilinear u x.1 x.2 z.2 z.1

theorem linear (u v z : C) (x y : Plane) :
    read u v (times z x) (times z y) = P z (read u v x y) := by
    apply Prod.ext
    · simp only [read,tap,dot_real,r173RotationMul,left_distrib,neg_add]
      rw [add_add_add_comm]
    · simp only [read,tap,dot_imag,r173RotationMul,left_distrib]
      rw [add_add_add_comm]

def realRow (z u v : C) : C := (u.1+z.1*v.1,u.2+z.1*v.2)
def imagRow (z v : C) : C := (z.2*v.1,z.2*v.2)

theorem row_real (z u v x : C) :
    dot (realRow z u v) x = dot u x + z.1*dot v x := by
    simp only [dot,realRow,right_distrib,left_distrib,mul_assoc]
    rw [add_add_add_comm]

theorem row_imag (z v x : C) : dot (imagRow z v) x = z.2*dot v x := by
    simp only [dot,imagRow,left_distrib,mul_assoc]

theorem equivalent (z u v : C) (x : Plane) :
    R (read u v x (times z x)) = power x (realRow z u v) (imagRow z v) := by
    change R (read u v x (times z x)) =
        R (dot (realRow z u v) x.1 + -(dot (imagRow z v) x.2),
            dot (imagRow z v) x.1 + dot (realRow z u v) x.2)
    rw [row_real,row_real,row_imag,row_imag]
    congr 1
    apply Prod.ext
    · simp only [read,tap,dot_real,add_assoc]
    · simp only [read,tap,dot_imag]
      rw [add_left_comm]

theorem phase_power (z u v : C) (hz : r173RotationUnit z) (x : Plane) (n : TreeN) :
    R (read u v (phase z x n) (phase z x (s n))) =
        power x (realRow z u v) (imagRow z v) := by
    induction n with
    | nil => exact equivalent z u v x
    | cons d n ih =>
      cases d
      change R (read u v (times z (phase z x n)) (times z (phase z x (s n)))) = _
      rw [linear,r173Rotation_norm_mul,hz,one_mul,ih]

theorem determinant (z u v : C) : det (realRow z u v) (imagRow z v) = z.2*det u v := by
    simp only [det,realRow,imagRow,right_distrib,left_distrib,mul_neg,neg_add]
    rw [add_add_add_comm,mul_left_comm u.1 z.2,mul_left_comm u.2 z.2]
    have h₀ : (z.1*v.1)*(z.2*v.2) = (z.1*v.2)*(z.2*v.1) := by
        rw [mul_assoc,mul_left_comm v.1,mul_comm v.1 v.2,mul_assoc z.1 v.2,mul_left_comm v.2]
    rw [h₀,add_neg_cancel,add_zero]

theorem vanishes (u v : C) : det u v = 𝟘 ↔ u.1*v.2 = v.1*u.2 := by
    rw [det,mul_comm u.2]
    constructor
    · intro he
      exact add_right_cancel (he.trans (add_neg_cancel _).symm)
    · intro he
      rw [he,add_neg_cancel]

theorem factor (z u v : C) (hz : r173RotationUnit z) (n : TreeN) :
    R (read u v (phase z (spin false) n) (phase z (spin false) (s n))) =
    R (read u v (phase z (spin true) n) (phase z (spin true) (s n))) ↔
      z.2*det u v = 𝟘 := by
    rw [phase_power z u v hz,phase_power z u v hz,distinguishes,← vanishes,determinant]

theorem cell (z : C) (x : Plane) (j k n : TreeN) :
    observe p c (packet p c z x j (k+s n)) (k+j) = phase z x n := by
    induction k generalizing j with
    | nil =>
      change observe p c (packet p c z x j (o+s n)) (o+j) = _
      rw [TreeN.zero_add,TreeN.zero_add,observe_head]
    | cons d k ih =>
      cases d
      change observe p c (packet p c z x j (s k+s n)) (s k+j) = _
      have hh : s k+j ≠ j := by
        rw [TreeN.add_comm]
        exact Ne.symm (TreeN.ne_of_lt (TreeN.lt_add_succ _ _))
      rw [TreeN.succ_add k (s n),packet_succ,observe_plus,observe_put,ite_eq_right hh,
          TreeN.succ_add,← TreeN.add_succ,ih]
      simp only [mix,zero_add]

theorem adjacent (z : C) (x : Plane) (j k n : TreeN) :
    let a := packet p c z x j (k+s (s n))
    observe p c a (k+j) = phase z x (s n) ∧ observe p c a (s (k+j)) = phase z x n := by
    refine ⟨cell p c z x j k (s n),?_⟩
    rw [← TreeN.succ_add,TreeN.add_succ,← TreeN.succ_add]
    exact cell p c z x j (s k) n

def delayed (u v : C) (x : Space p) (j : TreeN) : C :=
    read u v (observe p c x j) (observe p c x (s j))

theorem aged (u v : C) (b : TreeN) (t : K) (weak : Bool)
    (ht : (𝟙+cl104A b * cl104A b)*t=𝟙) (x : Space p) (j : TreeN) :
    delayed p c u v (step p c b t weak x) j =
        read u v (observe p c (step p c b t weak x) j) (observe p c x j) := by
    simp only [delayed,observe,PhasePackets.step,MovingFrame.stream p c b t weak ht]

theorem swapped (u v : C) (x y : Plane) :
    read u v x y = read v u y x := by
    exact Prod.ext (add_comm _ _) (add_comm _ _)

theorem exchange (u v : C) : det v u = -(det u v) := by
    rw [det,det,neg_add,neg_neg,mul_comm v.1,mul_comm v.2,add_comm]

def window (z : C) (j k n : TreeN) (d : Bool) :=
    packet p c z (spin d) j (k+s (s n))

local notation "W" => window p c
local notation "D" => delayed p c

theorem interior (z u v : C) (hz : r173RotationUnit z) (j k n : TreeN) :
    R (D u v (W z j k n false) (k+j)) = R (D u v (W z j k n true) (k+j)) ↔
        z.2*det u v = 𝟘 := by
    have readout (d : Bool) : D u v (W z j k n d) (k+j) =
        read v u (phase z (spin d) n) (phase z (spin d) (s n)) := by
        obtain ⟨e,f⟩ := adjacent p c z (spin d) j k n
        rw [delayed,window,e,f,swapped]
    rw [readout,readout,factor z v u hz,exchange,mul_neg]
    constructor
    · intro he
      rw [← neg_neg (z.2*det u v),he,neg_zero]
    · intro he
      rw [he,neg_zero]

theorem resolved (z u v : C) (hz : r173RotationUnit z) (j k n : TreeN) :
    R (D u v (W z j k n false) (k+j)) ≠ R (D u v (W z j k n true) (k+j)) ↔
        z.2*det u v ≠ 𝟘 := not_congr (interior p c z u v hz j k n)

theorem younger (z u v : C) (d : Bool) (j k n : TreeN) :
    let x := W z j k (s n) d
    D u v x (k+j) = P z (D u v x (s (k+j))) := by
    obtain ⟨e,f⟩ := adjacent p c z (spin d) j k (s n)
    have g : observe p c (W z j k (s n) d) (s (s (k+j))) = phase z (spin d) n := by
        have hh := (adjacent p c z (spin d) j (s k) n).2
        rw [TreeN.succ_add,TreeN.succ_add k j,← TreeN.add_succ] at hh
        exact hh
    dsimp only [delayed]
    rw [g,window,e,f]
    exact (linear u v z (phase z (spin d) (s n)) (phase z (spin d) n))

def trace (u v : C) (x : V p) (j : TreeN) :=
    tap u v (PairedRadiation.atOut p c x j) (PairedRadiation.atOut p c x (s j))

def estimator (z : C) (a b : K) :=
    (z.2*a)*(z.2*a) + (z.1*a + -b)*(z.1*a + -b)

theorem estimator_id (z a : C) :
    estimator z a.1 (P z a).1 = z.2*z.2*R a := by
    have e : z.1*a.1 + -(z.1*a.1 + -(z.2*a.2)) = z.2*a.2 := by
        rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    simp only [estimator,r173RotationMul,e,r173RotationNorm,left_distrib]
    rw [mul_assoc,mul_left_comm a.1,← mul_assoc z.2 z.2,
        mul_assoc z.2 a.2,mul_left_comm a.2,← mul_assoc z.2 z.2]

theorem real_observation (z u v : C) (d : Bool) (j k n : TreeN) :
    let x := W z j k (s n) d
    estimator z (trace p c u v x.1 (s (k+j))) (trace p c u v x.1 (k+j)) =
        z.2*z.2*R (D u v x (s (k+j))) := by
    let x := W z j k (s n) d
    have htrace (i : TreeN) : trace p c u v x.1 i = (D u v x i).1 := rfl
    change estimator z (trace p c u v x.1 (s (k+j))) (trace p c u v x.1 (k+j)) = _
    rw [htrace,htrace,show D u v x (k+j) = P z (D u v x (s (k+j))) from
          younger p c z u v d j k n,estimator_id]

def energy (u v : C) (q : K) (x : V p) (j : TreeN) :=
    let a := trace p c u v x (s j)
    let b := trace p c u v x j
    a*a + b*b + -(q*a*b + q*a*b)

theorem estimator_real (z : C) (hz : r173RotationUnit z) (a b : K) :
    estimator z a b = a*a + b*b + -(z.1*a*b + z.1*a*b) := by
    have e (x : K) : (x*a)*(x*a) = x*x*(a*a) := by
        rw [mul_assoc,mul_left_comm a,← mul_assoc x]
    have hu : z.2*z.2 + z.1*z.1 = 𝟙 := (add_comm _ _).trans hz
    rw [estimator,expand (z.1*a),neg_mul_neg,mul_neg,← neg_add,e,e,
        ← add_assoc,← add_assoc,← right_distrib,hu,one_mul]

theorem real_power (z u v : C) (hz : r173RotationUnit z) (d : Bool) (j k n : TreeN) :
    let x := W z j k (s n) d
    energy p c u v z.1 x.1 (k+j) = z.2*z.2*R (D u v x (k+j)) := by
    have he := real_observation p c z u v d j k n
    dsimp only at he ⊢
    rw [estimator_real z hz] at he
    rw [younger,r173Rotation_norm_mul,hz,one_mul]
    exact he

theorem real_criterion (z u v : C) (hz : r173RotationUnit z) (j k n : TreeN) :
    energy p c u v z.1 (W z j k (s n) false).1 (k+j) ≠
    energy p c u v z.1 (W z j k (s n) true).1 (k+j) ↔ z.2*det u v ≠ 𝟘 := by
    rw [real_power p c z u v hz,real_power p c z u v hz]
    constructor
    · intro he
      apply (resolved p c z u v hz j k (s n)).mp
      exact fun he' => he (congrArg (fun y : K => z.2*z.2*y) he')
    · intro hd he
      have hn : z.2 ≠ 𝟘 := fun hx => hd (by rw [hx,zero_mul])
      exact (resolved p c z u v hz j k (s n)).mpr hd
        (TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' hn hn) he)

theorem perpendicular (d : Bool) (x : Plane) (hx : handed d x) :
    dot x.1 x.2 = 𝟘 ∧ R x.1 = R x.2 := by
    cases d
    · change (x.1.1 + x.2.2,x.2.1 + -x.1.2) = ((𝟘,𝟘) : C) at hx
      have he : x.1.1 = -x.2.2 := add_eq_zero_iff_eq_neg (congrArg Prod.fst hx)
      have hf : x.2.1 = x.1.2 :=
          add_right_cancel ((congrArg Prod.snd hx).trans (add_neg_cancel x.1.2).symm)
      rw [dot,r173RotationNorm,r173RotationNorm,he,hf,neg_mul,neg_mul_neg,mul_comm x.2.2,
          neg_add_cancel,add_comm]
      exact ⟨rfl,rfl⟩
    · change (x.1.1 + -x.2.2,x.2.1 + x.1.2) = ((𝟘,𝟘) : C) at hx
      have he : x.1.1 = x.2.2 :=
          add_right_cancel ((congrArg Prod.fst hx).trans (add_neg_cancel x.2.2).symm)
      have hf : x.2.1 = -x.1.2 := add_eq_zero_iff_eq_neg (congrArg Prod.snd hx)
      rw [dot,r173RotationNorm,r173RotationNorm,he,hf,mul_neg,neg_mul_neg,mul_comm x.2.2,
          neg_add_cancel,add_comm]
      exact ⟨rfl,rfl⟩

theorem radius (z : C) (hz : r173RotationUnit z) (d : Bool) (n : TreeN) :
    R (phase z (spin d) n).1 = h*h := by
    have hh := size_phase z hz (spin d) n
    have he := (perpendicular d _ (handed_phase d z _ (spin_hand d).1 n)).2
    rw [spin_size,size,← he,← half_sq] at hh
    have h' := congrArg (fun x : K => TreeR.ofQ omegaHalfQ * x) hh
    rw [half_double,half_double] at h'
    exact h'

theorem calibrate (z : C) (hz : r173RotationUnit z) (d : Bool) (j k n : TreeN) :
    let x := (W z j k n d).1
    dot (PairedRadiation.atOut p c x (s (k+j))) (PairedRadiation.atOut p c x (k+j)) =
        z.1*(h*h) := by
    obtain ⟨e,f⟩ := adjacent p c z (spin d) j k n
    change dot (observe p c (W z j k n d) (s (k+j))).1 (observe p c (W z j k n d) (k+j)).1 = _
    rw [window,e,f,phase_succ,dot_real,(perpendicular d _ (handed_phase d z _ (spin_hand d).1 n)).1,
        mul_zero,neg_zero,add_zero,← radius z hz d n]
    rfl

def selfPower (u v : C) (x : V p) (j : TreeN) :=
    let a := trace p c u v x (s j)
    let b := trace p c u v x j
    let past := PairedRadiation.atOut p c x (s j)
    let now := PairedRadiation.atOut p c x j
    R past * (a*a + b*b) + -(dot past now * (a*b + a*b))

theorem self_factor (z u v : C) (hz : r173RotationUnit z) (d : Bool) (j k n : TreeN) :
    let x := (W z j k n d).1
    selfPower p c u v x (k+j) = h*h*energy p c u v z.1 x (k+j) := by
    have e : R (PairedRadiation.atOut p c (W z j k n d).1 (s (k+j))) = h*h := by
        change R (observe p c (W z j k n d) (s (k+j))).1 = _
        rw [window,(adjacent p c z (spin d) j k n).2,radius z hz]
    dsimp only [selfPower,energy]
    rw [e,calibrate p c z hz,mul_comm z.1, mul_assoc (h*h) z.1,
        left_distrib z.1,mul_assoc z.1,left_distrib (h*h) _ (-_),mul_neg]

theorem self_resolved (z u v : C) (hz : r173RotationUnit z) (j k n : TreeN) :
    selfPower p c u v (W z j k (s n) false).1 (k+j) ≠
    selfPower p c u v (W z j k (s n) true).1 (k+j) ↔ z.2*det u v ≠ 𝟘 := by
    rw [self_factor p c z u v hz,self_factor p c z u v hz,← real_criterion p c z u v hz j k n]
    have hn : h ≠ 𝟘 := r171Positive_ne_zero _ c109_half_pos
    constructor
    · exact fun he hh => he (congrArg (fun y : K => h*h*y) hh)
    · exact fun he hh => he (TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' hn hn) hh)

theorem handed_area (d : Bool) (x : Plane) (hx : handed d x) :
    det x.1 x.2 = if d then R x.1 else -(R x.1) := by
    cases d
    · change (x.1.1 + x.2.2,x.2.1 + -x.1.2) = ((𝟘,𝟘) : C) at hx
      have he : x.1.1 = -x.2.2 := add_eq_zero_iff_eq_neg (congrArg Prod.fst hx)
      have hf : x.2.1 = x.1.2 :=
          add_right_cancel ((congrArg Prod.snd hx).trans (add_neg_cancel x.1.2).symm)
      simp only [det,r173RotationNorm,he,hf,neg_mul,neg_neg,mul_neg,
          neg_add,Bool.false_eq_true,ite_false]
    · change (x.1.1 + -x.2.2,x.2.1 + x.1.2) = ((𝟘,𝟘) : C) at hx
      have he : x.1.1 = x.2.2 :=
          add_right_cancel ((congrArg Prod.fst hx).trans (add_neg_cancel x.2.2).symm)
      have hf : x.2.1 = -x.1.2 := add_eq_zero_iff_eq_neg (congrArg Prod.snd hx)
      simp only [det,r173RotationNorm,he,hf,neg_neg,mul_neg,ite_true]

theorem area_time (z : C) (x : Plane) :
    det x.1 (times z x).1 = -(z.2 * det x.1 x.2) := by
    have e (u v : C) : det u v = dot (-u.2,u.1) v := by
        rw [det,dot]
        dsimp only
        rw [neg_mul,add_comm]
    have h₀ : det x.1 x.1 = 𝟘 := by rw [det,mul_comm,add_neg_cancel]
    rw [e,dot_real,← e,h₀,mul_zero,zero_add,← e]

def area (x : V p) (j : TreeN) :=
    det (PairedRadiation.atOut p c x (s j)) (PairedRadiation.atOut p c x j)

theorem real_handed (z : C) (hz : r173RotationUnit z) (d : Bool) (j k n : TreeN) :
    area p c (W z j k n d).1 (k+j) =
        if d then -(z.2*(h*h)) else z.2*(h*h) := by
    change det (observe p c (W z j k n d) (s (k+j))).1 (observe p c (W z j k n d) (k+j)).1 = _
    obtain ⟨e,f⟩ := adjacent p c z (spin d) j k n
    rw [window,e,f,phase_succ,area_time,handed_area d _ (handed_phase d z _ (spin_hand d).1 n),
        radius z hz]
    cases d <;> simp only [ite_true,Bool.false_eq_true,ite_false,mul_neg,neg_neg]

end CNNA.RealAnalyzer
