import TimeModeBridge
import Phase3_0264.OmegaCellTreeN
import Phase3_0267.RelativeClock
import Phase3_0267.PacketClock
import Phase3_0267.PacketTime
import Phase3_0212.C109Main
import Phase3_0268.CellGlobalOrbit
import Phase3_0268.CellLinear

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling
open CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.ModeClock CNNA.RelativeClock
namespace CNNA.MovingOmegaClock
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "D" => r173RotationNorm
local notation "J" => CNNA.ModeClock.current
local notation "Q" => CNNA.ModeClock.compareRate
local notation "U" => r173RotationUnit
local notation "M" => r173RotationMul
local notation "idC" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rows (p : N) (c : Site) (x : H p) (L : List TreeZ) : List C :=
    L.map (cell p c x)

theorem total_pairing (f : Profile) (L : List TreeZ) :
    CNNA.ModeClock.total D (L.map f) = pairing f f L := by
    induction L with
    | nil => rfl
    | cons a L ih =>
        change D (f a) + CNNA.ModeClock.total D (L.map f) =
             D (f a) + pairing f f L
        rw [ih]

theorem packet_energy_read (p : N) (c : Site) (w : TreeN) (f : Profile)
    (hf : supported w f) :
    E p (packet p c w f) = CNNA.ModeClock.total D (rows p c (packet p c w f) (window w)) := by
    rw [← omegaHaarCompletion_pair_self, packet_pair p c w f f hf, rows,
        packet_read p c w f hf,total_pairing]

theorem prepared_orbit_clock (p : N) (c : Site) (w horizon : TreeN)
    (z v : C) (hz : U z) (hv : U v) (f : Profile) (hf : supported w f)
    (n : TreeN) (hn : n ≤ₚ horizon) :
    let x := orbit p c (w+horizon) z v (packet p c w f) n
    let y := rows p c x (window (w+n))
    E p x = E p (packet p c w f) ∧
      E p x * E p x =
        CNNA.ModeClock.total J y * CNNA.ModeClock.total J y +
        CNNA.ModeClock.total Q y * CNNA.ModeClock.total Q y + spread y := by
    dsimp only
    have h := orbit_pair p c (w+horizon) z v hz hv (packet p c w f) (packet p c w f) n
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at h
    refine ⟨h,?_⟩
    rw [packet_exact p c w horizon z v hz hv f hf n hn,
        packet_energy_read p c _ _ (packet_orbit p c w horizon z v hz hv f hf n hn).2]
    exact packet_clock _

theorem packet_defect_exact (p : N) (c : Site) (w horizon : TreeN)
    (z v : C) (hz : U z) (hv : U v) (f : Profile) (hf : supported w f)
    (n : TreeN) (hn : n ≤ₚ horizon) :
    let x := orbit p c (w+horizon) z v (packet p c w f) n
    let y := rows p c x (window (w+n))
    (E p x * E p x =
        CNNA.ModeClock.total J y * CNNA.ModeClock.total J y +
        CNNA.ModeClock.total Q y * CNNA.ModeClock.total Q y) ↔ spread y = 𝟘 := by
    dsimp only
    have h := (prepared_orbit_clock p c w horizon z v hz hv f hf n hn).2
    constructor
    · intro he
      rw [he] at h
      exact (CRing.add_left_cancel (h.symm.trans (add_zero _).symm))
    · intro he
      rw [he,add_zero] at h
      exact h


def oneProfile (q : C) (j : TreeZ) : C := if j = 𝟘 then q else czero

theorem one_supported (q : C) : supported o (oneProfile q) := by
    intro j h
    unfold oneProfile
    apply ite_eq_right
    intro hj
    subst j
    exact TreeN.lt_irrefl _ h

theorem localized_snapshot (p : N) (c : Site) (q z : C) (hz : U z) :
    let f := oneProfile q
    let x := orbit p c TreeN.one z idC (packet p c o f) TreeN.one
    rows p c x (window TreeN.one) =
        [((M z q).1,𝟘),czero,(𝟘,(M z q).2)] := by
    dsimp only
    have h := (packet_orbit p c o TreeN.one z idC
        hz r173Rotation_one_unit
        (oneProfile q) (one_supported q) TreeN.one (TreeN.le_refl _)).1
    rw [rows]
    change (window TreeN.one).map (cell p c (orbit p c (o+TreeN.one) z idC
          (packet p c o (oneProfile q)) TreeN.one)) = _
    rw [h]
    change [evolve z idC (oneProfile q) 𝟙,
        evolve z idC (oneProfile q) 𝟘,
        evolve z idC (oneProfile q) (-𝟙)] = _
    rw [no_clock,no_clock,no_clock]
    simp only [oneProfile, show (𝟙 : TreeZ)+ -𝟙=𝟘 by decide +kernel,
        show (𝟘 : TreeZ)+ -𝟙 ≠ 𝟘 by decide +kernel,
        show (𝟘 : TreeZ)+ 𝟙 ≠ 𝟘 by decide +kernel,
        show (-(𝟙 : TreeZ))+ 𝟙=𝟘 by decide +kernel,
        show (𝟙 : TreeZ)+ 𝟙 ≠ 𝟘 by decide +kernel,
        show (-(𝟙 : TreeZ))+ -𝟙 ≠ 𝟘 by decide +kernel,
        ite_eq_left,ite_false,cmul_zero]
    rfl


theorem coin_snapshot (p : N) (c : Site) (b : TreeN) :
    let f := oneProfile idC
    let x := orbit p c TreeN.one (coin b) idC (packet p c o f) TreeN.one
    rows p c x (window TreeN.one) =
        [(cl104A b,𝟘),czero,(𝟘,-cl104Beta b)] := by
    dsimp only
    rw [localized_snapshot p c idC (coin b) (coin_unit b),r173Rotation_mul_one]
    rfl

theorem gap_positive (b : TreeN) : 𝟘 < -cl104Beta b := by
    have hn : 𝟘 ≤ -cl104Beta b := (c109_Q_data b ⟨o, TreeN.zero_lt_succ _⟩).2.1
    apply RelativeClock.positive_pair _ _ hn hn
    rw [r67C_id7,cl104_beta_sq_rational,← ofQ_zero]
    exact ofQ_lt_ofQ (cl104_beta_sq_pos b)

theorem coin_dispersion (p : N) (c : Site) (b : TreeN) :
    let f := oneProfile idC
    let x := orbit p c TreeN.one (coin b) idC (packet p c o f) TreeN.one
    let L := rows p c x (window TreeN.one)
    let d := cl104A b*(-cl104Beta b)+cl104A b*(-cl104Beta b)
    CNNA.ModeClock.total D L = 𝟙 ∧
    CNNA.ModeClock.total Q L = 𝟘 ∧
    spread L = d*d ∧ 𝟘 < spread L := by
    dsimp only
    rw [coin_snapshot p c b]
    have hsp : spread [(cl104A b,𝟘),czero,(𝟘,-cl104Beta b)] =
      (cl104A b*(-cl104Beta b)+cl104A b*(-cl104Beta b))*
      (cl104A b*(-cl104Beta b)+cl104A b*(-cl104Beta b)) := by
        simp only [spread,CNNA.ModeClock.total,det2,czero,zero_mul,mul_zero,
          neg_zero,add_zero,zero_add]
    have hp := TreeR.mul_pos (native_outlet_amplitude_pos b) (gap_positive b)
    have hd := TreeR.add_lt_add_right (cl104A b*(-cl104Beta b)) hp
    rw [zero_add] at hd
    have hplus := TreeR.lt_trans hp hd
    refine ⟨?_,?_,hsp,?_⟩
    · simp only [CNNA.ModeClock.total,r173RotationNorm,czero,mul_zero,
        neg_mul_neg,add_zero,zero_add]
      rw [add_comm,cl104_beta_sq]
    · simp only [CNNA.ModeClock.total,compareRate,czero,mul_zero,zero_mul,add_zero]
    · rw [hsp]
      exact TreeR.mul_pos hplus hplus


local notation "tot" => CNNA.ModeClock.total

theorem sum_ahead_nonneg (xs : List C) : 𝟘 ≤ tot ahead xs := by
    induction xs with
    | nil => exact TreeR.le_refl _
    | cons x xs ih =>
        exact c109_add_nonneg (c109_add_nonneg
          (c109_mul_self_nonneg x.1) (c109_mul_self_nonneg x.1)) ih

theorem sum_behind_nonneg (xs : List C) : 𝟘 ≤ tot behind xs := by
    induction xs with
    | nil => exact TreeR.le_refl _
    | cons x xs ih =>
        exact c109_add_nonneg (c109_add_nonneg
          (c109_mul_self_nonneg x.2) (c109_mul_self_nonneg x.2)) ih

theorem packet_boost_iff (xs : List C) (hq : 𝟘 < tot Q xs) :
    (∃ g : ResponseCone.Boost, g.u * tot Q xs = tot ahead xs ∧
        g.v * tot Q xs = tot behind xs) ↔ spread xs = 𝟘 := by
    have hd := LocalStar.Rootless.PortBridge.PacketTime.profile_defect xs
    constructor
    · rintro ⟨g,hl,hr⟩
      rw [← hl,← hr,mul_mul_mul_comm g.u _ g.v,g.unit,one_mul] at hd
      exact CRing.add_left_cancel (hd.symm.trans (add_zero _).symm)
    · intro hs
      rw [hs,add_zero] at hd
      have hp : 𝟘 < tot ahead xs * tot behind xs := by
        rw [hd]
        exact TreeR.mul_pos hq hq
      have hl := sum_ahead_nonneg xs
      have hr := sum_behind_nonneg xs
      have hleft := positive_pair _ _ hl hr hp
      have hright := positive_pair _ _ hr hl (by rw [mul_comm]; exact hp)
      obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (x := tot Q xs) (Or.inr hq)
      have hip : 𝟘 < i := c109_pos_of_mul_pos hq (by rw [mul_comm,hi]; exact TreeR.zero_lt_one)
      have hu : (tot ahead xs*i)*(tot behind xs*i) = 𝟙 := by
        rw [mul_mul_mul_comm (tot ahead xs) i (tot behind xs),hd,
            mul_mul_mul_comm (tot Q xs) (tot Q xs) i,hi,one_mul]
      refine ⟨⟨tot ahead xs*i,tot behind xs*i,TreeR.mul_pos hleft hip,TreeR.mul_pos hright hip,hu⟩,?_,?_⟩
      · change tot ahead xs*i*tot Q xs = tot ahead xs
        rw [mul_assoc,mul_comm i,hi,mul_one]
      · change tot behind xs*i*tot Q xs = tot behind xs
        rw [mul_assoc,mul_comm i,hi,mul_one]

theorem prepared_orbit_boost_iff (p : N) (c : Site) (w horizon : TreeN)
    (z v : C) (f : Profile) (n : TreeN)
    (hq : 𝟘 < tot Q (rows p c (orbit p c (w+horizon) z v (packet p c w f) n) (window (w+n)))) :
    let x := orbit p c (w+horizon) z v (packet p c w f) n
    let L := rows p c x (window (w+n))
    (∃ g : ResponseCone.Boost, g.u * tot Q L = tot ahead L ∧ g.v * tot Q L = tot behind L) ↔
        spread L = 𝟘 := packet_boost_iff _ hq


def bandSpinor (b : TreeN) : C := (cl104C b,-cl104S b)

theorem band_unit (b : TreeN) : U (bandSpinor b) := by
    change cl104C b*cl104C b+ -cl104S b*(-cl104S b)=𝟙
    rw [r67C_id7,cl104_unit]

theorem band_current (b : TreeN) : J (bandSpinor b) = cl104A b := by
    unfold CNNA.ModeClock.current bandSpinor cl104A
    dsimp only
    rw [r67C_id7]

theorem band_rate (b : TreeN) : Q (bandSpinor b) = -cl104Beta b := by
    unfold compareRate bandSpinor cl104Beta
    dsimp only
    rw [mul_neg,mul_comm (cl104S b),neg_add]

theorem own_mode (x : C) (hx : U x) : eigen (J x) (Q x) 𝟙 x := by
    have h : central (J x) (Q x) x = scale (D x) x := by
        let X := PE.var o
        let Y := PE.var (s o)
        let P := X*X+ -(Y*Y)
        let T := X*Y+X*Y
        apply Prod.ext
        · exact polyCheck_sound (lookup [x.1,x.2]) (show polyCheck
            (P*X+T*Y) ((X*X+Y*Y)*X) = true from by decide +kernel)
        · exact polyCheck_sound (lookup [x.1,x.2]) (show polyCheck
            (T*X+ -(P*Y)) ((X*X+Y*Y)*Y) = true from by decide +kernel)
    change D x=𝟙 at hx
    rw [hx] at h
    exact h

theorem prepared_band_mode (p : N) (c : Site) (b : TreeN) :
    let x := packet p c o (oneProfile (bandSpinor b))
    let q := cell p c x 𝟘
    q = bandSpinor b ∧ U q ∧
      eigen (shift b (𝟘,𝟙)) (gap b) 𝟙 q ∧
      J q=cl104A b ∧ Q q=gap b ∧ 𝟘<Q q ∧
      ∃ g : ResponseCone.Boost, g.u*Q q=𝟙+J q ∧ g.v*Q q=𝟙+ -(J q) := by
    dsimp only
    rw [packet_read p c o _ (one_supported _)]
    change (oneProfile (bandSpinor b) 𝟘)=bandSpinor b ∧ _
    have e : oneProfile (bandSpinor b) 𝟘 = bandSpinor b := by
        unfold oneProfile
        exact ite_eq_left rfl
    rw [e]
    have h := own_mode (bandSpinor b) (band_unit b)
    rw [band_current,band_rate] at h
    have he : eigen (shift b (𝟘,𝟙)) (gap b) 𝟙 (bandSpinor b) := by
        change eigen (cl104A b*𝟙) (-cl104Beta b) 𝟙 (bandSpinor b)
        rw [mul_one]
        exact h
    have hr : Q (bandSpinor b)=gap b := band_rate b
    have hp : 𝟘< Q (bandSpinor b) := by rw [band_rate]; exact gap_positive b
    obtain ⟨g,hl,hh⟩ := native_boost _ hp
    rw [(readings _).1,show D (bandSpinor b)=𝟙 from band_unit b] at hl
    rw [(readings _).2,show D (bandSpinor b)=𝟙 from band_unit b] at hh
    exact ⟨rfl,band_unit b,he,band_current b,hr,hp,g,hl,hh⟩

theorem split_reads (q : C) :
    let xs := [(q.1,𝟘),czero,(𝟘,q.2)]
    tot D xs = D q ∧ tot Q xs = 𝟘 ∧ spread xs = Q q*Q q := by
    dsimp only
    constructor
    · simp only [CNNA.ModeClock.total,r173RotationNorm,czero,mul_zero,add_zero,zero_add]
    constructor
    · simp only [CNNA.ModeClock.total,compareRate,czero,zero_mul,mul_zero,add_zero]
    · simp only [spread,CNNA.ModeClock.total,det2,compareRate,czero,zero_mul,mul_zero,
          neg_zero,add_zero,zero_add]

theorem band_shift_dispersion (p : N) (c : Site) (b : TreeN) :
    let f := oneProfile (bandSpinor b)
    let x := orbit p c TreeN.one idC idC (packet p c o f) TreeN.one
    let xs := rows p c x (window TreeN.one)
    tot D xs=𝟙 ∧ tot Q xs=𝟘 ∧ spread xs=gap b*gap b ∧ 𝟘<spread xs := by
    dsimp only
    rw [localized_snapshot p c (bandSpinor b) idC r173Rotation_one_unit,
        r173Rotation_mul_comm idC,r173Rotation_mul_one]
    have hs := split_reads (bandSpinor b)
    dsimp only at hs
    rw [show D (bandSpinor b)=𝟙 from band_unit b,band_rate] at hs
    refine ⟨hs.1,hs.2.1,hs.2.2,?_⟩
    rw [hs.2.2]
    exact TreeR.mul_pos (gap_positive b) (gap_positive b)


theorem scheduled_prepared_band_clock (p : N) (c : Site) (b : TreeN)
    (τ : F) (hτ : 𝟘<τ) (n : TreeN → TreeN)
    (ht : ConvergesTo (fun w => CNNA.EarlyInlet.scaledTime w (n w)) τ) :
    let x := packet p c o (oneProfile (bandSpinor b))
    let q := cell p c x 𝟘
    ∃ d l r : F, 𝟘<d ∧
      ConvergesTo (fun w => CNNA.D2TimeModeBridge.modeDuration q w (n w)) d ∧
      ConvergesTo (fun w => CNNA.D2TimeModeBridge.futureDuration q w (n w)) l ∧
      ConvergesTo (fun w => CNNA.D2TimeModeBridge.pastDuration q w (n w)) r ∧
      d=gap b*τ ∧ l*r=d*d ∧
      ∃ g : ResponseCone.Boost, g.u*d=l ∧ g.v*d=r := by
    dsimp only
    obtain ⟨_,hu,he,_,_,_,_⟩ := prepared_band_mode p c b
    obtain ⟨d,l,r,hd,h1,h2,h3,h4,h5,h6⟩ :=
      CNNA.D2TimeModeBridge.scheduled_mode_clock _ hu _ _ _ τ he
        (gap_positive b) TreeR.zero_lt_one hτ n ht
    rw [one_mul] at h4
    exact ⟨d,l,r,hd,h1,h2,h3,h4,h5,h6⟩

end CNNA.MovingOmegaClock
