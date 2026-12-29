import AngleRadianCost

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.D2Radian CNNA.D2RadianPower CNNA.D2RadianLimit
open CNNA.D2RadianSymmetry CNNA.D2RadianNorm CNNA.D2RadianCost
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget CNNA.PaperFNativeSampling LocalStar.SComplex
open CNNA.PaperEWaiting.RealAngle
namespace CNNA.D2AngleDivide
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "N" => CSeq QStar × CSeq QStar
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "G" => r173RotationUnit
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "P" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "gd" => D2AngleGlobal.ground

/-- The interior signs of the constructed root, with the given orientation. -/
theorem limit_directed (i : Bool) (z : N) (n : TreeN) (hn : L (s (s o)) n) (hz : G (value z)) (hr : (value z).1<𝟙)
        (hs : 𝟘≤gd i (value z) (s o)) : DirectedShort i (rootLimit i z n hz hs) n := by
    have hn0 := TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _) hn
    have hw := root_limit_unit i z n hz hs
    have hnon := root_limit_ground_nonneg i z n hn0 hz hr hs
    have hg := first_ground_positive i _ (value z) n hw (root_limit_real_nonneg i z n hn hz hr hs)
        (hnon (s o) (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self _)) hn)) hr
        (root_limit_endpoint i z n hn0 hz hs)
    exact ⟨hnon n (TreeN.le_refl _),fun j hj hj' => interior_positive i _ n hw hnon hg j hj hj'⟩

def steps (n : TreeN) : TreeN → TreeN
    | [] => n
    | _::k => steps n k+steps n k

theorem steps_num (n k : TreeN) : num (steps n k)=num n*num (count k) := by
    induction k with
    | nil => change num n=num n*num TreeN.one; rw [TreeR.natR_one,mul_one]
    | cons h k ih =>
      cases h
      change num (steps n k+steps n k)=num n*num (count k+count k)
      rw [TreeR.natR_add,TreeR.natR_add,ih,left_distrib]

theorem steps_le (n k : TreeN) : L n (steps n k) := by
    induction k with
    | nil => exact TreeN.le_refl _
    | cons h k ih =>
      cases h
      change L n (steps n k+steps n k)
      exact TreeN.le_trans ih (TreeN.le_add _ _)

theorem steps_index (n : TreeN) (hn : P o n) (k : TreeN) : L k (steps n k) := by
    induction k with
    | nil => exact TreeN.zero_le _
    | cons h k ih =>
      cases h
      change L (s k) (steps n k+steps n k)
      exact TreeN.succ_le_of_lt (TreeN.lt_of_le_of_lt ih
        (TreeN.lt_add_of_pos (TreeN.lt_of_lt_of_le hn (steps_le n k))))

/-- Halving the root refines the subdivision without changing endpoint or orientation. -/
theorem refine_directed (i : Bool) (w : C) (n : TreeN) (hn : P (s o) n) (hw : G w) (hr : 𝟘≤w.1)
        (hs : 𝟘≤gd i w (s o)) (h : DirectedShort i w n) (k : TreeN) :
        DirectedShort i (rootAt i w k) (steps n k) ∧ ref (rootAt i w k) (steps n k)=ref w n := by
    induction k with
    | nil => exact ⟨h,rfl⟩
    | cons d k ih =>
      cases d
      have ha := rootAt_spec i w hw hs k
      have hb := half_square i _ ha.1 ha.2.1
      have hre : 𝟘≤(rootAt i w k).1 := by
        cases k with
        | nil => exact hr
        | cons d k => cases d; exact half_re_nonneg i _
      refine ⟨double_short i _ _ hb.1 hb.2 (half_re_pos i _ ha.1 hre) _
          (TreeN.lt_of_lt_of_le hn (steps_le n k)) ih.1.1 ih.1.2,?_⟩
      change ref (half i (rootAt i w k)) (steps n k+steps n k)=ref w n
      rw [half_ref_double _ _ hb.2,ih.2]

/-- The refined root is a minimizer, hence its chord is the chord of the constructed root. -/
theorem chord_agree (i : Bool) (z : N) (n : TreeN) (hn : L (s (s o)) n) (hz : G (value z)) (hr : (value z).1<𝟙)
        (hs : 𝟘≤gd i (value z) (s o)) (hw : 𝟘≤gd i (rootLimit i z n hz hs) (s o)) (k : TreeN) :
        chord (rootAt i (rootLimit i z n hz hs) k)=chord (rootLimit i z (steps n k) hz hs) := by
    let w := rootLimit i z n hz hs
    let v := rootAt i w k
    let m := steps n k
    have hn0 := TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _) hn
    have hm : P o m := TreeN.lt_of_lt_of_le hn0 (steps_le n k)
    have hu := root_limit_unit i z n hz hs
    have hv := (rootAt_spec i w hu hw k).1
    have h := refine_directed i w n (TreeN.lt_of_succ_le hn) hu (root_limit_real_nonneg i z n hn hz hr hs) hw
      (limit_directed i z n hn hz hr hs) k
    have he : ref v m=value z := h.2.trans (root_limit_endpoint i z n hn0 hz hs)
    have hE := root_limit_endpoint i z m hm hz hs
    have h₁ := global_min v (fun _ => rootLimit i z m hz hs) m hv (fun _ => root_limit_unit i z m hz hs)
      ⟨i,h.1.1,h.1.2⟩ (hE.trans he.symm)
    have h₂ := root_limit_global i z m hm hz hs (fun _ => v) (fun _ => hv) he
    rw [uniform_chords,uniform_chords] at h₁ h₂
    exact TreeR.le_antisymm (mul_le_reflect (count_positive hm) h₁) (mul_le_reflect (count_positive hm) h₂)

theorem polygon_all (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) :
        ConvergesTo (fun m => (num m*num m)*chord (rootLimit i z m hz hs)) (radians i z hz hs*radians i z hz hs) := by
    apply CNNA.SeriesD2Tangent.cancel_two (fun m => 𝟙+(rootLimit i z m hz hs).1)
    · exact TreeR.converges_add (omegaRealConverges_constant (𝟙:F)) (root_real_converges i z hz hs)
    · have h := scaled_root_converges i z hz hs
      have hh := TreeR.converges_mul (omegaRealConverges_constant (𝟙+𝟙:F)) (TreeR.converges_mul h h)
      have he : (fun m => (𝟙+(rootLimit i z m hz hs).1)*((num m*num m)*chord (rootLimit i z m hz hs)))=
          fun m => (𝟙+𝟙)*((num m*ordinate i (rootLimit i z m hz hs))*(num m*ordinate i (rootLimit i z m hz hs))) := by
        funext m
        rw [mul_left_comm (𝟙+(rootLimit i z m hz hs).1),CNNA.SeriesD2Tangent.turn_identity _ (root_limit_unit i z m hz hs),
          mul_mul_mul_comm (num m) _ (num m),ordinate_sq,mul_left_comm (num m*num m)]
      rw [he]
      exact hh

theorem divide_strict (i : Bool) (z : N) (n : TreeN) (hn : L (s (s o)) n) (hz : G (value z)) (hr : (value z).1<𝟙)
        (hs : 𝟘≤gd i (value z) (s o)) (t : N) (ht : value t=rootLimit i z n hz hs) (hu : G (value t))
        (hw : 𝟘≤gd i (value t) (s o)) : num n*radians i t hu hw=radians i z hz hs := by
    have hn0 := TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _) hn
    have hw' : 𝟘≤gd i (rootLimit i z n hz hs) (s o) := by rwa [← ht]
    have h₁ := CNNA.SeriesD2ArcCost.restrict_limit (fun k => steps n (s k))
      (fun j => ⟨j,fun k hk => TreeN.le_trans hk (TreeN.le_trans (TreeN.le_succ k) (steps_index n hn0 (s k)))⟩)
      (polygon_all i z hz hs)
    have h₂ := TreeR.converges_mul (omegaRealConverges_constant (num n*num n)) (arc_energy_limit i t hu hw)
    rw [← radian_normalized i t hu hw] at h₂
    have he : (fun k => (num n*num n)*CNNA.SeriesD2Arc.energy i (value t) k)=
        fun k => (num (steps n (s k))*num (steps n (s k)))*chord (rootLimit i z (steps n (s k)) hz hs) := by
      funext k
      unfold CNNA.SeriesD2Arc.energy CNNA.SeriesD2Arc.width CNNA.SeriesD2Arc.delta
      rw [ht,chord_agree i z n hn hz hr hs hw' (s k),steps_num,← mul_assoc (num n*num n),
        mul_mul_mul_comm (num n) (num n)]
    rw [he] at h₂
    have hh := TreeR.limit_unique h₂ h₁
    apply r83C_nonneg_square_root_unique _ _
      (c109_mul_nonneg (CNNA.D2Radian.num_nonneg n) (radians_nonneg i t hu hw)) (radians_nonneg i z hz hs)
    rw [mul_mul_mul_comm]
    exact hh

theorem radian_one (i : Bool) (z : N) (hz : G (value z)) (hs : 𝟘≤gd i (value z) (s o)) (he : value z=U) :
        radians i z hz hs=𝟘 := by
    have h := radians_converges i z hz hs
    have hh : scaled i (value z)=fun _ => (𝟘:F) := by
      funext k
      have hU : ordinate i U=𝟘 := by cases i; exact neg_zero; rfl
      unfold scaled
      rw [he,root_at_one,hU,mul_zero]
    rw [hh] at h
    exact TreeR.limit_unique h (omegaRealConverges_constant _)

/-- For every positive count the radian measure of the minimizing turn is the endpoint angle divided by the count. -/
theorem radian_divides (i : Bool) (z : N) (n : TreeN) (hn : P o n) (hz : G (value z))
        (hs : 𝟘≤gd i (value z) (s o)) (t : N) (ht : value t=rootLimit i z n hz hs) (hu : G (value t))
        (hw : 𝟘≤gd i (value t) (s o)) : num n*radians i t hu hw=radians i z hz hs := by
    cases n with
    | nil => exact False.elim (TreeN.lt_irrefl _ hn)
    | cons h m =>
      cases h
      cases m with
      | nil =>
        have he := root_limit_endpoint i z (s o) (TreeN.zero_lt_succ _) hz hs
        rw [ref_one] at he
        have he := ht.trans he
        change num TreeN.one*radians i t hu hw=radians i z hz hs
        rw [TreeR.natR_one,one_mul]
        exact radian_resp i t z hu hz hw hs he
      | cons d m =>
        cases d
        apply TreeR.eq_of_not_not_eq
        intro hne
        have hnot : ¬(value z).1<𝟙 := fun hr => hne (divide_strict i z _
          (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le _))) hz hr hs t ht hu hw)
        have he := unit_real_one (value z) hz (TreeR.le_antisymm (unit_coord_bounds _ hz).1 (TreeR.le_of_not_lt hnot))
        apply hne
        rw [radian_one i z hz hs he,radian_one i t hu hw (ht.trans (root_limit_one i z _ hz hs he)),mul_zero]

/-- The constructed root keeps the supplied orientation at every endpoint. -/
theorem root_limit_sign (i : Bool) (z : N) (n : TreeN) (hn : P o n) (hz : G (value z))
        (hs : 𝟘≤gd i (value z) (s o)) : 𝟘≤gd i (rootLimit i z n hz hs) (s o) := by
    apply TreeR.le_of_not_lt
    intro hbad
    have hnot : ¬(value z).1<𝟙 := fun hr => TreeR.not_lt_of_le
      (root_limit_ground_nonneg i z n hn hz hr hs (s o) (TreeN.succ_le_of_lt hn)) hbad
    have he := unit_real_one (value z) hz (TreeR.le_antisymm (unit_coord_bounds _ hz).1 (TreeR.le_of_not_lt hnot))
    rw [root_limit_one i z n hz hs he] at hbad
    have hU : gd i U (s o)=𝟘 := by rw [← ordinate_ground]; cases i; exact neg_zero; rfl
    rw [hU] at hbad
    exact TreeR.lt_irrefl _ hbad

/-- In the existing angle coordinate the real part of the minimizing turn is the cosine of the divided angle. -/
theorem normalized_divides (i : Bool) (z : N) (n : TreeN) (hn : P o n) (hz : G (value z))
        (hs : 𝟘≤gd i (value z) (s o)) :
        num n*normalizedAngle (rootLimit i z n hz hs).1=normalizedAngle (value z).1 := by
    obtain ⟨a,ha⟩ := TreeR.exists_rep (rootLimit i z n hz hs).1
    obtain ⟨b,hb⟩ := TreeR.exists_rep (rootLimit i z n hz hs).2
    let t : N := (a,b)
    have ht : value t=rootLimit i z n hz hs := Prod.ext ha hb
    have hu : G (value t) := by rw [ht]; exact root_limit_unit i z n hz hs
    have hw : 𝟘≤gd i (value t) (s o) := by rw [ht]; exact root_limit_sign i z n hn hz hs
    have h := radian_divides i z n hn hz hs t ht hu hw
    rw [radian_normalized,radian_normalized,ht,mul_left_comm] at h
    obtain ⟨inv,hInv⟩ := TreeR.exists_inv_of_apart (Or.inr pi_pos : RApart pi 𝟘)
    have hh := congrArg (fun x : F => inv*x) h
    change inv*(pi*_)=inv*(pi*_) at hh
    rwa [← mul_assoc,mul_comm inv pi,hInv,one_mul,← mul_assoc,mul_comm inv pi,hInv,one_mul] at hh

end CNNA.D2AngleDivide
