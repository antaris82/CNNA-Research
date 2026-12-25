import JointEcho

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
namespace CNNA.PaperERadar

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} (r : Setup p)
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference

theorem pair_additive (T : H p → H p) (h : ∀ x y, B p (T x) (T y) = B p x y) (x y : H p) :
    T (A p x y) = A p (T x) (T y) := by
  let d := D p (T (A p x y)) (A p (T x) (T y))
  have vanish (v : H p) : B p (T v) d = 𝟘 := by
    unfold d
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,h,h,h,omegaHaarCompletion_pair_add_right,add_neg_cancel]
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  apply (omegaHaarCompletion_pair_definite p _).mp
  change B p (D p (T (A p x y)) (A p (T x) (T y))) d = 𝟘
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_add_left,vanish,vanish,vanish,add_zero,neg_zero,add_zero]

theorem gate_isometry (x y : H p) : B p (jointGate r x) (jointGate r y) = B p x y := by
  rw [jointGate,jointGate,mirror,gate_pair p r.c 𝟘 quarter quarter_unit]
  exact gate_pair p r.c 𝟘 quarter quarter_unit _ x y

theorem travel_sum (x y : H p) (t : TreeN) :
    travel (jointStep r) (A p x y) t = A p (travel (jointStep r) x t) (travel (jointStep r) y t) := by
  induction t with
  | nil => rfl
  | cons h t ih =>
    change jointStep r (travel (jointStep r) (A p x y) t) = _
    rw [ih,pair_additive (jointStep r) (joint_isometry r)]
    rfl

theorem cell_sum (x y : H p) (j : TreeZ) (i : Bool) :
    side (cell p r.c (A p x y) j) i = side (cell p r.c x j) i + side (cell p r.c y j) i := by
  cases i
  · change B p (A p x y) _ = B p x _ + B p y _
    rw [omegaHaarCompletion_pair_add_left]
  · change B p (A p x y) _ = B p x _ + B p y _
    rw [omegaHaarCompletion_pair_add_left]

def pairedProbe (a b : F) (t : TreeN) :=
    jointGate r (travel (jointStep r) (A p (atom p r.c r.z (rayMode false a)) (atom p r.c r.z (rayMode true b))) t)

theorem paired_read (a b : F) (t : TreeN) (i : Bool) (j : TreeZ) :
    side (cell p r.c (pairedProbe r a b t) j) i =
      side (cell p r.c (jointField r false a t) j) i + side (cell p r.c (jointField r true b t) j) i := by
  rw [pairedProbe,travel_sum,pair_additive (jointGate r) (gate_isometry r),cell_sum]
  rfl

private theorem station_path (i : Bool) :
    portAt (station r i) (!i) (distance r i+distance r (!i)) = station r (!i) := by
  change portAt (portAt r.z i (distance r i)) (!i) (distance r i+distance r (!i)) = _
  rw [← address,undo]
  rfl

theorem second_bounce (i : Bool) (a : F) (hd : distance r (!i) ≠ o) (hs : station r (!i) ≠ station r i) :
    Spot r (jointField r i a (distance r i+(distance r i+distance r (!i)))) (station r (!i)) i (reversed (!i) (reversed i a)) := by
  have hn : distance r i+distance r (!i) ≠ o := fun e => hd (TreeN.eq_zero_of_add_eq_zero_right e)
  cases h : distance r i+distance r (!i) with
  | nil => exact False.elim (hn h)
  | cons c n =>
    cases c
    have hl : lt n (distance r i+distance r (!i)) := by rw [h]; exact TreeN.lt_succ_self _
    have m := advance r (joint_returning r i a hd hl) u
    rw [address,TreeN.add_one,← (show distance r i+distance r (!i) = s n from h),station_path r i] at m
    have m' : Spot r (jointProbe r i a (s (distance r i+n))) (station r (!i)) (!i) (reversed i a) := m
    change Spot r (jointGate r (jointProbe r i a (distance r i+s n))) _ _ _
    rw [TreeN.add_succ]
    have h' := joint_bounce r m' (by rw [Bool.not_not]; exact hs)
    rwa [Bool.not_not] at h'

theorem second_leg (i : Bool) (a : F) (hd : distance r (!i) ≠ o) (hs : station r (!i) ≠ station r i)
    {n : TreeN} (hn : lt n (distance r (!i))) :
    Spot r (jointField r i a ((distance r i+(distance r i+distance r (!i)))+n))
      (portAt (station r (!i)) i n) i (reversed (!i) (reversed i a)) := by
  induction n with
  | nil =>
    rw [(here (station r (!i)) i []).mpr rfl,show distance r i+(distance r i+distance r (!i))+[] = _ from TreeN.add_zero _]
    exact second_bounce r i a hd hs
  | cons c n ih =>
    cases c
    have m := advance r (ih (TreeN.lt_trans (TreeN.lt_succ_self _) hn)) u
    rw [address,TreeN.add_one] at m
    have he : portAt (station r (!i)) i (s n) ≠ station r (!i) := fun e => nomatch (here (station r (!i)) i _).mp e
    have ho : portAt (station r (!i)) i (s n) ≠ station r i := by
      intro e
      have hp := station_path r (!i)
      rw [Bool.not_not] at hp
      rw [← hp] at e
      have ee := (there _ _).mp e
      have hl := TreeN.lt_of_lt_of_le hn (TreeN.le_add (distance r (!i)) (distance r i))
      exact TreeN.lt_irrefl _ (ee ▸ hl)
    change Spot r (jointField r i a ((distance r i+(distance r i+distance r (!i)))+s n)) _ _ _
    rw [TreeN.add_succ]
    cases i
    · exact joint_pass r m ho he
    · exact joint_pass r m he ho

def horizon (i : Bool) := (distance r i+(distance r i+distance r (!i)))+distance r (!i)

theorem station_disjoint (i : Bool) (hd : distance r (!i) ≠ o) : station r i ≠ station r (!i) := by
  intro h
  have he := station_path r i
  rw [← h] at he
  exact hd (TreeN.eq_zero_of_add_eq_zero_right ((here _ _ _).mp he))

theorem horizon_symm (i : Bool) : horizon r (!i) = horizon r i := by
  unfold horizon
  rw [Bool.not_not,← TreeN.add_assoc (distance r (!i)) (distance r (!i)),← TreeN.add_assoc (distance r i) (distance r i)]
  rw [TreeN.add_assoc (distance r (!i)+distance r (!i)),TreeN.add_assoc (distance r i+distance r i)]
  exact TreeN.add_comm _ _

theorem first_inside (i : Bool) (hd : distance r (!i) ≠ o) :
    lt (distance r i+distance r i) (horizon r i) := by
  unfold horizon
  rw [← TreeN.add_assoc (distance r i) (distance r i)]
  exact TreeN.lt_of_lt_of_le (TreeN.lt_add_of_pos (TreeN.pos_of_ne_zero hd)) (TreeN.le_add _ _)

theorem forward_blank (i : Bool) (a : F) (hd : distance r (!i) ≠ o) {t : TreeN}
    (hp : lt o t) (ht : lt t (horizon r i)) : side (cell p r.c (jointField r i a t) r.z) i = 𝟘 := by
  rcases TreeN.le_or_lt (distance r i) t with h|h
  · obtain ⟨n,rfl⟩ := TreeN.exists_of_le h
    rcases TreeN.le_or_lt (distance r i+distance r (!i)) n with h|h
    · obtain ⟨k,rfl⟩ := TreeN.exists_of_le h
      rw [← TreeN.add_assoc] at ht
      have hk : lt k (distance r (!i)) := TreeN.lt_of_add_lt_add_left ht
      have h' := second_leg r i a hd (Ne.symm (station_disjoint r i hd)) hk
      have he : portAt (station r (!i)) i k ≠ r.z := by
        intro e
        have q := undo r.z (!i) (distance r (!i))
        rw [Bool.not_not] at q
        change portAt (station r (!i)) i (distance r (!i)) = r.z at q
        rw [← q] at e
        exact TreeN.lt_irrefl _ (((there _ _).mp e) ▸ hk)
      rw [← TreeN.add_assoc]
      exact h'.2.1 _ (Ne.symm he)
    · have h' := joint_returning r i a hd h
      have q := h'.2.2 r.z
      rw [Bool.not_not] at q
      exact q
  · have hh := joint_outward r i a hd (TreeN.le_of_lt h)
    have he : portAt r.z i t ≠ station r i := fun e => TreeN.lt_irrefl _ (((there r.z i).mp e) ▸ h)
    have ho : portAt r.z i t ≠ station r (!i) := by
      intro e
      have q := congrArg (fun z => portAt z (!i) t) e
      rw [undo] at q
      change r.z = portAt (portAt r.z (!i) (distance r (!i))) (!i) t at q
      rw [address] at q
      exact hd (TreeN.eq_zero_of_add_eq_zero_left ((here r.z (!i) _).mp q.symm))
    have hr : Spot r (jointField r i a t) (portAt r.z i t) i a := by
      cases i
      · exact joint_pass r hh he ho
      · exact joint_pass r hh ho he
    exact hr.2.1 _ (fun e => TreeN.ne_zero_of_pos hp ((here _ _ _).mp e.symm))

theorem paired_first_return (i : Bool) (a b : F) (hd : distance r false ≠ o) (he : distance r true ≠ o)
    {t : TreeN} (hp : lt o t) (ht : L t (distance r i+distance r i)) :
    side (cell p r.c (pairedProbe r a b t) r.z) (!i) =
      if t=distance r i+distance r i then reversed i (if i then b else a) else 𝟘 := by
  have hn : distance r (!i) ≠ o := by cases i; exact he; exact hd
  have hm : distance r i ≠ o := by cases i; exact hd; exact he
  have hh : lt t (horizon r (!i)) := by rw [horizon_symm]; exact TreeN.lt_of_le_of_lt ht (first_inside r i hn)
  have hb := forward_blank r (!i) (if i then a else b) (by rw [Bool.not_not]; exact hm) hp hh
  have hr := joint_first_return r i (if i then b else a) hn ht
  rw [paired_read]
  cases i
  · simp only [Bool.not_false,Bool.false_eq_true,ite_false] at hr hb ⊢
    change jointOrigin r false a t + _ = _
    rw [hr,hb,add_zero]
  · simp only [Bool.not_true,ite_true] at hr hb ⊢
    change _ + jointOrigin r true b t = _
    rw [hr,hb,zero_add]

end CNNA.PaperERadar
