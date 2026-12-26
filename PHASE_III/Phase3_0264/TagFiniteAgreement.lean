import Phase3_0264.ContactSelection
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm CNNA.OmegaCellTreeN CNNA.ContactTreeN CNNA.TagTransport
open CNNA.TagDependence CNNA.TagWindows
namespace CNNA.TagFiniteAgreement
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "rad" => TreeZ.absN
local infix:50 " ≤ₚ " => TreeN.PathLE
local notation "tri" => s (s (s o))
variable (p : N) (c : Site)

theorem center_bound {w : TreeN} {j : TreeZ} {n : TreeN} (h : Bound w j n) :
        rad (stride j) ≤ₚ w := TreeN.le_trans (TreeN.le_add _ _) (bound_control h)

theorem origins {w : TreeN} {j : TreeZ} {n : TreeN} (h : Bound w j n) :
        rad (stride (walkR j n)) ≤ₚ w ∧ rad (stride (walkL j n)) ≤ₚ w := by
    induction n generalizing j with
    | nil =>
      change rad (stride (walkR j o)) ≤ₚ w ∧ rad (stride (walkL j o)) ≤ₚ w
      rw [walkR_zero,walkL_zero]
      exact ⟨center_bound h,center_bound h⟩
    | cons d n ih =>
      cases d
      change rad (stride (walkR j (s n))) ≤ₚ w ∧ rad (stride (walkL j (s n))) ≤ₚ w
      rw [walkR_succ,walkL_succ]
      exact ⟨(ih (bound_prev h)).1,(ih (bound_next h)).2⟩

theorem tag_origins {w : TreeN} {j : TreeZ} (h : Bound w j o) :
        rad (next (stride j)) ≤ₚ w ∧ rad (next2 (stride j)) ≤ₚ w := by
    unfold Bound at h
    rw [TreeN.mul_zero,TreeN.add_zero] at h
    exact ⟨TreeN.le_trans (tag_pad j).1 h,TreeN.le_trans (tag_pad j).2 h⟩

def CellAgreement (w : TreeN) (x y : H p) : Prop :=
    ∀ i, rad i ≤ₚ w → cell p c x i = cell p c y i

def GridAgreement (w : TreeN) (L K : List TreeZ) : Prop :=
    ∀ j, rad (stride j) ≤ₚ w → (j ∈ L ↔ j ∈ K)

theorem product_agreement (w : TreeN) (x y : H p) (j : TreeZ) (n : TreeN)
        (hb : Bound w j n) (h : CellAgreement p c w x y) :
        inputProduct p c x j n = inputProduct p c y j n := by
    obtain ⟨hr,hl⟩ := origins hb
    unfold inputProduct
    rw [h _ hr,h _ hl]

theorem controls_agree (w : TreeN) (L K : List TreeZ) (x y : H p) (j : TreeZ) (n : TreeN)
        (hb : Bound w j n) (h : CellAgreement p c w x y) (hg : GridAgreement w L K) :
        SameControl p c w L K x y j n :=
    ⟨hg j (center_bound hb),fun _ => ⟨bound_control hb,product_agreement p c w x y j n hb h⟩⟩

theorem right_inputs (w : TreeN) (L K : List TreeZ) (x y : H p) (j : TreeZ) (n : TreeN)
        (hb : Bound w j n) (h : CellAgreement p c w x y) (hg : GridAgreement w L K) :
        RightInputs p c w L K x y j n := by
    induction n generalizing j with
    | nil =>
      obtain ⟨h₁,h₂⟩ := tag_origins hb
      change rtag p c (stride j) x = rtag p c (stride j) y
      unfold rtag
      rw [h _ h₁,h _ h₂]
    | cons d n ih =>
      cases d
      have hp := bound_prev hb
      exact ⟨TagWindows.bound_step hb,controls_agree p c w L K x y _ n hp h hg,ih _ hp⟩

theorem left_inputs (w : TreeN) (L K : List TreeZ) (x y : H p) (j : TreeZ) (n : TreeN)
        (hb : Bound w j n) (h : CellAgreement p c w x y) (hg : GridAgreement w L K) :
        LeftInputs p c w L K x y j n := by
    induction n generalizing j with
    | nil =>
      obtain ⟨h₁,h₂⟩ := tag_origins hb
      change ltag p c (stride j) x = ltag p c (stride j) y
      unfold ltag
      rw [h _ h₁,h _ h₂]
    | cons d n ih =>
      cases d
      have hp := bound_next hb
      exact ⟨TagWindows.bound_step hb,controls_agree p c w L K x y _ n hp h hg,ih _ hp⟩

theorem exterior_independent (w : TreeN) (L K : List TreeZ) (hL : L.Nodup) (hK : K.Nodup)
        (x y : H p) (j : TreeZ) (n : TreeN) (hb : Bound w j n)
        (h : CellAgreement p c w x y) (hg : GridAgreement w L K) :
        rtag p c (stride j) (run p c w L x n) = rtag p c (stride j) (run p c w K y n) ∧
        ltag p c (stride j) (run p c w L x n) = ltag p c (stride j) (run p c w K y n) :=
    ⟨right_exact_domain p c w L K hL hK x y j n (right_inputs p c w L K x y j n hb h hg),
     left_exact_domain p c w L K hL hK x y j n (left_inputs p c w L K x y j n hb h hg)⟩

theorem bound_mono {w v : TreeN} {j : TreeZ} {n : TreeN} (h : Bound w j n) (hw : w ≤ₚ v) :
        Bound v j n := TreeN.le_trans h hw

theorem turn_window (w v : TreeN) (L : List TreeZ) (x : H p) (j : TreeZ) (n : TreeN)
        (hw : Bound w j n) (hv : w ≤ₚ v) :
        atTurn p c L j (run p c w L x n) = atTurn p c L j (run p c v L x n) := by
    unfold atTurn
    by_cases h : j ∈ L
    · rw [ite_eq_left h,ite_eq_left h,
          trigger p c w L x n j (bound_control hw),
          trigger p c v L x n j (bound_control (bound_mono hw hv))]
    · rw [ite_eq_right h,ite_eq_right h]

theorem right_window (w v : TreeN) (L : List TreeZ) (hL : L.Nodup) (x : H p)
        (j : TreeZ) (n : TreeN) (hb : Bound w j n) (hv : w ≤ₚ v) :
        rtag p c (stride j) (run p c w L x n) = rtag p c (stride j) (run p c v L x n) := by
    induction n generalizing j with
    | nil => rfl
    | cons d n ih =>
      cases d
      have hp := bound_prev hb
      rw [run,run,right_step p c w L hL _ j (TagWindows.bound_step hb),
          right_step p c v L hL _ j (TagWindows.bound_step (bound_mono hb hv)),
          turn_window p c w v L x _ n hp hv,ih _ hp]

theorem left_window (w v : TreeN) (L : List TreeZ) (hL : L.Nodup) (x : H p)
        (j : TreeZ) (n : TreeN) (hb : Bound w j n) (hv : w ≤ₚ v) :
        ltag p c (stride j) (run p c w L x n) = ltag p c (stride j) (run p c v L x n) := by
    induction n generalizing j with
    | nil => rfl
    | cons d n ih =>
      cases d
      have hp := bound_next hb
      rw [run,run,left_step p c w L hL _ j (TagWindows.bound_step hb),
          left_step p c v L hL _ j (TagWindows.bound_step (bound_mono hb hv)),
          turn_window p c w v L x _ n hp hv,ih _ hp]

end CNNA.TagFiniteAgreement
