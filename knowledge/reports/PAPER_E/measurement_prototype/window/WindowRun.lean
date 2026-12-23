import WindowMachine
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFNativeBinary CNNA.PaperFOutletLimit
open CNNA.PaperFSibling CNNA.PaperFEventWindow CNNA.OmegaTerminalDecision
open CNNA.JointStep
namespace CNNA.PaperEWindow
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "J" => c109Half
local notation "U" => r173RotationOne
local notation "Ready" => ffDRPPhaseReady
local notation "Record" => ffDRPPhaseRecord

theorem series_energy (p : N) (g : FFLateralSite) (a k : F) (f : TreeN → F) (n : TreeN) :
    E p (series p g a k f n) = 𝟙+𝟙 := by
  induction n with
  | nil => exact ready_energy p g
  | cons h n ih =>
    cases h
    change E p (series p g a k f (s n)) = _
    rw [series_step,contact_energy,ih]

theorem series_live (p : N) (g : FFLateralSite) (a k : F) (f : TreeN → F) (n : TreeN) :
    Span p g True (series p g a k f n) := by
  induction n with
  | nil => exact .ready True.intro
  | cons h n ih =>
    cases h
    exact contact_span p g k (f n + -a) ih (fun q => Or.inl q)

theorem series_dark (p : N) (g : FFLateralSite) (a k : F) (f : TreeN → F)
    (h : ∀ n, k * (f n + -a) ≤ 𝟘) (m : TreeN) :
    series p g a k f m = Ready p g := by
  induction m with
  | nil => rfl
  | cons u m ih =>
    cases u
    change series p g a k f (s m) = _
    rw [series_step,ih,contact_ready _ _ _ _ (h m)]

theorem series_spent (p : N) (g : FFLateralSite) (a k : F) (f : TreeN → F)
    (n : TreeN) (h : 𝟙 ≤ k * (f n + -a)) (m : TreeN) (hm : TreeN.PathLE (s n) m) :
    Stored p g (series p g a k f m) := by
  obtain ⟨j,rfl⟩ := (TreeN.le_iff_exists_add (s n) m).1 hm
  clear hm
  induction j with
  | nil =>
    change Stored p g (series p g a k f (s n + o))
    rw [TreeN.add_zero,series_step]
    exact contact_span p g k _ (series_live p g a k f n) (fun _ => Or.inr h)
  | cons u j ih =>
    cases u
    change Stored p g (series p g a k f (s n + s j))
    rw [TreeN.add_succ,series_step]
    exact contact_span p g k _ ih (fun q => Or.inl q)

/-- Full left output and no new deposits at all future contacts,
    with the right bank unchanged even at unrelated earlier times.
    The left protected state can be a superposition of record ages. -/
def Discharged (p : N) (t : Setting) (b n : TreeN) : Prop :=
  (∀ m, TreeN.PathLE (s n) m →
     Stored p t.g (drive p t b (siblingPhase b) m).bankL ∧
     B p (Ready p t.g) (drive p t b (siblingPhase b) m).bankL = 𝟘 ∧
     lamp p t.g (drive p t b (siblingPhase b) m).bankL = 𝟙 ∧
     B p (Record p t.g (s o)) (drive p t b (siblingPhase b) (s m)).bankL = 𝟘) ∧
  ∀ r, (drive p t b (siblingPhase b) r).bankR = Ready p t.i ∧
       lamp p t.i (drive p t b (siblingPhase b) r).bankR = 𝟘

theorem discharged_of_margin (p : N) (t : Setting) (b n : TreeN)
    (ha : 𝟙 ≤ t.a + t.d) (hk : 𝟘 ≤ t.k) (hj : 𝟘 ≤ t.j)
    (hs : 𝟙 ≤ t.k * (leftRead b n + -t.a)) : Discharged p t b n := by
  constructor
  · intro m hm
    have hu := series_spent p t.g t.a t.k (leftRead b) n hs m hm
    rw [(series_model p t b (siblingPhase b) m).1,(series_model p t b (siblingPhase b) (s m)).1,
        series_step]
    exact ⟨hu,stored_orthogonal p t.g hu,
      stored_lamp p t.g hu (series_energy p t.g t.a t.k (leftRead b) m),
      stored_no_repeat p t.g _ _ hu⟩
  · intro r
    have hr := series_dark p t.i t.d t.j (rightRead b) (all_other_times ha hk hj hs) r
    have he : (drive p t b (siblingPhase b) r).bankR = Ready p t.i :=
      (series_model p t b (siblingPhase b) r).2.trans hr
    rw [he,lamp_ready]
    exact ⟨rfl,rfl⟩

/-- No measurement time is supplied to the update. A long observation
    window bounds when the result is guaranteed in this family of runs. -/
theorem running_exclusive (p : N) (t : Setting)
    (ha : 𝟙 ≤ t.a + t.d) (hk : 𝟘 ≤ t.k) (hj : 𝟘 ≤ t.j) (hm : Margin t.a t.k)
    (w : TreeN → TreeN) (hw : LongWindow w) :
    ∃ c, ∀ b, TreeN.PathLE c b → Discharged p t b (w b) := by
  obtain ⟨c,hc⟩ := eventually_saturated t.a t.k hm w hw
  exact ⟨c,fun b hb => discharged_of_margin p t b (w b) ha hk hj (TreeR.le_of_lt (hc b hb))⟩

def standard (g i : FFLateralSite) : Setting := ⟨g,i,J,J,ten,ten⟩

theorem running_cubic (p : N) (g i : FFLateralSite) :
    ∃ c, ∀ b, TreeN.PathLE c b → Discharged p (standard g i) b (cubicWindow b) :=
  running_exclusive p (standard g i) half_budget (TreeR.le_of_lt ten_pos)
    (TreeR.le_of_lt ten_pos) ten_margin cubicWindow cubic_long_window

/-- Removing the beat while retaining the same preparation, monitors
    and update leaves both banks ready. Both ledgers are strictly positive
    from the first emission. -/
theorem balanced_control (p : N) (g i : FFLateralSite) (b n : TreeN) :
    (drive p (standard g i) b U n).bankL = Ready p g ∧
    (drive p (standard g i) b U n).bankR = Ready p i ∧
    𝟘 < (drive p (standard g i) b U (s n)).L ∧
    𝟘 < (drive p (standard g i) b U (s n)).R := by
  have hb (m : TreeN) : book plus b U (prepare U) m < J := by
    have h := mixed_time_budget b U U r173Rotation_one_unit r173Rotation_one_unit m m
    obtain ⟨l,r⟩ := sampling b U r173Rotation_one_unit (prepare U)
      (quiet_prepare U) r173Rotation_one_unit m
    change book plus b U (prepare U) m = leftSum b U U m at l
    change book minus b U (prepare U) m = rightSum b U U m at r
    rw [← l,← r,← balanced_actual] at h
    exact (either_below half_budget h).elim id id
  have hc (m : TreeN) : book minus b U (prepare U) m < J := by
    rw [← balanced_actual]
    exact hb m
  have hu := TreeR.le_of_lt ten_pos
  obtain ⟨hl,hr⟩ := series_model p (standard g i) b U n
  obtain ⟨hp,hq,hw⟩ := persistent_two b U r173Rotation_one_unit n
  rw [hl,hr,(stream_book p (standard g i) b U (s n)).2.1,
     (stream_book p (standard g i) b U (s n)).2.2]
  exact ⟨series_dark p g J ten _ (fun m => inactive hu (TreeR.le_of_lt (hb m))) n,
    series_dark p i J ten _ (fun m => inactive hu (TreeR.le_of_lt (hc m))) n,
    TreeR.lt_of_lt_of_le hp hq,TreeR.lt_of_lt_of_le hp hw⟩

end CNNA.PaperEWindow
