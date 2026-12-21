import Phase3_0251.CR270e0dabPairedRadiation
import Phase3_0251.CR270e0dabNullScreen

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent
namespace CNNA.PairedRadiation

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g
local notation "Y" => ffLateralOut p h
local notation "U" => cl104U p g c.k
local notation "T" => run p c b

open CNNA.NullScreen
local notation "K" => R175Coordinates

theorem next_ne (j : TreeN) : s j ≠ j := Ne.symm (TreeN.ne_of_lt (TreeN.lt_succ_self j))

def frame (j : TreeN) : R175Frame p :=
    ⟨X (s (s j)),Y (s (s j)),X (s j),Y (s j),
        ⟨cl104_gVV p g _,cl104_gVV p h _,rev_cross p c _ _⟩,
        ⟨cl104_gVV p g _,cl104_gVV p h _,rev_cross p c _ _⟩,
        cl104_gVVne p g _ _ (next_ne _),cross p c _ _,rev_cross p c _ _,cl104_gVVne p h _ _ (next_ne _)⟩

local notation "W" => frame p c
local notation "P" => r175Embed p
local notation "C" => r175Coords p

theorem pack (j : TreeN) (x : K) :
    P (W j) x = A p (write p c (s j) (x.y1,x.y2)) (write p c j (x.y3,x.y4)) := rfl

theorem step_sum (z w : V p) : T (A p z w) = A p (T z) (T w) := by
    unfold run
    rw [cl104_step_add p g c.k,cl104_step_add p h c.k]

theorem step_frame (j : TreeN) (x : K) :
    T (P (W j) x) = P (W (s j)) x := by
    rw [pack,step_sum,step_write,step_write,pack]

theorem frame_reads (j : TreeN) (z : V p) :
    C (W j) z = ⟨(atOut p c z (s j)).1,(atOut p c z (s j)).2,
        (atOut p c z j).1,(atOut p c z j).2⟩ := by
    apply Cliff.v4_ext <;> exact omegaHaarCompletion_pair_comm _ _ _

theorem step_coords (j : TreeN) (z : V p) :
    C (W (s j)) (T z) = C (W j) z := by
    rw [frame_reads,frame_reads,out_stream,out_stream]

def block (j : TreeN) (L : Lorentz) (z : V p) := P (W j) (L.run (C (W j) z))

theorem block_coordinates (j : TreeN) (L : Lorentz) (z : V p) :
    C (W j) (block p c j L z) = L.run (C (W j) z) :=
    r175Coords_embed p _ _

theorem block_comp (j : TreeN) (L M : Lorentz) (z : V p) :
    block p c j L (block p c j M z) = block p c j (L.comp M) z := by
    unfold block
    rw [r175Coords_embed]
    rfl

theorem block_metric (j : TreeN) (L : Lorentz) (z w : V p) :
    metric (C (W j) (block p c j L z)) (C (W j) (block p c j L w)) =
        metric (C (W j) z) (C (W j) w) := by
    rw [block_coordinates,block_coordinates,L.preserve]

theorem moving_covariance (j : TreeN) (L : Lorentz) (z : V p) :
    T (block p c j L z) = block p c (s j) L (T z) := by
    unfold block
    rw [step_frame,step_coords]

theorem pack_lift (j : TreeN) (a : F × F) :
    P (W j) (lift a).val = write p c j a := by
    rw [pack]
    simp only [lift,write,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,
        omegaHaarCompletion_zero_add]

theorem read_lift (j : TreeN) (a : F × F) :
    C (W j) (write p c j a) = (lift a).val := by
    rw [← pack_lift,r175Coords_embed]

theorem screen_action (j : TreeN) (L : Lorentz) (a : F × F) :
    ∃ x : Rep (L.run ray), x.val = C (W j) (block p c j L (write p c j a)) ∧
        NullScreen.put (L.run ray) x = NullScreen.map L ray (point a) := by
    refine ⟨act L ray _ rfl (lift a),?_,rfl⟩
    rw [block_coordinates,read_lift]
    rfl

theorem quarter_now (j : TreeN) (a : F × F) :
    block p c j quarter (write p c j a) = write p c j (-a.2,a.1) := by
    rw [block,read_lift,← pack_lift]
    rfl

def longitudinal (a : F × F) : K := ⟨a.1,a.2,𝟘,𝟘⟩

theorem pack_long (j : TreeN) (a : F × F) :
    P (W j) (longitudinal a) = write p c (s j) a := by
    rw [pack]
    simp only [longitudinal,write,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem quarter_later (j : TreeN) (a : F × F) :
    block p c j quarter (write p c (s j) a) = write p c (s j) a := by
    rw [block,← pack_long,r175Coords_embed]
    change P (W j) ⟨a.1,a.2,-𝟘,𝟘⟩ = _
    rw [neg_zero]
    rfl

def global_action (L : Lorentz) (D : V p → V p) : Prop :=
    ∀ (j : TreeN) (x : K), D (P (W j) x) = P (W j) (L.run x)

theorem overlap_test (L : Lorentz) (D : V p → V p) (hd : global_action p c L D)
    (j : TreeN) (a : F × F) :
    P (W j) (L.run (longitudinal a)) = P (W (s j)) (L.run (lift a).val) := by
    rw [← hd,← hd,pack_long,pack_lift]

theorem no_global_quarter : ¬ ∃ D, global_action p c quarter D := by
    rintro ⟨D,hd⟩
    have hh := overlap_test p c quarter D hd o (𝟙,𝟘)
    have h1 : quarter.run (longitudinal (𝟙,𝟘)) = longitudinal (𝟙,𝟘) := by
        apply Cliff.v4_ext <;> simp only [quarter,spin,longitudinal,neg_zero]
    have h2 : quarter.run (lift (𝟙,𝟘)).val = (lift (𝟘,𝟙)).val := by
        apply Cliff.v4_ext <;> simp only [quarter,spin,lift,neg_zero]
    rw [h1,h2,pack_long,pack_lift] at hh
    have he := congrArg (fun z => atOut p c z (s o)) hh
    rw [read_write,read_write] at he
    exact TreeR.zero_ne_one (congrArg Prod.snd he)

theorem no_global_boost (a d : F) (hs : a*a + -(d*d) = 𝟙) (hd : d ≠ 𝟘) :
    ¬ ∃ D, global_action p c (boost a d hs) D := by
    rintro ⟨D,hD⟩
    have hh := overlap_test p c (boost a d hs) D hD o (𝟙,𝟘)
    have h1 : (boost a d hs).run (longitudinal (𝟙,𝟘)) = longitudinal (a,d) := by
        apply Cliff.v4_ext <;> simp only [boost,axial,longitudinal,mul_one,mul_zero,add_zero]
    have h2 : (boost a d hs).run (lift (𝟙,𝟘)).val = (lift (𝟙,𝟘)).val := by
        apply Cliff.v4_ext <;> simp only [boost,axial,lift,mul_zero,add_zero]
    rw [h1,h2,pack_long,pack_lift] at hh
    have he := congrArg (fun z => atOut p c z (s o)) hh
    rw [read_write,read_write] at he
    exact hd (congrArg Prod.snd he)

end CNNA.PairedRadiation
