import Phase3_0251.CR270e0dabContactRank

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
local notation "W" => frame p c
local notation "P" => r175Embed p
local notation "C" => r175Coords p
local notation "K" => R175Coordinates

def scale := r84C_sqrtR c109Half

theorem norm_scale : scale*scale + scale*scale = 𝟙 := by
    unfold scale
    rw [r84C_sqrtR_square _ (TreeR.le_of_lt c109_half_pos),c109_half_double]

def detail (a : F × F) : K := ⟨-(scale*a.1),-(scale*a.2),scale*a.1,scale*a.2⟩
def mean (a : F × F) : K := ⟨scale*a.1,scale*a.2,scale*a.1,scale*a.2⟩
def pulse (j : TreeN) (a : F × F) := P (W j) (detail a)
def low (j : TreeN) (a : F × F) := P (W j) (mean a)

theorem pulse_step (j : TreeN) (a : F × F) :
    T (pulse p c j a) = pulse p c (s j) a ∧ T (low p c j a) = low p c (s j) a :=
    ⟨step_frame p c b j _,step_frame p c b j _⟩

theorem pulse_values (j : TreeN) (a : F × F) :
    atOut p c (pulse p c j a) j = (scale*a.1,scale*a.2) ∧
    atOut p c (pulse p c j a) (s j) = (-(scale*a.1),-(scale*a.2)) := by
    have hh := r175Coords_embed p (W j) (detail a)
    rw [frame_reads] at hh
    exact ⟨Prod.ext (congrArg Cliff.V4.y3 hh) (congrArg Cliff.V4.y4 hh),
        Prod.ext (congrArg Cliff.V4.y1 hh) (congrArg Cliff.V4.y2 hh)⟩

theorem pulse_support (i j : TreeN) (hi : i ≠ j) (hs : i ≠ s j) (a : F × F) :
    atOut p c (pulse p c j a) i = (𝟘,𝟘) := by
    have add (x y : V p) : atOut p c (A p x y) i =
        ((atOut p c x i).1+(atOut p c y i).1,(atOut p c x i).2+(atOut p c y i).2) := by
        simp only [atOut,omegaHaarCompletion_pair_add_right]
    rw [pulse,pack,add,read_other p c hs,read_other p c hi]
    dsimp only
    rw [add_zero]

theorem separated_pulses (i j : TreeN) (hi : i ≠ j) (hs : i ≠ s j) (ht : s i ≠ j)
    (a d : F × F) : B p (pulse p c i a) (pulse p c j d) = 𝟘 := by
    have hu : s i ≠ s j := fun e => hi (TreeN.succ_injective e)
    rw [pulse,pulse,pack,pack,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        cross_time p c hu,cross_time p c ht,cross_time p c hs,cross_time p c hi,add_zero,add_zero]

private theorem isometry (x y u v : F) :
    scale*x*(scale*u) + scale*y*(scale*v) + (scale*x*(scale*u) + scale*y*(scale*v)) = x*u+y*v := by
    have eq (m n : F) : scale*m*(scale*n) = scale*scale*(m*n) := by
        rw [mul_assoc,mul_left_comm m,← mul_assoc]
    rw [eq,eq,← left_distrib,← right_distrib,norm_scale,one_mul]

theorem packet_gram (j : TreeN) (a d : F × F) :
    B p (pulse p c j a) (pulse p c j d) = a.1*d.1 + a.2*d.2 ∧
    B p (low p c j a) (low p c j d) = a.1*d.1 + a.2*d.2 ∧
    B p (pulse p c j a) (low p c j d) = 𝟘 := by
    simp only [pulse,low,r175Embed_dot,r175Coords_embed,r175Dot,mean,detail,neg_mul_neg]
    rw [mul_neg,mul_neg]
    rw [isometry,← neg_add,neg_add_cancel,mul_comm d.1 a.1,mul_comm d.2 a.2]
    exact ⟨rfl,rfl,rfl⟩

def encode (z : V p) := (HaarScreen.readX p z,HaarScreen.readY p z)
def launch (z : V p) := seed p c b (encode p z)

theorem launch_pair (x y : F) :
    T (launch p c b (HaarScreen.put p x y)) = write p c o (x,y) := by
    rw [launch,birth,encode,(HaarScreen.read_put p x y).1,(HaarScreen.read_put p x y).2]

theorem launch_metric (x y u v : F) :
    B p (launch p c b (HaarScreen.put p x y)) (launch p c b (HaarScreen.put p u v)) =
        B p (HaarScreen.put p x y) (HaarScreen.put p u v) := by
    rw [← preserved_pair p c b,launch_pair,launch_pair,gram,HaarScreen.gram]

def view (L : Lorentz) (z : V p) (j : TreeN) :=
    NullScreen.map L ray (point (atOut p c z j))

theorem view_stream (L : Lorentz) (z : V p) (j : TreeN) :
    view p c L (T z) (s j) = view p c L z j := by
    rw [view,view,out_stream]

theorem view_comp (L M : Lorentz) (z : V p) (j : TreeN) :
    view p c (L.comp M) z j = NullScreen.map L (M.run ray) (view p c M z j) :=
    map_comp L M ray _

theorem packet_screen (L : Lorentz) (x y u v : F) (j : TreeN) :
    pair (L.run ray) (view p c L (T (launch p c b (HaarScreen.put p x y))) o)
        (view p c L (T (launch p c b (HaarScreen.put p u v))) o) =
            B p (pulse p c j (x,y)) (pulse p c j (u,v)) := by
    rw [launch_pair,launch_pair,view,view,read_write,read_write,pair_map,pair_point,
        (packet_gram p c j _ _).1]

theorem reaches_screen (L : Lorentz) (w : Screen (L.run ray)) :
    ∃ z, (∀ j, atOut p c z j = (𝟘,𝟘)) ∧ view p c L (T z) o = w ∧
        B p z z = pair (L.run ray) w w := by
    let a := NullScreen.read (unmap L ray w)
    have htarget : NullScreen.map L ray (point a) = w := (image_chart L).2.1 w
    refine ⟨seed p c b a,seed_blank p c b a,?_,?_⟩
    · rw [view,birth,read_write,htarget]
    · rw [seed_energy,← htarget,pair_map,pair_point]

theorem all_rays (k : K) (hn : metric k k = 𝟘) (hp : 𝟘 < k.y1) :
    ∃ (L : Lorentz) (hl : L.run ray = k), ∀ w : Screen k, ∃ z,
    (∀ j, atOut p c z j = (𝟘,𝟘)) ∧ move L ray k hl (point (atOut p c (T z) o)) = w ∧
        B p z z = pair k w w := by
    obtain ⟨L,hl⟩ := reaches k hn hp
    subst k
    exact ⟨L,rfl,reaches_screen p c b L⟩

theorem cycle_matches (x y : F) :
    let a := StarCompression.visible p TreeN.one (HaarScreen.oriented (HaarScreen.modes x y))
    T (launch p c b a) = block p c o quarter (T (launch p c b (HaarScreen.put p x y))) := by
    dsimp only
    rw [HaarScreen.oriented_put,launch_pair,launch_pair,quarter_now]

end CNNA.PairedRadiation
