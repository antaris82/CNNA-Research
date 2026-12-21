import Phase3_0253.CR5901637bMemoryWitness

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance
open CNNA.FeedbackLaw CNNA.MemoryGeometry CNNA.WeightedPair CNNA.MemoryLaw

namespace CNNA.MovingFrame

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "U" => cl104U p g c.k
local notation "W" => spare p c
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "r" => (a*a)
local notation "κ" => (t*(a+a))
local notation "σ" => (t*(q*q))
local notation "J" => MemoryGeometry.flip p c b t
variable (weak : Bool)
local notation "F" => drive p c b t weak
local notation "D" => cnnaMemory_iter p F

def embed (n : TreeN) (v : C) := r169Frame p (D n U) (D n W) v.1 v.2
def member (n : TreeN) (x : V p) := r171FrameMember p (D n U) (D n W) x

local notation "E" => embed p c b t weak
local notation "M" => member p c b t weak

theorem iter_pair (ht : (𝟙+r)*t=𝟙) (n : TreeN) (x y : V p) :
    B p (D n x) (D n y) = B p x y := by
    induction n with
    | nil => rfl
    | cons e n ih =>
        rw [cnnaMemory_iter,cnnaMemory_iter,MemoryLaw.pair p c b t ht,ih]

theorem iter_injective (ht : (𝟙+r)*t=𝟙) (n : TreeN) (x y : V p)
    (he : D n x = D n y) : x = y := by
    induction n with
    | nil => exact he
    | cons e n ih =>
        apply ih
        have hh := congrArg (MemoryLaw.inverse p c b t weak) he
        rw [cnnaMemory_iter,cnnaMemory_iter,(reversible p c b t ht weak _).1,
            (reversible p c b t ht weak _).1] at hh
        exact hh

theorem orthonormal (ht : (𝟙+r)*t=𝟙) (n : TreeN) :
    r170OrthonormalFrame p (D n U) (D n W) :=
    ⟨(iter_pair p c b t weak ht n U U).trans (cl104_gUU p g c.k),
     (iter_pair p c b t weak ht n W W).trans (spare_unit p c),
     (iter_pair p c b t weak ht n W U).trans (spare_bank p c)⟩

theorem transport (n : TreeN) (v : C) : F (E n v) = E (s n) v := by
    unfold embed r169Frame
    rw [linear_add,linear_scale,linear_scale]
    rfl

theorem reverse_transport (ht : (𝟙+r)*t=𝟙) (n : TreeN) (v : C) :
    MemoryLaw.inverse p c b t weak (E (s n) v) = E n v := by
    rw [← transport,(reversible p c b t ht weak _).1]

theorem advance (m n : TreeN) (v : C) : D m (E n v) = E (m+n) v := by
    induction m with
    | nil => change E n v = E (o+n) v; rw [TreeN.zero_add]
    | cons e m ih =>
        cases e
        change F (D m (E n v)) = E (s m+n) v
        rw [ih,TreeN.succ_add,transport]

theorem injective (ht : (𝟙+r)*t=𝟙) (n : TreeN) (u v : C) (he : E n u = E n v) :
    u = v := by
    have hh := orthonormal p c b t weak ht n
    have hn : (𝟙 : K) ≠ 𝟘 := r171Positive_ne_zero _ zero_lt_one
    obtain ⟨hx,hy⟩ := r169Frame_injective p _ _ 𝟙 𝟙 hn hn hh.1 hh.2.1 hh.2.2 _ _ _ _ he
    exact Prod.ext hx hy

theorem stream (ht : (𝟙+r)*t=𝟙) (x : V p) (j : TreeN) :
    atOut p c (F x) (s j) = atOut p c x j := by
    have hh (v : C) := MemoryLaw.pair p c b t ht weak (write p c j v) x
    have eq (v : C) := hh v
    have h₁ := eq (𝟙,𝟘)
    have h₂ := eq (𝟘,𝟙)
    simp only [fly,read_pair,zero_mul,one_mul,zero_add,add_zero] at h₁ h₂
    exact Prod.ext h₁ h₂

theorem read_after_select (x : V p) (j : TreeN) :
    atOut p c (select p c b t weak x) j = atOut p c x j := by
    cases weak
    · rfl
    · have hy : B p (ffLateralOut p h (s j)) U = 𝟘 := cl104_gVU p h c.k c.lo _
      change atOut p c (J x) j = _
      simp only [atOut,MemoryGeometry.flip,ffOutletRankReflection,normFlip,
          omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_add_right,cl104_gVU p g c.k c.ko,hy,
          x_spare,y_spare,mul_zero,add_zero,neg_zero]

theorem silent (j : TreeN) (v : C) :
    atOut p c (E o v) j = (𝟘,𝟘) := by
    have hy : B p (ffLateralOut p h (s j)) U = 𝟘 := cl104_gVU p h c.k c.lo _
    change atOut p c (r169Frame p U W v.1 v.2) j = _
    simp only [atOut,r169Frame_pair_right,cl104_gVU p g c.k c.ko,hy,x_spare,y_spare,mul_zero,add_zero]

theorem fresh (v : C) : atOut p c (E (s o) v) o = P (q,a*q) v := by
    have hy : B p (ffLateralOut p h (s o)) U = 𝟘 := cl104_gVU p h c.k c.lo _
    change atOut p c (r169Frame p (F U) (F W) v.1 v.2) o = _
    have left : atOut p c (F U) o = (q,a*q) := by
        rw [drive,correct,read_after_select,leak_bank,bank_split]
        simp only [atOut,write,shape,Bool.false_eq_true,ite_false,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,cl104_gVU p g c.k c.ko,hy,
            cl104_gVV,cross,rev_cross,mul_zero,mul_one,zero_add,add_zero]
    have right : atOut p c (F W) o = (-(a*q),q) := by
        rw [drive,correct,read_after_select,leak_spare]
        simp only [atOut,write,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            x_spare,y_spare,cl104_gVV,cross,rev_cross,mul_zero,mul_one,zero_add,add_zero]
    have h₁ : B p (ffLateralOut p g (s o)) (F U) = q := congrArg Prod.fst left
    have h₂ : B p (ffLateralOut p h (s o)) (F U) = a*q := congrArg Prod.snd left
    have h₃ : B p (ffLateralOut p g (s o)) (F W) = -(a*q) := congrArg Prod.fst right
    have h₄ : B p (ffLateralOut p h (s o)) (F W) = q := congrArg Prod.snd right
    simp only [atOut,r169Frame_pair_right,h₁,h₂,h₃,h₄,r173RotationMul,mul_neg]
    rw [mul_comm v.1 q,mul_comm v.2 (a*q),mul_comm v.1 (a*q),mul_comm v.2 q]

theorem oldest (ht : (𝟙+r)*t=𝟙) (n : TreeN) (v : C) :
    atOut p c (E (s n) v) n = P (q,a*q) v := by
    induction n with
    | nil => exact fresh p c b t weak v
    | cons e n ih =>
        cases e
        change atOut p c (E (s (s n)) v) (s n) = _
        rw [← transport,stream p c b t weak ht,ih]

theorem no_return (ht : (𝟙+r)*t=𝟙) (i n : TreeN) (u v : C)
    (he : E (i+s n) u = E i v) : u = (𝟘,𝟘) := by
    have hh : D i (E (s n) u) = D i (E o v) := by
        rw [advance,advance,TreeN.add_zero,he]
    have hn : ((q,a*q) : C) ≠ (𝟘,𝟘) := fun hq => cl104_beta_ne_zero b (congrArg Prod.fst hq)
    have hz := iter_injective p c b t weak ht i _ _ hh
    apply LoopCharacters.cancel_sample _ _ _ hn
    rw [r173Rotation_mul_comm,← oldest p c b t weak ht n,hz,silent]
    simp only [r173RotationMul,zero_mul,neg_zero,add_zero]

theorem intersection (ht : (𝟙+r)*t=𝟙) (i n : TreeN) (x : V p)
    (hx : M i x) (hy : M n x) (hne : i ≠ n) : x = Z p := by
    have aux (m k : TreeN) (hm : M m x) (hk : M k x)
        (hl : TreeN.PathLE m k) (hn : m ≠ k) : x = Z p := by
        obtain ⟨j,rfl⟩ := (TreeN.le_iff_exists_add m k).1 hl
        cases j with
        | nil =>
            exact False.elim (hn (TreeN.add_zero m).symm)
        | cons e j =>
            cases e
            obtain ⟨u,v,hh⟩ := hk
            obtain ⟨y,z,hz⟩ := hm
            have he : x = E (m+s j) (u,v) := hh
            have hu := no_return p c b t weak ht m j (u,v) (y,z) (hh.symm.trans hz)
            rw [he,hu]
            simp only [embed,r169Frame,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    rcases TreeN.le_total i n with hl|hl
    · exact aux i n hx hy hl hne
    · exact aux n i hy hx hl (Ne.symm hne)

theorem no_rechart (ht : (𝟙+r)*t=𝟙) (i n : TreeN) (x y : V p)
    (hf : r170OrthonormalFrame p x y) (hi : M i x) (hn : M n x) : i = n := by
    rcases TreeN.le_total i n with h₁|h₁
    · apply TreeN.le_antisymm h₁
      apply TreeN.le_of_not_lt
      intro hl
      have hh := hf.1
      rw [intersection p c b t weak ht i n x hi hn (TreeN.ne_of_lt hl),
          omegaHaarCompletion_pair_zero_left] at hh
      exact r171Positive_ne_zero _ zero_lt_one hh.symm
    · apply TreeN.le_antisymm _ h₁
      apply TreeN.le_of_not_lt
      intro hl
      have hh := hf.1
      rw [intersection p c b t weak ht n i x hn hi (TreeN.ne_of_lt hl),
          omegaHaarCompletion_pair_zero_left] at hh
      exact r171Positive_ne_zero _ zero_lt_one hh.symm

inductive Walk : TreeN → TreeN → V p → V p → Prop where
    | stay (n : TreeN) (x : V p) : Walk n n x x
    | next (n : TreeN) (x : V p) : Walk n (s n) x (F x)
    | prev (n : TreeN) (x : V p) : Walk (s n) n x (MemoryLaw.inverse p c b t weak x)
    | join {i j k : TreeN} {x y z : V p} : Walk i j x y → Walk j k y z → Walk i k x z

theorem parallel (ht : (𝟙+r)*t=𝟙) {i j : TreeN} {x y : V p}
    (hw : Walk p c b t weak i j x y) (v : C) (hx : x = E i v) : y = E j v := by
    induction hw with
    | stay => exact hx
    | next => rw [hx,transport]
    | prev => rw [hx,reverse_transport p c b t weak ht]
    | join _ _ ih₁ ih₂ => exact ih₂ (ih₁ hx)

theorem flat (ht : (𝟙+r)*t=𝟙) {i : TreeN} {x y : V p}
    (hw : Walk p c b t weak i i x y) (hx : M i x) : y = x := by
    obtain ⟨v,w,he⟩ := hx
    exact (parallel p c b t weak ht hw (v,w) he).trans he.symm

theorem spare_flip (ht : (𝟙+r)*t=𝟙) :
    B p U (J W) = σ ∧ B p W (J W) = -κ := by
    have hu : B p U (J W) = B p (J U) W := by
        have hh := ff_outlet_rank_pair p t (normFlip p c b) (J U) W (flip_norm p c b t ht)
        unfold MemoryGeometry.flip at hh
        rw [ff_outlet_rank_involutive p t _ U (flip_norm p c b t ht)] at hh
        exact hh
    rw [flip_bank p c b t ht] at hu
    change B p U (J W) = B p (A p (S p κ U) (S p σ W)) W at hu
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,bank_spare,spare_unit,mul_zero,zero_add,mul_one] at hu
    have hw := ff_outlet_rank_pair p t (normFlip p c b) U W (flip_norm p c b t ht)
    change B p (J U) (J W) = B p U W at hw
    rw [flip_bank p c b t ht,bank_spare] at hw
    change B p (A p (S p κ U) (S p σ W)) (J W) = 𝟘 at hw
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,hu,mul_comm κ σ,← left_distrib] at hw
    have h₀ := TreeR.eq_zero_of_mul_eq_zero_of_ne (BankPath.sine_ne b t ht) hw
    exact ⟨hu,add_left_cancel (h₀.trans (add_neg_cancel κ).symm)⟩

theorem bank_column (ht : (𝟙+r)*t=𝟙) :
    B p U (F U) = r*(if weak then κ else 𝟙) ∧
    B p W (F U) = r*(if weak then σ else 𝟘) := by
    have hh := amplitude p c b t ht weak false (s o)
    rw [cl104_pow_succ,show cl104Pow r o = 𝟙 from rfl,mul_one] at hh
    cases weak <;> exact hh

theorem spare_column (ht : (𝟙+r)*t=𝟙) :
    B p U (F W) = r*(if weak then σ else 𝟘) ∧
    B p W (F W) = r*(if weak then -κ else 𝟙) := by
    rw [drive,correct,leak_spare]
    have hw := bank_write p c o (-(a*q),q)
    cases weak
    · simp only [select,Bool.false_eq_true,ite_false]
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
          bank_spare,spare_unit,hw.1,hw.2,add_zero,add_zero]
      exact ⟨rfl,rfl⟩
    · have hJ : J (write p c o (-(a*q),q)) = _ :=
          select_write p c b t true o (-(a*q),q)
      have hd : select p c b t true (A p (S p r W) (write p c o (-(a*q),q))) =
          A p (S p r (J W)) (write p c o (-(a*q),q)) := by
          simp only [select,ite_true]
          unfold MemoryGeometry.flip at hJ ⊢
          rw [ff_outlet_rank_add,ff_outlet_rank_scale,hJ]
      rw [hd,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
          (spare_flip p c b t ht).1,(spare_flip p c b t ht).2,hw.1,hw.2,add_zero,add_zero]
      exact ⟨rfl,rfl⟩

def compression (v : C) : C := if weak then P (κ,σ) (r173RotationInv v) else v

theorem compressed (ht : (𝟙+r)*t=𝟙) (v : C) :
    (B p U (E (s o) v),B p W (E (s o) v)) = P (r,𝟘) (compression b t weak v) := by
    change (B p U (r169Frame p (F U) (F W) v.1 v.2),
        B p W (r169Frame p (F U) (F W) v.1 v.2)) = _
    rw [r169Frame_pair_right,r169Frame_pair_right,
        (bank_column p c b t weak ht).1,(bank_column p c b t weak ht).2,
        (spare_column p c b t weak ht).1,(spare_column p c b t weak ht).2]
    cases weak
    · simp only [compression,Bool.false_eq_true,ite_false,r173RotationMul,mul_one,mul_zero,
          zero_mul,neg_zero,add_zero,zero_add]
      rw [mul_comm v.1,mul_comm v.2]
    · simp only [compression,ite_true,r173RotationMul,r173RotationInv,mul_neg,neg_neg,
          zero_mul,neg_zero,add_zero,zero_add]
      rw [left_distrib r,left_distrib r,mul_neg]
      rw [mul_comm v.1 (r*κ),mul_comm v.2 (r*σ),mul_comm v.1 (r*σ),mul_comm v.2 (r*κ),
          mul_assoc r κ,mul_assoc r σ,mul_assoc r σ,mul_assoc r κ]

theorem adjacent (ht : (𝟙+r)*t=𝟙) (n : TreeN) (v : C) :
    (B p (D n U) (E (s n) v),B p (D n W) (E (s n) v)) =
    P (r,𝟘) (compression b t weak v) := by
    have hh := advance p c b t weak n (s o) v
    rw [TreeN.add_succ,TreeN.add_zero] at hh
    rw [← hh,iter_pair p c b t weak ht,iter_pair p c b t weak ht,compressed p c b t weak ht]

local notation "bar" => r173RotationInv
local notation "R" => BankPath.readBank p c
local notation "one" => r173RotationOne

theorem read_rotated (H : R165Endo p) (hH : ∀ x y, B p (H x) (H y) = B p x y)
    (u : C) (hu : r173RotationUnit u)
    (hm : ∀ v : C, H (E o v) = E o (P u v)) (x : V p) :
    R (H x) = P u (R x) := by
    have he (v : C) : H (E o (P (bar u) v)) = E o v := by
        rw [hm,← r173Rotation_mul_assoc,r173Rotation_mul_inv _ hu,
            r173Rotation_mul_comm,r173Rotation_mul_one]
    have h₁ := hH (E o (P (bar u) one)) x
    have h₂ := hH (E o (P (bar u) (𝟘,𝟙))) x
    rw [he,r173Rotation_mul_one] at h₁
    rw [he] at h₂
    change B p (r169Frame p U W 𝟙 𝟘) (H x) =
        B p (r169Frame p U W (bar u).1 (bar u).2) x at h₁
    change B p (r169Frame p U W 𝟘 𝟙) (H x) =
        B p (r169Frame p U W (P (bar u) (𝟘,𝟙)).1 (P (bar u) (𝟘,𝟙)).2) x at h₂
    rw [r169Frame_first,r169Frame_pair_left] at h₁
    rw [r169Frame_second,r169Frame_pair_left] at h₂
    simp only [r173RotationInv,r173RotationMul,mul_zero,mul_one,zero_add,neg_neg,neg_mul] at h₁ h₂
    exact Prod.ext h₁ h₂

theorem conjugates (u v : C) :
    compression b t true (P u v) = P (bar u) (compression b t true v) := by
    simp only [compression,ite_true,LoopCharacters.conjugate_product]
    rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm (κ,σ) (bar u),r173Rotation_mul_assoc]

local notation "Ea" => embed p c b t true
local notation "Fa" => drive p c b t true

theorem alternating_rigid (ht : (𝟙+r)*t=𝟙) (H : R165Endo p)
    (hH : ∀ x y, B p (H x) (H y) = B p x y)
    (u : C) (hu : r173RotationUnit u)
    (hm : ∀ v : C, H (Ea o v) = Ea o (P u v))
    (hf : H (Fa U) = Fa (H U)) : u = bar u := by
    have he : Ea o one = U := r169Frame_first p U W
    have h₁ : H (Ea (s o) one) = Ea (s o) (P u one) := by
        rw [← transport,← transport p c b t true o (P u one),← hm,he,hf]
    have h₂ := read_rotated p c b t true H hH u hu hm (Ea (s o) one)
    rw [h₁,BankPath.readBank,BankPath.readBank,compressed p c b t true ht,
        compressed p c b t true ht,conjugates,
        ← r173Rotation_mul_assoc (r,𝟘) (bar u),r173Rotation_mul_comm (r,𝟘) (bar u),
        r173Rotation_mul_assoc] at h₂
    have h₃ : compression b t true one = (κ,σ) := by
        have hi : bar one = one := by
            simp only [r173RotationInv,r173RotationOne,neg_zero]
        simp only [compression,ite_true,hi,r173Rotation_mul_one]
    rw [h₃] at h₂
    apply LoopCharacters.cancel_sample _ _ _ _ h₂.symm
    intro hz
    have hy : 𝟘*κ + r*σ = 𝟘 := congrArg Prod.snd hz
    rw [zero_mul,zero_add] at hy
    have hn : 𝟘 < r := (PaperFNativeSampling.native_outlet_survival_interval b).1
    exact TreeR.mul_ne_zero' (r171Positive_ne_zero _ hn) (BankPath.sine_ne b t ht) hy

def Extends (u : C) : Prop :=
    ∃ H : R165Endo p, (∀ x y, B p (H x) (H y) = B p x y) ∧
        (∀ v : C, H (Ea o v) = Ea o (P u v)) ∧ H (Fa U) = Fa (H U)

theorem marked_obstruction (ht : (𝟙+r)*t=𝟙) (v : N) (k : TreeN) (m : r173Marking k) :
    ∃ (L R₀ : V p) (H G : R165Endo p) (u w : C),
        r170OrthonormalFrame p L R₀ ∧
        (∀ x, r171FrameMember p L R₀ x ↔ r173MarkingMember p v k m x) ∧
        r173Holonomy p v k m H ∧ r173Holonomy p v k m G ∧
        r173RotationUnit u ∧ r173RotationUnit w ∧
        LoopCharacters.Implements p L R₀ H u ∧ LoopCharacters.Implements p L R₀ G w ∧
        (u,w) ≠ (bar u,bar w) ∧
        ¬ (Extends p c b t u ∧ Extends p c b t w) := by
    obtain ⟨L,R₀,H,G,u,w,hf,hm,hH,hG,hu,hw,hU,hW,_,_,_,hd⟩ :=
        LoopCharacters.distinguished_characters p v k m
    refine ⟨L,R₀,H,G,u,w,hf,hm,hH,hG,hu,hw,hU,hW,hd,?_⟩
    rintro ⟨⟨f,hf₁,hf₂,hf₃⟩,⟨l,hl₁,hl₂,hl₃⟩⟩
    exact hd (Prod.ext (alternating_rigid p c b t ht f hf₁ u hu hf₂ hf₃)
        (alternating_rigid p c b t ht l hl₁ w hw hl₂ hl₃))

def twist (u : C) : C := if weak then bar u else u

theorem intertwines (u v : C) :
    compression b t weak (P u v) = P (twist weak u) (compression b t weak v) := by
    cases weak
    · rfl
    · exact conjugates b t u v

def Link (n : TreeN) (u v : C) : Prop :=
    ∀ x y, B p (E n (P u x)) (E (s n) (P v y)) = B p (E n x) (E (s n) y)

theorem translate_link (n : TreeN) (u v : C) (ht : (𝟙+r)*t=𝟙) :
    Link p c b t weak n u v ↔ Link p c b t weak o u v := by
    have hh (x y : C) : B p (E n x) (E (s n) y) = B p (E o x) (E (s o) y) := by
        have he := iter_pair p c b t weak ht n (E o x) (E (s o) y)
        rw [advance,advance,TreeN.add_succ,TreeN.add_zero] at he
        exact he
    unfold Link
    simp only [hh]

theorem necessary (ht : (𝟙+r)*t=𝟙) (n : TreeN) (u v : C) (hu : r173RotationUnit u)
    (hl : Link p c b t weak n u v) : u = twist weak v := by
    have hh := (translate_link p c b t weak n u v ht).mp hl
    have he (x : C) : B p (E o x) (E (s o) (P v one)) =
          B p (E o (P (bar u) x)) (E (s o) one) := by
        have h₀ := hh (P (bar u) x) one
        rw [← r173Rotation_mul_assoc,r173Rotation_mul_inv _ hu,
            r173Rotation_mul_comm one,r173Rotation_mul_one] at h₀
        exact h₀
    have h₁ := he one
    have h₂ := he (𝟘,𝟙)
    rw [r173Rotation_mul_one (bar u)] at h₁
    let x := E (s o) one
    let y := E (s o) (P v one)
    change B p (r169Frame p U W 𝟙 𝟘) y =
        B p (r169Frame p U W (bar u).1 (bar u).2) x at h₁
    change B p (r169Frame p U W 𝟘 𝟙) y =
        B p (r169Frame p U W (P (bar u) (𝟘,𝟙)).1 (P (bar u) (𝟘,𝟙)).2) x at h₂
    rw [r169Frame_first,r169Frame_pair_left] at h₁
    rw [r169Frame_second,r169Frame_pair_left] at h₂
    simp only [r173RotationInv,r173RotationMul,mul_zero,mul_one,zero_add,neg_neg,neg_mul] at h₁ h₂
    have hw : R (E (s o) (P v one)) = P u (R (E (s o) one)) := Prod.ext h₁ h₂
    rw [BankPath.readBank,BankPath.readBank,compressed p c b t weak ht,
        compressed p c b t weak ht,intertwines,
        ← r173Rotation_mul_assoc (r,𝟘) (twist weak v),
        r173Rotation_mul_comm (r,𝟘) (twist weak v),r173Rotation_mul_assoc] at hw
    apply LoopCharacters.cancel_sample _ _ _ _ hw.symm
    intro hz
    have hn : 𝟘 < r := (PaperFNativeSampling.native_outlet_survival_interval b).1
    cases weak
    · change P (r,𝟘) one = (𝟘,𝟘) at hz
      rw [r173Rotation_mul_one] at hz
      exact r171Positive_ne_zero _ hn (congrArg Prod.fst hz)
    · have h₃ : compression b t true one = (κ,σ) := by
          have hi : bar one = one := by
              simp only [r173RotationInv,r173RotationOne,neg_zero]
          simp only [compression,ite_true,hi,r173Rotation_mul_one]
      rw [h₃] at hz
      have hy : 𝟘*κ + r*σ = 𝟘 := congrArg Prod.snd hz
      rw [zero_mul,zero_add] at hy
      exact TreeR.mul_ne_zero' (r171Positive_ne_zero _ hn) (BankPath.sine_ne b t ht) hy

def dot (u v : C) := u.1*v.1+u.2*v.2

theorem invariance (u x y : C) (hu : r173RotationUnit u) :
    dot (P u x) (P u y) = dot x y := by
    change u.1*u.1+u.2*u.2 = 𝟙 at hu
    simp only [dot,r173RotationMul,r173Rotation_dot_identity,hu,one_mul]

theorem crossdot (ht : (𝟙+r)*t=𝟙) (x y : C) :
    B p (E o x) (E (s o) y) = dot x (P (r,𝟘) (compression b t weak y)) := by
    rw [← compressed p c b t weak ht]
    exact r169Frame_pair_left p U W _ _ _

theorem link_iff (ht : (𝟙+r)*t=𝟙) (n : TreeN) (u v : C) (hu : r173RotationUnit u) :
    Link p c b t weak n u v ↔ u = twist weak v := by
    refine ⟨necessary p c b t weak ht n u v hu,?_⟩
    intro he
    apply (translate_link p c b t weak n u v ht).mpr
    intro x y
    rw [crossdot p c b t weak ht,crossdot p c b t weak ht,intertwines,← he,
        ← r173Rotation_mul_assoc (r,𝟘) u,r173Rotation_mul_comm (r,𝟘) u,
        r173Rotation_mul_assoc,invariance u x _ hu]

end CNNA.MovingFrame
