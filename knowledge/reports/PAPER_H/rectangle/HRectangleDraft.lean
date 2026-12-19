import Rootless_Global.G689HaarHolonomyEndpoint
import Rootless_Global.G656HaarMarkedHolonomyFrame
import Rootless_Global.G216InfiniteChildEscape

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.PaperH

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "E" => OmegaOrientedEdge o
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "En" => omegaHaarCompletion_energy
local notation "Mark" => r173Marking
local notation "Mem" => r173MarkingMember
local notation "Iso" => r173MarkingIso
local notation "Path" => r173MarkingPath
local notation "Hol" => r173Holonomy
local notation "Fr" => r169Frame
local notation "Rot" => r174AmbientRotation
local notation "UnitQ" => r173RotationUnit
local notation "Coord" => r173RotationCoord

def enlarged {c : TreeN} (m : Mark c) : Mark c :=
  ⟨omegaFreshChildLabel m.left :: m.left, omegaFreshChildLabel m.right :: m.right,
   ⟨omegaFreshChildLabel_not_mem _, m.left_nodup⟩,
   ⟨omegaFreshChildLabel_not_mem _, m.right_nodup⟩, Or.inr m.marked,
   TreeN.zero_lt_succ _, TreeN.zero_lt_succ _⟩

theorem ordered_rectangle (p v : N) (c : TreeN) (m : Mark c) :
    ∃ i j : Iso p v c m (enlarged m), Path p v c m (enlarged m) i ∧
        Path p v c m (enlarged m) j ∧
        (∀ x y, Mem p v c m x → Mem p v c m y →
            B p (i.forward x) (i.forward y) = B p (j.forward x) (j.forward y)) ∧
        i.forward (r173MarkingA p v c m) ≠ j.forward (r173MarkingA p v c m) := by
    let n := enlarged m
    have hl : ∀ a, InL a m.left → InL a n.left := fun _ h => Or.inr h
    have hr : ∀ a, InL a m.right → InL a n.right := fun _ h => Or.inr h
    have dl : countL m.left ≠ countL n.left := TreeN.ne_of_lt (TreeN.lt_succ_self _)
    have dr : countL m.right ≠ countL n.right := TreeN.ne_of_lt (TreeN.lt_succ_self _)
    let u : Mark c := ⟨n.left,m.right,n.left_nodup,m.right_nodup,n.marked,n.left_pos,m.right_pos⟩
    let w : Mark c := ⟨m.left,n.right,m.left_nodup,n.right_nodup,m.marked,m.left_pos,n.right_pos⟩
    obtain ⟨l,hL⟩ := r173MarkedLeft_reversible p v c m.left m.right n.left
      m.left_nodup m.right_nodup n.left_nodup m.marked hl dl m.left_pos m.right_pos n.left_pos
    obtain ⟨r,hR⟩ := r173MarkedRight_reversible p v c m.left m.right n.right
      m.left_nodup m.right_nodup n.right_nodup m.marked hr dr m.left_pos m.right_pos n.right_pos
    obtain ⟨f,hF⟩ := r173MarkedRight_reversible p v c n.left m.right n.right
      n.left_nodup m.right_nodup n.right_nodup n.marked hr dr n.left_pos m.right_pos n.right_pos
    obtain ⟨t,hT⟩ := r173MarkedLeft_reversible p v c m.left n.right n.left
      m.left_nodup n.right_nodup n.left_nodup m.marked hl dl m.left_pos n.right_pos n.left_pos
    let i : Iso p v c m n := r173PlaneIso_comp p _ _ _ _ _ _ l f
    let j : Iso p v c m n := r173PlaneIso_comp p _ _ _ _ _ _ r t
    have hi : Path p v c m n i := .join (.left m u l rfl hl dl hL) (.right u n f rfl hr dr hF)
    have hj : Path p v c m n j := .join (.right m w r rfl hr dr hR) (.left w n t rfl hl dl hT)
    refine ⟨i,j,hi,hj,fun x y hx hy =>
      (i.forward_pair x y hx hy).trans (j.forward_pair x y hx hy).symm,?_⟩
    exact r172MarkedRectangle_nonflat p v c m.left n.left m.right n.right
      m.left_nodup n.left_nodup m.right_nodup n.right_nodup m.marked n.marked dl dr
      m.left_pos n.left_pos m.right_pos n.right_pos l.forward r.forward f.forward t.forward
      (r172LeftOriented_fixed p v c _ _ _ _ hL) (r172RightOriented_fixed p v c _ _ _ _ hR)
      (r172RightOriented_fixed p v c _ _ _ _ hF) (r172LeftOriented_fixed p v c _ _ _ _ hT)

theorem rectangle_loop (p v : N) (c : TreeN) (m : Mark c) :
    ∃ i : Iso p v c m m, Path p v c m m i ∧
        i.forward (r173MarkingA p v c m) ≠ r173MarkingA p v c m := by
    obtain ⟨u,w,hu,hw,_,hne⟩ := ordered_rectangle p v c m
    refine ⟨r173PlaneIso_comp p _ _ _ _ _ _ u (r173PlaneIso_reverse p _ _ _ _ w),
        .join hu (.reverse hw),?_⟩
    intro he
    have h := congrArg w.forward he
    change w.forward (w.backward (u.forward (r173MarkingA p v c m))) = _ at h
    rw [w.right_inverse _ (u.forward_mem _ (r173MarkingA_mem _ _ _ _))] at h
    exact hne h

theorem orthogonal_references (p v : N) (c : TreeN) (m : Mark c) :
    ∃ e f : E, e ≠ f ∧ r170OrthonormalFrame p (r163EdgeUnit p e) (r163EdgeUnit p f) ∧
      ∀ x, Mem p v c m x → B p x (r163EdgeUnit p e) = 𝟘 ∧ B p x (r163EdgeUnit p f) = 𝟘 := by
    let l := r164MarkedShellEdges v m.left
    let r := r164MarkedShellEdges (omegaStep o v c) m.right
    let labels := mapL Prod.snd (appL l r)
    let a := omegaFreshChildLabel labels
    let b := omegaFreshChildLabel (a :: labels)
    have hn : ¬InL b (a :: labels) := omegaFreshChildLabel_not_mem _
    have ne : (v,a) ≠ (v,b) := fun h => hn (Or.inl (congrArg Prod.snd h).symm)
    have aux (k : TreeN) (hk : ¬InL k labels) (x : H p) (hx : Mem p v c m x) :
        B p x (r163EdgeUnit p (v,k)) = 𝟘 := by
        have hl : ¬ InL (v,k) l := fun h => hk (inL_mapL Prod.snd (inL_appL_left r h))
        have hr : ¬ InL (v,k) r := fun h => hk (inL_mapL Prod.snd (inL_appL_right l h))
        have he : B p (r173MarkingA p v c m) (r163EdgeUnit p (v,k)) = 𝟘 :=
            r164ShellProjection_coord_out p l (r164MarkedShell_nodup _ _ m.left_nodup) _ _ _ _ hl
        have hf : B p (r173MarkingB p v c m) (r163EdgeUnit p (v,k)) = 𝟘 :=
            r164ShellProjection_coord_out p r (r164MarkedShell_nodup _ _ m.right_nodup) _ _ _ _ hr
        obtain ⟨i,j,rfl⟩ := hx
        rw [r169Frame_pair_left,he,hf,mul_zero,mul_zero,add_zero]
    exact ⟨(v,a),(v,b),ne,⟨r163EdgeUnit_pair_self p _,r163EdgeUnit_pair_self p _,
        r163EdgeUnit_pair_distinct p _ _ ne⟩,fun x hx =>
        ⟨aux a (omegaFreshChildLabel_not_mem _) x hx,aux b (fun h => hn (Or.inr h)) x hx⟩⟩

structure LoopTest (p v : N) (c : TreeN) (m : Mark c) where
    loop : Iso p v c m m
    path : Path p v c m m loop
    moved : loop.forward (r173MarkingA p v c m) ≠ r173MarkingA p v c m
    x : H p
    y : H p
    frame : r170OrthonormalFrame p x y
    plane : ∀ u, r171FrameMember p x y u ↔ Mem p v c m u
    e : E
    f : E
    refs : r170OrthonormalFrame p (r163EdgeUnit p e) (r163EdgeUnit p f)
    orth : ∀ u, Mem p v c m u → B p u (r163EdgeUnit p e) = 𝟘 ∧ B p u (r163EdgeUnit p f) = 𝟘
    q : Coord
    unit : UnitQ q
    matchesLoop : ∀ u, Mem p v c m u → Rot p x y q u = loop.forward u

theorem loopTest_exists (p v : N) (c : TreeN) (m : Mark c) : Nonempty (LoopTest p v c m) := by
    obtain ⟨i,hi,hm⟩ := rectangle_loop p v c m
    obtain ⟨x,y,hf,hp,hc⟩ := r176Marked_holonomy_rotation p v c m
    obtain ⟨e,f,_,hr,ho⟩ := orthogonal_references p v c m
    obtain ⟨q,hq,hs⟩ := hc i.forward ⟨i,hi,fun _ _ => rfl⟩
    refine ⟨⟨i,hi,hm,x,y,hf,hp,e,f,hr,ho,q,hq,?_⟩⟩
    intro u hu
    obtain ⟨a,b,rfl⟩ := (hp u).mpr hu
    rw [r174AmbientRotation_onFrame _ _ _ hf,hs]

def referenceTurn : Coord := (-𝟙,𝟘)

theorem referenceTurn_unit : UnitQ referenceTurn := by
    change -𝟙 * (-𝟙 : F) + 𝟘 * 𝟘 = 𝟙
    rw [neg_mul_neg,one_mul,mul_zero,add_zero]

namespace LoopTest

variable {p v : N} {c : TreeN} {m : Mark c} (t : LoopTest p v c m)

def z := r163EdgeUnit p t.e
def w := r163EdgeUnit p t.f

def forward := Rot p t.x t.y t.q
def reverseRef := Rot p t.z t.w referenceTurn
def alternate (u : H p) := t.reverseRef (t.forward u)

theorem x_mem : Mem p v c m t.x :=
    (t.plane _).mp ⟨𝟙,𝟘,(r169Frame_first _ _ _).symm⟩

theorem y_mem : Mem p v c m t.y :=
    (t.plane _).mp ⟨𝟘,𝟙,(r169Frame_second _ _ _).symm⟩

theorem ref_orthogonal : B p t.z t.x = 𝟘 ∧ B p t.z t.y = 𝟘 :=
    ⟨(omegaHaarCompletion_pair_comm _ _ _).trans (t.orth _ t.x_mem).1,
      (omegaHaarCompletion_pair_comm _ _ _).trans (t.orth _ t.y_mem).1⟩

theorem fixed_ref : t.forward t.z = t.z :=
    r174AmbientRotation_fixed_of_orthogonal _ _ _ _ _ t.ref_orthogonal.1 t.ref_orthogonal.2

theorem turn_fixed (u : H p) (hu : Mem p v c m u) : t.reverseRef u = u :=
    r174AmbientRotation_fixed_of_orthogonal _ _ _ _ _ (t.orth u hu).1 (t.orth u hu).2

theorem same_path (u : H p) (hu : Mem p v c m u) :
    t.forward u = t.loop.forward u ∧ t.alternate u = t.loop.forward u := by
    have h : t.forward u = t.loop.forward u := t.matchesLoop u hu
    exact ⟨h, (congrArg t.reverseRef h).trans (t.turn_fixed _ (t.loop.forward_mem u hu))⟩

theorem both_holonomies : Hol p v c m t.forward ∧ Hol p v c m t.alternate :=
    ⟨⟨t.loop,t.path,fun u h => (t.same_path u h).1⟩,
      ⟨t.loop,t.path,fun u h => (t.same_path u h).2⟩⟩

theorem forward_pair (a b : H p) : B p (t.forward a) (t.forward b) = B p a b :=
    r174AmbientRotation_pair p _ _ _ _ t.frame t.q t.unit

theorem turn_pair (a b : H p) : B p (t.reverseRef a) (t.reverseRef b) = B p a b :=
    r174AmbientRotation_pair p _ _ _ _ t.refs _ referenceTurn_unit

theorem alternate_pair (a b : H p) : B p (t.alternate a) (t.alternate b) = B p a b :=
    (t.turn_pair _ _).trans (t.forward_pair a b)

theorem phase_moves : t.q ≠ r173RotationOne := by
    intro he
    apply t.moved
    rw [← t.matchesLoop _ (r173MarkingA_mem _ _ _ _),he,r174AmbientRotation_one]

theorem nonidentity_cos : t.q.1 ≠ 𝟙 := r174Rotation_cos_ne_one t.q t.unit t.phase_moves

theorem reference_negated : t.reverseRef t.z = S p (-𝟙) t.z := by
    have h := r174AmbientRotation_onFrame p t.z t.w t.refs referenceTurn 𝟙 𝟘
    rw [r173RotationAction_coordinates p t.z t.w referenceTurn t.refs, r169Frame_first] at h
    change t.reverseRef t.z = Fr p t.z t.w (-𝟙 * 𝟙 + -(𝟘 * 𝟘)) (𝟘 * 𝟙 + -𝟙 * 𝟘) at h
    rw [h,mul_one,mul_zero,neg_zero,add_zero,mul_one,mul_zero,add_zero,
        r169Frame,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem distinct_sign : (-𝟙 : F) ≠ 𝟙 := by
    intro h
    have hp := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
    have hz : (𝟙 : F) + 𝟙 = 𝟘 := (congrArg (fun a : F => a+𝟙) h.symm).trans (neg_add_cancel _)
    rw [zero_add,hz] at hp
    exact TreeR.lt_irrefl _ (TreeR.lt_trans TreeR.zero_lt_one hp)

theorem alternate_moves_ref : t.alternate t.z ≠ t.z := by
    intro h
    unfold alternate at h
    rw [t.fixed_ref,t.reference_negated] at h
    have e := congrArg (fun u => B p u t.z) h
    rw [omegaHaarCompletion_pair_scale_left, show B p t.z t.z = 𝟙 from t.refs.1,mul_one] at e
    exact distinct_sign e

theorem no_marked_conjugacy (g : H p → H p)
    (inj : ∀ a b, g a = g b → a = b)
    (pair : ∀ a b, B p (g a) (g b) = B p a b)
    (onto : ∀ u, Mem p v c m u → ∃ a, Mem p v c m a ∧ g a = u) :
    ¬ ∀ u, g (t.alternate u) = t.forward (g u) := by
    intro he
    have orth (u : H p) (hu : Mem p v c m u) : B p (g t.z) u = 𝟘 := by
        obtain ⟨a,ha,rfl⟩ := onto u hu
        rw [pair, omegaHaarCompletion_pair_comm]
        exact (t.orth a ha).1
    have hz : t.forward (g t.z) = g t.z :=
        r174AmbientRotation_fixed_of_orthogonal p t.x t.y _ _ (orth _ t.x_mem) (orth _ t.y_mem)
    exact t.alternate_moves_ref (inj _ _ ((he t.z).trans hz))

def packet (a : F) := Fr p t.x t.z 𝟙 a

theorem packet_gram (a b : F) : B p (t.packet a) (t.packet b) = 𝟙 + a*b := by
    unfold packet
    rw [r169Frame_pair p t.x t.z 𝟙 𝟙 t.frame.1 t.refs.1 t.ref_orthogonal.1,
        one_mul,one_mul,one_mul]

theorem packet_coordinates (a : F) :
    B p (t.packet a) t.x = 𝟙 ∧ B p (t.packet a) t.y = 𝟘 ∧ B p (t.packet a) t.z = a := by
    have h := r174Frame_coord p t.x t.z ⟨t.frame.1,t.refs.1,t.ref_orthogonal.1⟩ 𝟙 a
    refine ⟨h.1,?_,h.2⟩
    unfold packet
    rw [r169Frame_pair_left,t.ref_orthogonal.2,omegaHaarCompletion_pair_comm p t.x t.y,
        t.frame.2.2,mul_zero,mul_zero,add_zero]

theorem packet_rotation (a : F) :
    (B p (t.forward (t.packet a)) t.x, B p (t.forward (t.packet a)) t.y) = t.q := by
    have h := r174AmbientRotation_coord p t.x t.y (t.packet a) t.frame t.q
    rw [(t.packet_coordinates a).1,(t.packet_coordinates a).2.1] at h
    exact h.trans (r173Rotation_mul_one t.q)

theorem packet_forward (a b : F) :
    B p (t.forward (t.packet a)) (t.packet b) = t.q.1 + b*a := by
    have hx : B p (t.forward (t.packet a)) t.x = t.q.1 := congrArg Prod.fst (t.packet_rotation a)
    have hz := t.forward_pair (t.packet a) t.z
    rw [t.fixed_ref,(t.packet_coordinates a).2.2] at hz
    change B p (t.forward (t.packet a)) (Fr p t.x t.z 𝟙 b) = _
    rw [r169Frame_pair_right,hx,hz,one_mul]

theorem packet_alternate (a b : F) :
    B p (t.alternate (t.packet a)) (t.packet b) = t.q.1 + -(b*a) := by
    have hx := t.turn_pair (t.forward (t.packet a)) t.x
    rw [t.turn_fixed _ t.x_mem] at hx
    have he : B p (t.forward (t.packet a)) t.x = t.q.1 := congrArg Prod.fst (t.packet_rotation a)
    have hz := t.turn_pair (t.forward (t.packet a)) t.z
    have hv := t.forward_pair (t.packet a) t.z
    rw [t.fixed_ref,(t.packet_coordinates a).2.2] at hv
    rw [t.reference_negated,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,hv] at hz
    have hs := congrArg (fun w : F => -w) hz
    rw [neg_neg] at hs
    change B p (t.reverseRef (t.forward (t.packet a))) (Fr p t.x t.z 𝟙 b) = _
    rw [r169Frame_pair_right,hx,he,hs,one_mul,mul_neg]

theorem paired_test :
    let plus := t.packet 𝟙
    let minus := t.packet (-𝟙)
    B p plus minus = 𝟘 ∧
    En p plus = 𝟙+𝟙 ∧ En p minus = 𝟙+𝟙 ∧
    En p (t.forward plus) = En p plus ∧ En p (t.forward minus) = En p minus ∧
    En p (t.alternate plus) = En p plus ∧ En p (t.alternate minus) = En p minus ∧
    B p (t.forward plus) minus = t.q.1 + -𝟙 ∧
    B p (t.forward minus) plus = t.q.1 + -𝟙 ∧
    B p (t.forward plus) minus ≠ 𝟘 ∧
    B p (t.alternate plus) minus = t.q.1 + 𝟙 ∧
    B p (t.forward plus) minus ≠ B p (t.alternate plus) minus := by
    dsimp only
    have hp : En p (t.packet 𝟙) = 𝟙 + 𝟙 := by
        rw [← omegaHaarCompletion_pair_self,t.packet_gram,one_mul]
    have hm : En p (t.packet (-𝟙)) = 𝟙 + 𝟙 := by
        rw [← omegaHaarCompletion_pair_self,t.packet_gram,neg_mul_neg,one_mul]
    have ef (u : H p) : En p (t.forward u) = En p u := by
        rw [← omegaHaarCompletion_pair_self,t.forward_pair,omegaHaarCompletion_pair_self]
    have ea (u : H p) : En p (t.alternate u) = En p u := by
        rw [← omegaHaarCompletion_pair_self,t.alternate_pair,omegaHaarCompletion_pair_self]
    refine ⟨?_,hp,hm,ef _,ef _,ea _,ea _,?_,?_,?_,?_,?_⟩
    · rw [t.packet_gram,one_mul,add_neg_cancel]
    · rw [t.packet_forward,mul_one]
    · rw [t.packet_forward,one_mul]
    · rw [t.packet_forward,mul_one]
      exact fun he => t.nonidentity_cos (eq_of_add_neg_eq_zero he)
    · rw [t.packet_alternate,mul_one,neg_neg]
    · rw [t.packet_forward,t.packet_alternate,mul_one,neg_neg]
      exact fun he => distinct_sign (add_left_cancel he)

theorem fixed_coordinates (u : H p) (hu : t.alternate u = u) :
    B p u t.x = 𝟘 ∧ B p u t.y = 𝟘 ∧ B p u t.z = 𝟘 := by
    have same (a : H p) (ha : Mem p v c m a) : B p (t.forward u) a = B p u a := by
        have h := t.turn_pair (t.forward u) a
        rw [t.turn_fixed _ ha] at h
        change B p (t.alternate u) a = _ at h
        rw [hu] at h
        exact h.symm
    have h := r174AmbientRotation_coord p t.x t.y u t.frame t.q
    change (B p (t.forward u) t.x,B p (t.forward u) t.y) = _ at h
    rw [same _ t.x_mem,same _ t.y_mem] at h
    obtain ⟨hx,hy⟩ := r174Rotation_fixed_zero t.q t.phase_moves _ _ h.symm
    refine ⟨hx,hy,?_⟩
    have hz : t.alternate t.z = S p (-𝟙) t.z := by
        rw [alternate,t.fixed_ref,t.reference_negated]
    have hc := t.alternate_pair u t.z
    rw [hu,hz,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul] at hc
    have hn : (𝟙 : F) + 𝟙 ≠ 𝟘 := by
        intro he
        exact distinct_sign (add_right_cancel ((neg_add_cancel _).trans he.symm))
    apply TreeR.eq_zero_of_mul_eq_zero_of_ne hn
    rw [right_distrib,one_mul]
    exact (congrArg (fun a : F => a + B p u t.z) hc.symm).trans (neg_add_cancel _)

theorem no_three_pairs (a b d e f h : F)
    (hu : a*a+b*b=𝟙) (hv : d*d+e*e=𝟙) (hw : f*f+h*h=𝟙)
    (huv : a*d+b*e=𝟘) (huw : a*f+b*h=𝟘) (hvw : d*f+e*h=𝟘) : False := by
    have hx := r174AreaSquare_identity a b d e
    have hy := r174AreaSquare_identity a b f h
    rw [hu,hv,huv,mul_zero,add_zero,one_mul] at hx
    rw [hu,hw,huw,mul_zero,add_zero,one_mul] at hy
    have hz := r173Rotation_dot_identity a (-b) d e f h
    rw [neg_mul,neg_neg,huv,neg_mul,neg_neg,huw,zero_mul,zero_add,hvw,mul_zero,
        neg_mul,neg_mul,add_comm (-(b*d)),add_comm (-(b*f))] at hz
    have hn : a*e + -(b*d) ≠ 𝟘 := by
        intro h0
        rw [h0,mul_zero] at hx
        exact TreeR.zero_ne_one hx
    have h0 := TreeR.eq_zero_of_mul_eq_zero_of_ne hn hz
    rw [h0,mul_zero] at hy
    exact TreeR.zero_ne_one hy

theorem no_global_conjugacy (g : H p → H p)
    (inj : ∀ a b, g a = g b → a = b)
    (onto : ∀ u, ∃ a, g a = u)
    (pair : ∀ a b, B p (g a) (g b) = B p a b) :
    ¬ ∀ u, g (t.alternate u) = t.forward (g u) := by
    intro he
    have inside (u : H p) (h : ∀ b, t.alternate b = b → B p b u = 𝟘) :
        r171FrameMember p t.x t.y (g u) := by
        let r := r174PlaneComplement p t.x t.y (g u)
        have horth := r174Complement_coord p t.x t.y (g u) t.frame
        have hr : t.forward r = r :=
            r174AmbientRotation_fixed_of_orthogonal p t.x t.y _ _ horth.1 horth.2
        obtain ⟨b,hb⟩ := onto r
        have hb' : t.alternate b = b := by
            apply inj
            rw [he,hb,hr]
        have hh : B p r (g u) = 𝟘 := by rw [← hb,pair,h _ hb']
        have h0 : B p r r = 𝟘 := by
            change B p r (D p (g u) (Fr p t.x t.y _ _)) = _
            rw [omegaHaarCompletion_pair_difference_right,hh,
                r174Complement_frame p t.x t.y (g u) t.frame,neg_zero,add_zero]
        exact ⟨B p (g u) t.x,B p (g u) t.y,
            (omegaHaarCompletion_difference_zero_iff p _ _).mp
              ((omegaHaarCompletion_pair_definite p _).mp h0)⟩
    obtain ⟨a,b,hx⟩ := inside t.x (fun u hu => (t.fixed_coordinates u hu).1)
    obtain ⟨d,e,hy⟩ := inside t.y (fun u hu => (t.fixed_coordinates u hu).2.1)
    obtain ⟨f,h,hz⟩ := inside t.z (fun u hu => (t.fixed_coordinates u hu).2.2)
    have coords (u v : H p) (i j k l : F) (hu : g u = Fr p t.x t.y i j)
        (hv : g v = Fr p t.x t.y k l) : i*k + j*l = B p u v := by
        have hh := pair u v
        rw [hu,hv,r169Frame_pair p t.x t.y 𝟙 𝟙 t.frame.1 t.frame.2.1 t.frame.2.2,
            one_mul,one_mul] at hh
        exact hh
    exact no_three_pairs a b d e f h
        ((coords _ _ _ _ _ _ hx hx).trans t.frame.1)
        ((coords _ _ _ _ _ _ hy hy).trans t.frame.2.1)
        ((coords _ _ _ _ _ _ hz hz).trans t.refs.1)
        ((coords _ _ _ _ _ _ hx hy).trans
            ((omegaHaarCompletion_pair_comm _ _ _).trans t.frame.2.2))
        ((coords _ _ _ _ _ _ hx hz).trans (t.orth _ t.x_mem).1)
        ((coords _ _ _ _ _ _ hy hz).trans (t.orth _ t.y_mem).1)

theorem reversible (u : H p) :
    let back := Rot p t.x t.y (r173RotationInv t.q)
    let refBack := Rot p t.z t.w (r173RotationInv referenceTurn)
    back (t.forward u) = u ∧ t.forward (back u) = u ∧
    back (refBack (t.alternate u)) = u ∧ t.alternate (back (refBack u)) = u := by
    have left (a : H p) : Rot p t.x t.y (r173RotationInv t.q) (t.forward a) = a :=
        r174AmbientRotation_inverse p _ _ _ t.frame t.q t.unit
    have right (a : H p) : t.forward (Rot p t.x t.y (r173RotationInv t.q) a) = a := by
        rw [forward,r174AmbientRotation_comp p t.x t.y a t.frame,r173Rotation_mul_inv _ t.unit,
            r174AmbientRotation_one]
    have leftRef (a : H p) : Rot p t.z t.w (r173RotationInv referenceTurn) (t.reverseRef a) = a :=
        r174AmbientRotation_inverse p t.z t.w _ t.refs _ referenceTurn_unit
    have rightRef (a : H p) : t.reverseRef (Rot p t.z t.w (r173RotationInv referenceTurn) a) = a := by
        rw [reverseRef,r174AmbientRotation_comp p t.z t.w a t.refs,
            r173Rotation_mul_inv _ referenceTurn_unit,r174AmbientRotation_one]
    refine ⟨left _,right _,?_,?_⟩
    · rw [alternate,leftRef,left]
    · rw [alternate,right,rightRef]

def score (f : H p → H p) (a : H p) : F :=
    let s := B p (f (t.packet 𝟙)) (D p a t.z)
    s*s

theorem score_pair (a : H p) (ha : Mem p v c m a) :
    let r := B p (t.forward (t.packet 𝟙)) a
    t.score t.forward a = (r + -𝟙)*(r + -𝟙) ∧
    t.score t.alternate a = (r + 𝟙)*(r + 𝟙) := by
    have hf := t.forward_pair (t.packet 𝟙) t.z
    rw [t.fixed_ref,(t.packet_coordinates 𝟙).2.2] at hf
    have hz : t.alternate t.z = S p (-𝟙) t.z := by
        rw [alternate,t.fixed_ref,t.reference_negated]
    have hh := t.alternate_pair (t.packet 𝟙) t.z
    rw [hz,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,(t.packet_coordinates 𝟙).2.2] at hh
    have hv := t.turn_pair (t.forward (t.packet 𝟙)) a
    rw [t.turn_fixed _ ha] at hv
    change B p (t.alternate (t.packet 𝟙)) a = _ at hv
    dsimp only [score]
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        hf,hh,hv]
    exact ⟨rfl,rfl⟩

theorem score_equal_zero (r : F) (hr : (r + -𝟙)*(r + -𝟙) = (r + 𝟙)*(r + 𝟙)) : r = 𝟘 := by
    have hn : (𝟙 : F) + 𝟙 ≠ 𝟘 := by
        intro he
        exact distinct_sign (add_right_cancel ((neg_add_cancel _).trans he.symm))
    have noDouble (x : F) (hx : x+x = 𝟘) : x = 𝟘 := by
        apply TreeR.eq_zero_of_mul_eq_zero_of_ne hn
        rw [right_distrib,one_mul,hx]
    have h : -(r+r) = r+r := by
        simp only [right_distrib,left_distrib,neg_add,mul_neg,neg_mul,one_mul,mul_one,
            neg_neg] at hr
        simp only [add_assoc] at hr
        rw [neg_add]
        have hh := add_left_cancel hr
        rw [← add_assoc,← add_assoc r] at hh
        exact add_right_cancel hh
    exact noDouble r (noDouble _ ((congrArg (fun x => x+(r+r)) h.symm).trans (neg_add_cancel _)))

theorem squared_channels_distinguish :
    (t.score t.forward t.x,t.score t.forward t.y) ≠
    (t.score t.alternate t.x,t.score t.alternate t.y) := by
    intro he
    have zero (a : H p) (ha : Mem p v c m a)
        (hs : t.score t.forward a = t.score t.alternate a) :
        B p (t.forward (t.packet 𝟙)) a = 𝟘 := by
        obtain ⟨h1,h2⟩ := t.score_pair a ha
        rw [h1,h2] at hs
        exact score_equal_zero _ hs
    have hx := zero t.x t.x_mem (congrArg Prod.fst he)
    have hy := zero t.y t.y_mem (congrArg Prod.snd he)
    have hq := (t.packet_rotation 𝟙).symm
    rw [hx,hy] at hq
    have hu := t.unit
    rw [hq] at hu
    change (𝟘 : F)*𝟘 + 𝟘*𝟘 = 𝟙 at hu
    rw [zero_mul,add_zero] at hu
    exact TreeR.zero_ne_one hu

end LoopTest
end LocalStar.Rootless.PaperH
