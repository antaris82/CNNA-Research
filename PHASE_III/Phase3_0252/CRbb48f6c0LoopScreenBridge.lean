import Phase3_0252.CRbb48f6c0LoopCharacters
import Phase3_0252.CRbb48f6c0ScreenSpin

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.NullScreen CNNA.LoopCharacters
namespace CNNA.LoopScreenBridge

local notation "C" => r173RotationCoord
local notation "N" => OmegaNode TreeN.zero
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "P" => r173RotationMul
local notation "B₀" => omegaHaarCompletion_pair
local notation "Z" => ((𝟘,𝟘) : C)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev Sheets (D : Lorentz) := Screen (D.run ray) × Screen (D.run ray)

def encode (D : Lorentz) (z : Plane) : Sheets D :=
    (map D ray (point z.1),map D ray (point z.2))

def decode (D : Lorentz) (x : Sheets D) : Plane :=
    (read (unmap D ray x.1),read (unmap D ray x.2))

theorem decode_encode (D : Lorentz) (z : Plane) : decode D (encode D z) = z := by
    simp only [decode,encode,unmap_map,read_point]

theorem encode_decode (D : Lorentz) (x : Sheets D) : encode D (decode D x) = x := by
    simp only [decode,encode,point_read,map_unmap]

def circular (D : Lorentz) (x : Sheets D) : Plane := channels (decode D x)

def modes (D : Lorentz) (w : Plane) : Sheets D := encode D (restore w)

theorem circular_modes (D : Lorentz) (w : Plane) : circular D (modes D w) = w := by
    rw [circular,modes,decode_encode,channels_restore]

theorem modes_circular (D : Lorentz) (x : Sheets D) : modes D (circular D x) = x := by
    rw [modes,circular,restore_channels,encode_decode]

def transfer (L D E : Lorentz) (h : L.run (D.run ray) = E.run ray)
    (x : Sheets D) : Sheets E :=
    (move L _ _ h x.1,move L _ _ h x.2)

theorem oriented_transfer (L D E : Lorentz) (h : L.run (D.run ray) = E.run ray)
    (hd : screenDet (frameChange L D E) = 𝟙) (z : Plane) :
    transfer L D E h (encode D z) = encode E (rotate (column (frameChange L D E)) z) :=
    Prod.ext (frameChange_oriented L D E h hd _) (frameChange_oriented L D E h hd _)

theorem oriented_channels (L D E : Lorentz) (h : L.run (D.run ray) = E.run ray)
    (hd : screenDet (frameChange L D E) = 𝟙) (x : Sheets D) :
    circular E (transfer L D E h x) =
        diagonal (column (frameChange L D E)) (circular D x) := by
    unfold circular
    conv => lhs; rw [← encode_decode D x,oriented_transfer L D E h hd]
    rw [decode_encode,intertwines]

theorem reflected_channels (L D E : Lorentz) (h : L.run (D.run ray) = E.run ray)
    (hd : screenDet (frameChange L D E) = -𝟙) (x : Sheets D) :
    circular E (transfer L D E h x) =
        diagonal (column (frameChange L D E)) ((circular D x).2,(circular D x).1) := by
    have hh (a : C) : read (unmap E ray (move L _ _ h (map D ray (point a)))) =
            P (column (frameChange L D E)) (r173RotationInv a) := by
        rw [frameChange_screen,read_point,hd,neg_mul,one_mul]
        rfl
    have e (z : Plane) : decode E (transfer L D E h (encode D z)) =
        rotate (column (frameChange L D E)) (LoopCharacters.mirror z) :=
        Prod.ext (hh z.1) (hh z.2)
    unfold circular
    conv => lhs; rw [← encode_decode D x,e]
    rw [intertwines,mirror_interchanges]

theorem oriented_cocycle (L R D E F : Lorentz)
    (hl : L.run (E.run ray) = F.run ray) (hr : R.run (D.run ray) = E.run ray)
    (dl : screenDet (frameChange L E F) = 𝟙) (dr : screenDet (frameChange R D E) = 𝟙)
    (x : Sheets D) :
    circular F (transfer L E F hl (transfer R D E hr x)) =
        diagonal (column (frameChange (L.comp R) D F)) (circular D x) := by
    rw [oriented_channels L E F hl dl,oriented_channels R D E hr dr,compose,
        frameChange_cocycle L R D E F hl hr dl]


def realization (q : C) (hq : r173RotationUnit q) (u : C) (D E : Lorentz) : Lorentz :=
    E.comp (((turn q hq).comp (shear u)).comp D.inv)

theorem realization_ray (q : C) (hq : r173RotationUnit q) (u : C) (D E : Lorentz) :
    (realization q hq u D E).run (D.run ray) = E.run ray := by
    change E.run ((turn q hq).run ((shear u).run (D.back (D.run ray)))) = _
    rw [D.left,shear_ray,turn_ray]

theorem realization_point (q : C) (hq : r173RotationUnit q) (u : C) (D E : Lorentz) (a : C) :
    move (realization q hq u D E) _ _ (realization_ray q hq u D E)
        (map D ray (point a)) = map E ray (point (P q a)) := by
    change map E ray (move (turn q hq) ray ray (turn_ray q hq)
        (move (shear u) ray ray (shear_ray u) (unmap D ray (map D ray (point a))))) = _
    rw [unmap_map,shear_trivial,turn_point]

theorem realization_transfer (q : C) (hq : r173RotationUnit q) (u : C)
    (D E : Lorentz) (z : Plane) :
    transfer (realization q hq u D E) D E (realization_ray q hq u D E) (encode D z) =
        encode E (rotate q z) :=
    Prod.ext (realization_point q hq u D E _) (realization_point q hq u D E _)

theorem realization_channels (q : C) (hq : r173RotationUnit q) (u : C)
    (D E : Lorentz) (x : Sheets D) :
    circular E (transfer (realization q hq u D E) D E (realization_ray q hq u D E) x) =
        diagonal q (circular D x) := by
    unfold circular
    conv => lhs; rw [← encode_decode D x,realization_transfer]
    rw [decode_encode,intertwines]

def project (p : N) (A B : V p) (x : V p × V p) : Plane :=
    ((B₀ p x.1 A,B₀ p x.1 B),(B₀ p x.2 A,B₀ p x.2 B))

def compare (p : N) (A B : V p) (D : Lorentz) (x : V p × V p) : Sheets D :=
    encode D (project p A B x)

theorem project_act (p : N) (A B : V p) (hf : r170OrthonormalFrame p A B) (z : Plane) :
    project p A B (LoopCharacters.act p A B z) = z := by
    have e := (omegaHaarCompletion_pair_comm p A B).trans hf.2.2
    simp only [project,LoopCharacters.act,r169Frame_pair_left,hf.1,hf.2.1,hf.2.2,e,
        mul_one,mul_zero,add_zero,zero_add]

theorem marked_inverse (p : N) (A B : V p) (hf : r170OrthonormalFrame p A B)
    (D : Lorentz) (x : Sheets D) :
    compare p A B D (LoopCharacters.act p A B (decode D x)) = x := by
    rw [compare,project_act _ _ _ hf,encode_decode]

theorem plane_inverse (p : N) (A B : V p) (hf : r170OrthonormalFrame p A B)
    (D : Lorentz) (x : V p × V p) (hr : r171FrameMember p A B x.1)
    (hi : r171FrameMember p A B x.2) :
    LoopCharacters.act p A B (decode D (compare p A B D x)) = x := by
    obtain ⟨a,b,ha⟩ := hr
    obtain ⟨c,d,hc⟩ := hi
    have e : x = LoopCharacters.act p A B ((a,b),(c,d)) := Prod.ext ha hc
    rw [e,compare,project_act _ _ _ hf,decode_encode]

theorem frame_pair (p : N) (A B : V p) (hf : r170OrthonormalFrame p A B)
    (D : Lorentz) (z w : Plane) :
    let x := LoopCharacters.act p A B z
    let y := LoopCharacters.act p A B w
    let a := compare p A B D x
    let b := compare p A B D y
    pair (D.run ray) a.1 b.1 = B₀ p x.1 y.1 ∧ pair (D.run ray) a.2 b.2 = B₀ p x.2 y.2 := by
    dsimp only [compare]
    rw [project_act _ _ _ hf,project_act _ _ _ hf]
    simp only [encode,LoopCharacters.act,pair_map,pair_point,
        r169Frame_pair p A B 𝟙 𝟙 hf.1 hf.2.1 hf.2.2,one_mul,and_self]


def Matches (p : N) (A B : V p) (H : R165Endo p) (q : C) (hq : r173RotationUnit q) : Prop :=
    ∀ (u : C) (D E : Lorentz) (x : V p × V p),
    r171FrameMember p A B x.1 → r171FrameMember p A B x.2 →
    let y := compare p A B E (twice p H x)
    let w := compare p A B D x
    y = transfer (realization q hq u D E) D E (realization_ray q hq u D E) w ∧
        circular E y = diagonal q (circular D w)

theorem implements_match (p : N) (A B : V p) (hf : r170OrthonormalFrame p A B)
    (H : R165Endo p) (q : C) (hq : r173RotationUnit q) (e : Implements p A B H q) :
    Matches p A B H q hq := by
    intro u D E x hr hi y w
    have d : y = transfer (realization q hq u D E) D E (realization_ray q hq u D E) w := by
        unfold y w
        rw [← plane_inverse p A B hf D x hr hi,e]
        unfold compare
        rw [project_act _ _ _ hf,project_act _ _ _ hf,realization_transfer]
    refine ⟨d,?_⟩
    rw [d,realization_channels]

theorem marked_screen (p v : N) (c : TreeN) (M : r173Marking c) :
    ∃ A B : V p, r170OrthonormalFrame p A B ∧
        (∀ x, r171FrameMember p A B x ↔ r173MarkingMember p v c M x) ∧
        ∀ H : R165Endo p, r173Holonomy p v c M H →
        ∃ (q : C) (hq : r173RotationUnit q), Implements p A B H q ∧ Matches p A B H q hq := by
    obtain ⟨A,B,hf,hm,hall⟩ := loop_frame p v c M
    refine ⟨A,B,hf,hm,?_⟩
    intro H hH
    obtain ⟨q,hq,e⟩ := hall H hH
    exact ⟨q,hq,e,implements_match p A B hf H q hq e⟩

theorem marked_separation (p v : N) (c : TreeN) (M : r173Marking c) :
    ∃ (A B : V p) (H G : R165Endo p) (q r : C)
        (hq : r173RotationUnit q) (hr : r173RotationUnit r),
        r170OrthonormalFrame p A B ∧
        (∀ x, r171FrameMember p A B x ↔ r173MarkingMember p v c M x) ∧
        r173Holonomy p v c M H ∧ r173Holonomy p v c M G ∧
        Matches p A B H q hq ∧ Matches p A B G r hr ∧
        (q,r) ≠ (r173RotationInv q,r173RotationInv r) := by
    obtain ⟨A,B,H,G,q,r,hf,hm,hH,hG,hq,hr,e,f,_,_,_,hd⟩ := distinguished_characters p v c M
    exact ⟨A,B,H,G,q,r,hq,hr,hf,hm,hH,hG,implements_match p A B hf H q hq e,
        implements_match p A B hf G r hr f,hd⟩

theorem every_direction (k : R175Coordinates) (hk : metric k k = 𝟘) (ht : 𝟘 < k.y1) :
    ∃ D : Lorentz, D.run ray = k ∧
    (∀ x : Sheets D, modes D (circular D x) = x) ∧
    (∀ w : Plane, circular D (modes D w) = w) := by
    obtain ⟨D,h⟩ := reaches k hk ht
    exact ⟨D,h,modes_circular D,circular_modes D⟩

end CNNA.LoopScreenBridge
