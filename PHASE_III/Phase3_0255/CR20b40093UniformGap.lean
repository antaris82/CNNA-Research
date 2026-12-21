import Phase3_0255.CR20b40093MarkGap

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.MovingSupport CNNA.MarkGap

namespace CNNA.UniformGap

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => OmegaOrientedEdge o
local notation "P" => omegaParent o
local notation "S" => omegaStep o
local notation "I" => OmegaHaarAnchorIndex
local notation "C" => r164EdgeCoord
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Sum" => SComplex.sumRL
local notation "W" => omegaSectorWords
local notation "L" => omegaWordLevelCount
local notation "R" => r73HaarSqDist
local notation "G" => r174PlaneProjection
local notation "U" => omegaHaarNamedEnergyCompletion_pinned
local notation "Y" => omegaHaarCompletion_energy
local notation "Eon" => omegaRealEnergyOn
local notation "two" => s (s o)
local notation "three" => s (s (s o))
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def front (q : TreeN) (e : E) := omegaSectorLevelEdges o (S e.1 e.2) q two

def ancestor (f : E) : E := (P (P (P f.1)),omegaIncoming o (P (P f.1)))

theorem from_front (q : TreeN) (e f : E) (h : InL f (front q e)) : ancestor f = e := by
    obtain ⟨w,c,hw,he⟩ := omegaSectorLevelEdges_member _ _ _ _ _ h
    rcases w with _|⟨d,_|⟨b,_|⟨_,_⟩⟩⟩
    · cases hw
    · cases hw
    · rw [he]
      rcases e with ⟨u,a⟩
      change (P (P (P (S (S (S u a) b.idx) d.idx))),
              omegaIncoming o (P (P (S (S (S u a) b.idx) d.idx)))) = (u,a)
      rw [omegaParent_step,omegaParent_step,omegaChildStar_parentEdge]
    · cases hw

theorem distinct (q : TreeN) (l : List E) (hl : NodupL l) : NodupL (bindL (front q) l) :=
    omegaNodup_bindL_on l _ hl (fun _ _ => omegaSectorLevelEdges_nodup _ _ _ _)
      (fun a b _ _ f ha hb => (from_front q a f ha).symm.trans (from_front q b f hb))

def width (i : I) := s (s i.b)

def factor (i : I) : K := TreeR.ofQ (L (width i) three)

theorem positive (i : I) : 𝟘 ≤ factor i :=
    TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) (count_ge_one _ _)

variable (p : N)

def cost (x : V p) (e : E) := C p x e * C p x e

def area (x : V p) (l : List E) := Sum l (cost p x)

theorem area_eq (x : V p) (l : List E) :
    area p x l = Eon (U p x).potential l := by
    unfold area omegaRealEnergyOn
    apply SComplex.sumRL_congr
    intro e _
    rw [cost,r164EdgeCoord_drop]
    rfl

theorem area_le (x : V p) (l : List E) (hl : NodupL l) : area p x l ≤ Y p x := by
    rw [area_eq]
    exact (omegaHaarCompletion_energy_exact p x).1 _ ⟨_,hl,rfl⟩

theorem frontier (i : I) (x : V p) (e : E) :
    let a := flux p (width i) three x (S e.1 e.2)
    a * a ≤ factor i * area p x (front (width i) e) := by
    let q := width i
    let u := S e.1 e.2
    let f := fun w : Word (Child q) => MarkGap.incoming p x (omegaSelectedWordNode o u w)
    have hc := r61C_sumRL_cauchySchwarz (fun _ => 𝟙) f (W q three)
    have ht : Sum (W q three) (fun _ => (𝟙 : K)) = factor i := by
      rw [← TreeR.ofQ_one,SComplex.sumRL_ofQ,omegaSectorWords_sum,omegaWordLevelSum_const,mul_one]
      rfl
    simp only [one_mul,ht] at hc
    intro a
    rw [area_eq,front,← omegaRealSectorIncomingSquares_succ]
    simp only [f,MarkGap.incoming,r164EdgeCoord_drop] at hc
    unfold a flux
    simp only [MarkGap.incoming,r164EdgeCoord_drop]
    exact hc

theorem local_cost (i : I) (x : V p) (h : Fixed p i x) (y : V p) (hy : localised p y) (e : E) :
    cost p x e ≤ cost p (D p x y) e + factor i * area p (D p x y) (front (width i) e) := by
    obtain ⟨v,k,m,hm⟩ := hy
    rcases e with ⟨u,a⟩
    rcases membership (u,a) (support v k m) with hn|hn
    · have he : flux p (width i) three (D p x y) (S u a) = C p x (u,a) := by
        refine Eq.trans ?_ ((flux_eq p i x h (S u a) three).trans (incoming_step p x u a))
        rw [flux_three,flux_three]
        apply SComplex.sumRL_congr
        intro b _
        apply SComplex.sumRL_congr
        intro d _
        apply SComplex.sumRL_congr
        intro f _
        have hh := hm (S (S (S u a) b.idx) d.idx,f.idx)
          (fun h₁ => beyond u v k a b.idx d.idx (bound _ _ _ _ hn) (bound _ _ _ _ h₁))
        unfold r164EdgeCoord at hh ⊢
        rw [omegaHaarCompletion_pair_difference_left,hh,neg_zero,add_zero]
      have ht := frontier p i (D p x y) (u,a)
      dsimp only at ht
      rw [he] at ht
      have hh := TreeR.add_le_add (omegaReal_square_nonneg (C p (D p x y) (u,a))) ht
      rw [zero_add] at hh
      exact hh
    · have he : cost p (D p x y) (u,a) = cost p x (u,a) := by
        have hh := hm _ hn
        unfold cost r164EdgeCoord
        unfold r164EdgeCoord at hh
        rw [omegaHaarCompletion_pair_difference_left,hh,neg_zero,add_zero]
      rw [he,area_eq]
      have hh := TreeR.mul_le_mul_of_nonneg_left (positive i)
        (omegaRealEnergyOn_nonneg (U p (D p x y)).potential (front (width i) (u,a)))
      rw [mul_zero] at hh
      have ht := TreeR.add_le_add_left (cost p x (u,a)) hh
      rw [add_zero] at ht
      exact ht

theorem uniform (i : I) (x : V p) (h : Fixed p i x) (y : V p) (hy : localised p y) :
    B p x x ≤ (𝟙 + factor i) * R p x y := by
    rw [omegaHaarCompletion_pair_self]
    apply (omegaHaarCompletion_energy_exact p x).2
    rintro _ ⟨l,hl,rfl⟩
    rw [← area_eq]
    let z := D p x y
    have hc := SComplex.sumRL_le l (fun e _ => local_cost p i x h y hy e)
    rw [SComplex.sumRL_add,SComplex.sumRL_mul_left] at hc
    have hb : Sum l (fun e => area p z (front (width i) e)) ≤ Y p z := by
        have hh := area_le p z _ (distinct (width i) l hl)
        rw [area,SComplex.sumRL_bindL] at hh
        exact hh
    rw [right_distrib,one_mul]
    exact TreeR.le_trans hc (TreeR.add_le_add (area_le p z l hl)
      (TreeR.mul_le_mul_of_nonneg_left (positive i) hb))

theorem uniform_plane (i : I) (x : V p) (h : Fixed p i x) (d g : V p)
    (hf : r170OrthonormalFrame p d g) (hm : plane p d g) :
    B p x x ≤ (𝟙 + factor i) * (B p x x + -B p (G p d g x) (G p d g x)) := by
    have hh := uniform p i x h _ (projected p d g x hm)
    rw [sq,proj_pair p x d g hf,add_neg_cancel,neg_zero,add_zero] at hh
    exact hh

open CNNA.PaperFO6Concurrent (Ports)
open CNNA.PhasePackets

variable (c : Ports) (b : TreeN) (t : K) (weak : Bool)

local notation "r" => (cl104A b * cl104A b)
local notation "J" => Joint p c b t weak

theorem uniform_joint (ht : (𝟙+r)*t=𝟙) (x : V p) (h : J x) (y : V p) (hy : localised p y) :
    B p x x ≤ (𝟙 + factor (anchor c)) * R p x y :=
    uniform p _ x (joint_fixed p c b t ht weak _ h) y hy

theorem uniform_orbit (ht : (𝟙+r)*t=𝟙) (first : Bool) (n : TreeN) (y : V p) (hy : localised p y) :
    𝟙 ≤ (𝟙 + factor (anchor c)) * R p (MemoryLaw.evolve p c b t weak first n) y := by
    have hu := uniform_joint p c b t weak ht _
        (cyclic_joint p c b t weak first _ (evolve_cyclic p c b t weak first n)) y hy
    have he := MemoryLaw.unit p c b t ht weak first n
    dsimp only at he
    rw [he] at hu
    exact hu

theorem uniform_packet (z : r173RotationCoord) (v : LoopCharacters.Plane) (j n : TreeN)
    (y : Space p) (hy : localised p y.1 ∧ localised p y.2) :
    let x := packet p c z v j n
    mass p x ≤ (𝟙 + factor (anchor c)) * (R p x.1 y.1 + R p x.2 y.2) := by
    intro x
    obtain ⟨u,ht⟩ := MemoryLaw.normalizer o
    have hj := HelicityTest.joint_packet p c o u false ht z v j n
    rw [left_distrib]
    exact TreeR.add_le_add (uniform_joint p _ _ _ _ ht _ hj.1 _ hy.1)
                           (uniform_joint p _ _ _ _ ht _ hj.2 _ hy.2)

theorem circular_gap (z : r173RotationCoord) (hz : r173RotationUnit z) (minus : Bool) (j n : TreeN)
    (y : Space p) (hy : localised p y.1 ∧ localised p y.2) :
    let x := packet p c z (circular minus) j n
    natR n * (𝟙+𝟙) ≤ (𝟙 + factor (anchor c)) * (R p x.1 y.1 + R p x.2 y.2) := by
    have h := uniform_packet p c z (circular minus) j n y hy
    dsimp only at h
    rw [mass_packet p c z hz,circular_size] at h
    exact h

end CNNA.UniformGap
