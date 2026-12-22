import ProductGrid

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ProductPorts CNNA.ProductPacket CNNA.ProductCoin CNNA.ProductStep CNNA.ReflectedRouting
namespace CNNA.ProductOrbit

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit

variable (p : N) (site : CNNA.SixArm.Site)

def cellsOf : Packet → List Cell
    | [] => []
    | x::xs => let cs := cellsOf xs; if x.1.cell ∈ cs then cs else x.1.cell::cs

theorem cells_nodup (L : Packet) : (cellsOf L).Nodup := by
    induction L with
    | nil => exact List.Pairwise.nil
    | cons x L ih =>
      unfold cellsOf
      dsimp only
      split
      · exact ih
      · rename_i h
        exact List.nodup_cons.mpr ⟨h,ih⟩

theorem cell_mem (L : Packet) (k : Cell) : k ∈ cellsOf L ↔ ∃ x ∈ L, (x : Entry).1.cell=k := by
    induction L with
    | nil =>
      constructor
      · exact fun h => False.elim (List.not_mem_nil h)
      · rintro ⟨x,h,_⟩
        exact False.elim (List.not_mem_nil h)
    | cons x L ih =>
      unfold cellsOf
      dsimp only
      split
      · rename_i hx
        constructor
        · intro h
          obtain ⟨y,hy,he⟩ := ih.mp h
          exact ⟨y,List.mem_cons.mpr (.inr hy),he⟩
        · rintro ⟨y,hy,he⟩
          rcases List.mem_cons.mp hy with e|e
          · rw [e] at he
            rwa [← he]
          · exact ih.mpr ⟨y,e,he⟩
      · rw [List.mem_cons,ih]
        constructor
        · rintro (e|⟨y,hy,he⟩)
          · exact ⟨x,List.mem_cons.mpr (.inl rfl),e.symm⟩
          · exact ⟨y,List.mem_cons.mpr (.inr hy),he⟩
        · rintro ⟨y,hy,he⟩
          rcases List.mem_cons.mp hy with e|e
          · exact Or.inl ((congrArg (fun a : Entry => a.1.cell) e).symm.trans he).symm
          · exact Or.inr ⟨y,e,he⟩

theorem coeff_missing (L : Packet) (a : Port) (h : a.cell ∉ cellsOf L) : coeff a L=𝟘 := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      have hx : x.1≠a := fun e => h ((cell_mem _ _).mpr ⟨x,List.mem_cons.mpr (.inl rfl),congrArg Port.cell e⟩)
      have hh : a.cell ∉ cellsOf L := fun e => by
        obtain ⟨y,hy,he⟩ := (cell_mem _ _).mp e
        exact h ((cell_mem _ _).mpr ⟨y,List.mem_cons.mpr (.inr hy),he⟩)
      rw [coeff,ite_eq_right hx,zero_add,ih hh]

theorem read_missing (L : Packet) (a : Port) (h : a.cell ∉ cellsOf L) :
        readPort p site (emit p site L) a=𝟘 := by
    rw [read_emit,coeff_missing L a h]

theorem pair_from_read (x y : H p) (h : ∀ a, readPort p site x a=readPort p site y a) (L : Packet) :
        B p x (emit p site L)=B p y (emit p site L) := by
    induction L with
    | nil => exact (omegaHaarCompletion_pair_zero_right _ _).trans (omegaHaarCompletion_pair_zero_right _ _).symm
    | cons a L ih =>
      rw [emit,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,ih]
      unfold atom
      rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
      exact congrArg (fun r : F => a.2*r+B p y (emit p site L)) (h a.1)

theorem emit_ext (L K : Packet)
        (h : ∀ a, readPort p site (emit p site L) a=readPort p site (emit p site K) a) :
        emit p site L=emit p site K := by
    let x := emit p site L
    let y := emit p site K
    let e := D p x y
    have h1 : B p x x=B p y x := pair_from_read p site x y h L
    have h2 : B p x y=B p y y := pair_from_read p site x y h K
    have hz : B p e e=𝟘 := by
      unfold e
      rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_difference_right,h1,h2]
      simp only [add_neg_cancel]
    apply (omegaHaarCompletion_difference_zero_iff p x y).mp
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    exact ((omegaHaarCompletion_pair_self_zero p e).mp hz).trans (omegaHaarCompletion_zero_pinned p).symm

def fullStep (negative : Bool) (u v : C) (L : Packet) : Packet :=
    step negative u v (cellsOf L) L

theorem full_step_pair_self (negative : Bool) (u v : C) (hu : G u) (hv : G v) (L : Packet) :
        B p (emit p site (fullStep negative u v L)) (emit p site (fullStep negative u v L))=
        B p (emit p site L) (emit p site L) :=
    step_pair p site negative u v hu hv (cellsOf L) L L

theorem full_step_contact (negative : Bool) (u v : C) (hu : G u) (hv : G v) (L : Packet)
        (b : Bool) (c : TreeZ) :
        readPort p site (emit p site (fullStep negative u v L)) ⟨⟨b,c,TreeN.zero⟩,true,false⟩=
        signed negative ⟨⟨b,c,TreeN.zero⟩,false,true⟩
          (readPort p site (carrierLayer p site u v (cellsOf L) (emit p site L)) ⟨⟨b,c,TreeN.zero⟩,false,true⟩) :=
    step_route_read p site negative u v hu hv (cellsOf L) L ⟨⟨b,c,TreeN.zero⟩,false,true⟩

theorem missing_matrix (L : Packet) (c : Cell) (h : c ∉ cellsOf L) :
        readMat p site c (emit p site L)=((𝟘,𝟘),(𝟘,𝟘)) := by
    unfold readMat
    rw [read_missing p site L (port c false false) h,read_missing p site L (port c false true) h,
        read_missing p site L (port c true false) h,read_missing p site L (port c true true) h]

theorem zero_matrix (u v : C) : columns u (rows v ((𝟘,𝟘),(𝟘,𝟘)))=((𝟘,𝟘),(𝟘,𝟘)) := by
    unfold columns rows transpose r173RotationMul
    simp only [mul_zero,neg_zero,zero_add]

theorem full_coin_read (u v : C) (hu : G u) (hv : G v) (L : Packet) (c : Cell) :
        readMat p site c (carrierLayer p site u v (cellsOf L) (emit p site L))=
          columns u (rows v (readMat p site c (emit p site L))) := by
    by_cases h : c ∈ cellsOf L
    · exact layer_on p site u v hu hv _ (cells_nodup L) _ c h
    · have hh (a b : Bool) : readPort p site (carrierLayer p site u v (cellsOf L) (emit p site L)) (port c a b)=
            readPort p site (emit p site L) (port c a b) :=
          layer_off p site u v hu hv _ _ _ h
      have he : readMat p site c (carrierLayer p site u v (cellsOf L) (emit p site L))=readMat p site c (emit p site L) := by
        unfold readMat
        rw [hh,hh,hh,hh]
      rw [he,missing_matrix p site L c h,zero_matrix]

theorem mat_ext_port (x y : H p) (a : Port)
        (h : readMat p site a.cell x=readMat p site a.cell y) :
        readPort p site x a=readPort p site y a := by
    rcases a with ⟨c,u,v⟩
    cases u <;> cases v
    · exact congrArg (fun t : Mat => t.1.1) h
    · exact congrArg (fun t : Mat => t.1.2) h
    · exact congrArg (fun t : Mat => t.2.1) h
    · exact congrArg (fun t : Mat => t.2.2) h

theorem full_step_representation (negative : Bool) (u v : C) (hu : G u) (hv : G v)
        (L K : Packet) (h : emit p site L=emit p site K) :
        emit p site (fullStep negative u v L)=emit p site (fullStep negative u v K) := by
    unfold fullStep ProductStep.step
    apply representation_independent
    apply emit_ext
    intro a
    rw [layer_exact p site u v hu hv,layer_exact p site u v hu hv]
    apply mat_ext_port
    rw [full_coin_read p site u v hu hv,full_coin_read p site u v hu hv,h]


theorem covered_coin_read (u v : C) (hu : G u) (hv : G v) (L : Packet) (cs : List Cell)
        (hd : cs.Nodup) (covers : ∀ c, c ∈ cellsOf L → c ∈ cs) (c : Cell) :
        readMat p site c (carrierLayer p site u v cs (emit p site L))=
          columns u (rows v (readMat p site c (emit p site L))) := by
    by_cases h : c ∈ cs
    · exact layer_on p site u v hu hv cs hd _ c h
    · have hh (a b : Bool) : readPort p site (carrierLayer p site u v cs (emit p site L)) (port c a b)=
            readPort p site (emit p site L) (port c a b) :=
          layer_off p site u v hu hv cs _ _ h
      have he : readMat p site c (carrierLayer p site u v cs (emit p site L))=readMat p site c (emit p site L) := by
        unfold readMat
        rw [hh,hh,hh,hh]
      rw [he,missing_matrix p site L c (fun e => h (covers c e)),zero_matrix]

theorem full_step_cover (negative : Bool) (u v : C) (hu : G u) (hv : G v) (L : Packet)
        (cs : List Cell) (hd : cs.Nodup) (covers : ∀ c, c ∈ cellsOf L → c ∈ cs) :
        emit p site (fullStep negative u v L)=emit p site (ProductStep.step negative u v cs L) := by
    unfold fullStep ProductStep.step
    apply representation_independent
    apply emit_ext
    intro a
    rw [layer_exact p site u v hu hv,layer_exact p site u v hu hv]
    apply mat_ext_port
    rw [full_coin_read p site u v hu hv,covered_coin_read p site u v hu hv L cs hd covers]

theorem full_pair (negative : Bool) (u v : C) (hu : G u) (hv : G v) (L K : Packet) :
        B p (emit p site (fullStep negative u v L)) (emit p site (fullStep negative u v K))=
        B p (emit p site L) (emit p site K) := by
    let cs := cellsOf (L++K)
    have hd : cs.Nodup := cells_nodup _
    have hL (c : Cell) (h : c ∈ cellsOf L) : c ∈ cs := by
        obtain ⟨a,ha,he⟩ := (cell_mem _ _).mp h
        exact (cell_mem _ _).mpr ⟨a,List.mem_append.mpr (.inl ha),he⟩
    have hK (c : Cell) (h : c ∈ cellsOf K) : c ∈ cs := by
        obtain ⟨a,ha,he⟩ := (cell_mem _ _).mp h
        exact (cell_mem _ _).mpr ⟨a,List.mem_append.mpr (.inr ha),he⟩
    rw [full_step_cover p site negative u v hu hv L cs hd hL,
        full_step_cover p site negative u v hu hv K cs hd hK,
        step_pair p site negative u v hu hv]

def orbit (negative : Bool) (u v : C) (L : Packet) : TreeN → Packet
    | [] => L
    | _::n => fullStep negative u v (orbit negative u v L n)

theorem orbit_energy (negative : Bool) (u v : C) (hu : G u) (hv : G v) (L : Packet) (n : TreeN) :
        omegaHaarCompletion_energy p (emit p site (orbit negative u v L n)) =
        omegaHaarCompletion_energy p (emit p site L) := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    induction n with
    | nil => rfl
    | cons a n ih => rw [orbit,full_step_pair_self p site negative u v hu hv,ih]

theorem orbit_pair (negative : Bool) (u v : C) (hu : G u) (hv : G v) (L K : Packet) (n : TreeN) :
        B p (emit p site (orbit negative u v L n)) (emit p site (orbit negative u v K n))=
        B p (emit p site L) (emit p site K) := by
    induction n with
    | nil => rfl
    | cons a n ih => rw [orbit,orbit,full_pair p site negative u v hu hv,ih]

theorem orbit_representation (negative : Bool) (u v : C) (hu : G u) (hv : G v)
        (L K : Packet) (h : emit p site L=emit p site K) (n : TreeN) :
        emit p site (orbit negative u v L n)=emit p site (orbit negative u v K n) := by
    induction n with
    | nil => exact h
    | cons a n ih =>
      rw [orbit,orbit]
      exact full_step_representation p site negative u v hu hv _ _ ih

end CNNA.ProductOrbit
