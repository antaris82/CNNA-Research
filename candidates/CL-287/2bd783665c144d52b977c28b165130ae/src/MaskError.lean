import ReadError

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex ListOps CNNA.PaperFNativeSampling
open CNNA.TwinMirror CNNA.MirrorReadout CNNA.Recombination CNNA.MirrorVisibility CNNA.ReadError
namespace CNNA.MaskError

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Δ" => omegaHaarCompletion_difference
local notation "D" => r173RotationNorm
local notation "C" => r173RotationCoord

variable (p : N)

theorem bessel {α : Type} (L : List α) (u : α → H p)
        (hp : L.Pairwise (fun i j => B p (u i) (u j) = 𝟘))
        (hu : ∀ i, i ∈ L → B p (u i) (u i) = 𝟙) (x : H p) :
        energy L (fun i => B p x (u i)) ≤ B p x x := by
    induction L generalizing x with
    | nil => exact omegaHaarCompletion_pair_nonneg p x
    | cons i is ih =>
        obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hp
        let a := B p x (u i)
        let y := Δ p x (S p a (u i))
        have hread (j : α) (hj : j ∈ is) : B p y (u j) = B p x (u j) := by
            unfold y
            rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,h₁ j hj,mul_zero,neg_zero,add_zero]
        have he : B p y y = B p x x+ -(a*a) := by
            unfold y
            rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
                omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_left,
                omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
                omegaHaarCompletion_pair_scale_right,hu i (List.mem_cons.mpr (.inl rfl)),
                omegaHaarCompletion_pair_comm p (u i) x,mul_one]
            change B p x x+ -(a*a)+ -(a*a+ -(a*a)) = _
            rw [add_neg_cancel,neg_zero,add_zero]
        have h := ih h₂ (fun j hj => hu j (List.mem_cons.mpr (.inr hj))) y
        rw [he] at h
        have hEq : energy is (fun j => B p y (u j)) = energy is (fun j => B p x (u j)) := by
            unfold CNNA.ReadError.energy
            apply sumRL_congr
            intro j hj
            dsimp only
            rw [hread j (mem_of_InL hj)]
        rw [hEq] at h
        have ht := TreeR.add_le_add_right (a*a) h
        rw [LocalStar.sub_add_cancel',add_comm] at ht
        exact ht

def obs {n : TreeN} (j : Slot n) : List (H p × Bool) :=
    [(probe p j (l₁ j),true),(probe p j (l₂ j),true),(probe p j (r₁ j),false),(probe p j (r₂ j),false)]

def observations {n : TreeN} : List (Slot n) → List (H p × Bool)
    | [] => []
    | j::js => obs p j ++ observations js

theorem obs_unit {n : TreeN} (j : Slot n) (v : H p × Bool) (hv : v ∈ obs p j) : B p v.1 v.1 = 𝟙 := by
    unfold obs at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> exact probe_self p j _

theorem obs_pairwise {n : TreeN} (j : Slot n) :
        (obs p j).Pairwise (fun a b => B p a.1 b.1 = 𝟘) := by
    unfold obs
    apply List.pairwise_cons.mpr
    constructor
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact probe_off p j (ldiff j)
      · exact probe_off p j (lr₁ j)
      · exact probe_off p j (lr₂ j)
    apply List.pairwise_cons.mpr
    constructor
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact probe_off p j (lr₃ j)
      · exact probe_off p j (lr₄ j)
    apply List.pairwise_cons.mpr
    constructor
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      subst v
      exact probe_off p j (rdiff j)
    apply List.pairwise_cons.mpr
    exact ⟨fun v hv => False.elim (List.not_mem_nil hv),List.Pairwise.nil⟩

theorem obs_cross {n : TreeN} (j k : Slot n) (h : age j ≠ age k)
        (v w : H p × Bool) (hv : v ∈ obs p j) (hw : w ∈ obs p k) : B p v.1 w.1 = 𝟘 := by
    unfold obs at hv hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv hw
    rcases hv with rfl|rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl|rfl <;> exact probe_cross p j k _ _ h

theorem observations_member {n : TreeN} (L : List (Slot n)) (v : H p × Bool)
        (hv : v ∈ observations p L) : ∃ j, j ∈ L ∧ v ∈ obs p j := by
    induction L with
    | nil => exact False.elim (List.not_mem_nil hv)
    | cons i is ih =>
        change v ∈ obs p i ++ observations p is at hv
        rcases List.mem_append.mp hv with h|h
        · exact ⟨i,List.mem_cons.mpr (.inl rfl),h⟩
        · obtain ⟨j,hj,hv⟩ := ih h
          exact ⟨j,List.mem_cons.mpr (.inr hj),hv⟩

theorem observations_unit {n : TreeN} (L : List (Slot n)) (v : H p × Bool)
        (hv : v ∈ observations p L) : B p v.1 v.1 = 𝟙 := by
    obtain ⟨j,_,hj⟩ := observations_member p L v hv
    exact obs_unit p j v hj

theorem observations_pairwise {n : TreeN} (L : List (Slot n))
        (hd : L.Pairwise (fun i j => age i ≠ age j)) :
        (observations p L).Pairwise (fun a b => B p a.1 b.1 = 𝟘) := by
    induction L with
    | nil => exact List.Pairwise.nil
    | cons i is ih =>
        obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hd
        change (obs p i ++ observations p is).Pairwise _
        refine List.pairwise_append.mpr ⟨obs_pairwise p i,ih h₂,?_⟩
        intro v hv w hw
        obtain ⟨j,hj,hw⟩ := observations_member p is w hw
        exact obs_cross p i j (h₁ j hj) v w hv hw

def reading (x : H p) (e : H p × Bool) := B p x e.1

def sign (e : H p × Bool) : F := if e.2 then 𝟙 else -𝟙
theorem sign_sq (e : H p × Bool) : sign p e*sign p e = 𝟙 := by
    cases e with
    | mk x b =>
        cases b
        · change (-𝟙 : F)*(-𝟙) = 𝟙
          rw [r67C_id7,one_mul]
        · exact one_mul (𝟙 : F)

theorem read_bound {n : TreeN} (L : List (Slot n))
        (hd : L.Pairwise (fun i j => age i ≠ age j)) (x y : H p) :
        energy (observations p L) (fun e => reading p x e+ -(reading p y e)) ≤
            B p (Δ p x y) (Δ p x y) := by
    have h := bessel p (observations p L) Prod.fst (observations_pairwise p L hd)
        (observations_unit p L) (Δ p x y)
    have he : energy (observations p L) (fun e => B p (Δ p x y) e.1) =
            energy (observations p L) (fun e => reading p x e+ -(reading p y e)) := by
        unfold CNNA.ReadError.energy
        apply sumRL_congr
        intro e _
        dsimp only
        rw [omegaHaarCompletion_pair_difference_left]
        rfl
    rw [he] at h
    exact h

theorem normalized_mask_error {n : TreeN} (L : List (Slot n))
        (hd : L.Pairwise (fun i j => age i ≠ age j)) (x y : H p)
        (f g : H p × Bool → F) (a b d : F)
        (hf : energy (observations p L) f = 𝟙) (hg : energy (observations p L) g = 𝟙)
        (hx : ∀ e, reading p x e = a*f e) (hy : ∀ e, reading p y e = b*g e)
        (hxy : B p (Δ p x y) (Δ p x y) ≤ d) :
        a*a*((contrast (observations p L) (sign p) f+ -(contrast (observations p L) (sign p) g))*
            (contrast (observations p L) (sign p) f+ -(contrast (observations p L) (sign p) g))) ≤ CNNA.ReadError.four*d := by
    have h := read_bound p L hd x y
    have he : energy (observations p L) (fun e => reading p x e+ -(reading p y e)) =
        energy (observations p L) (fun e => a*f e+ -(b*g e)) := by
        unfold CNNA.ReadError.energy
        apply sumRL_congr
        intro e _
        dsimp only
        rw [hx,hy]
    rw [he] at h
    exact normalized_error _ _ _ _ a b d (c109_mul_self_nonneg a) hf hg (sign_sq p) (TreeR.le_trans h hxy)


def maskEnergy {n : TreeN} (L : List (Slot n)) (x : H p) :=
    energy (observations p L) (reading p x)

def maskContrast {n : TreeN} (L : List (Slot n)) (x : H p) :=
    contrast (observations p L) (sign p) (reading p x)

theorem obs_energy {n : TreeN} (L : List (Slot n)) (x : H p) :
        maskEnergy p L x = sumRL L (fun j => D (left p j x)+ D (right p j x)) := by
    induction L with
    | nil => rfl
    | cons j js ih =>
        change sumRL (obs p j ++ observations p js) (fun e => reading p x e*reading p x e) = _
        rw [show obs p j ++ observations p js = appL (obs p j) (observations p js) from rfl,sumRL_appL]
        change sumRL (obs p j) (fun e => reading p x e*reading p x e)+maskEnergy p js x = _
        rw [ih,sumRL_cons]
        unfold obs
        simp only [sumRL_cons,sumRL_nil,add_zero]
        change coord p j (l₁ j) x*coord p j (l₁ j) x+
            (coord p j (l₂ j) x*coord p j (l₂ j) x+
            (coord p j (r₁ j) x*coord p j (r₁ j) x+coord p j (r₂ j) x*coord p j (r₂ j) x))+
            sumRL js (fun j => D (left p j x)+D (right p j x)) = _
        rw [← add_assoc]
        rfl

theorem obs_contrast {n : TreeN} (L : List (Slot n)) (x : H p) :
        maskContrast p L x = sumRL L (fun j => D (left p j x)+ -(D (right p j x))) := by
    induction L with
    | nil => rfl
    | cons j js ih =>
        change sumRL (obs p j ++ observations p js) (fun e => sign p e*(reading p x e*reading p x e)) = _
        rw [show obs p j ++ observations p js = appL (obs p j) (observations p js) from rfl,sumRL_appL]
        change sumRL (obs p j) (fun e => sign p e*(reading p x e*reading p x e))+maskContrast p js x = _
        rw [ih,sumRL_cons]
        unfold obs
        simp only [sumRL_cons,sumRL_nil,add_zero,sign,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_mul]
        change coord p j (l₁ j) x*coord p j (l₁ j) x+
            (coord p j (l₂ j) x*coord p j (l₂ j) x+
            (-(coord p j (r₁ j) x*coord p j (r₁ j) x)+ -(coord p j (r₂ j) x*coord p j (r₂ j) x)))+
            sumRL js (fun j => D (left p j x)+ -(D (right p j x))) = _
        rw [← neg_add,← add_assoc]
        rfl

theorem contrast_scale {α : Type} (L : List α) (a : F) (sg f : α → F) :
        contrast L sg (fun k => a*f k) = a*a*contrast L sg f := by
    unfold contrast
    rw [← sumRL_mul_left]
    apply sumRL_congr
    intro k _
    dsimp only
    rw [mul_mul_mul_comm a (f k) a (f k),← mul_assoc,mul_comm (sg k) (a*a),mul_assoc]

theorem normalized_exists {n : TreeN} (L : List (Slot n)) (x y : H p)
        (hd : L.Pairwise (fun i j => age i ≠ age j)) (d : F)
        (hxy : B p (Δ p x y) (Δ p x y) ≤ d) (hm : d < maskEnergy p L x)
        (hpos : 𝟘 < maskEnergy p L x) :
        ∃ v w : F, maskContrast p L x = maskEnergy p L x*v ∧
            maskContrast p L y = maskEnergy p L y*w ∧
            𝟘 < maskEnergy p L y ∧
            maskEnergy p L x*((v+ -w)*(v+ -w)) ≤ CNNA.ReadError.four*d := by
    have h := TreeR.le_trans (read_bound p L hd x y) hxy
    have hy := positive_observed (observations p L) (reading p x) (reading p y) d h hm hpos
    obtain ⟨a,ha,hae,f,hf,hx⟩ := normalization (observations p L) (reading p x) hpos
    obtain ⟨b,hb,hbe,g,hg,hy'⟩ := normalization (observations p L) (reading p y) hy
    refine ⟨contrast (observations p L) (sign p) f,contrast (observations p L) (sign p) g,?_,?_,hy,?_⟩
    · unfold maskContrast
      have e : reading p x = fun k => a*f k := funext hx
      rw [e,contrast_scale,hae]
      rfl
    · unfold maskContrast
      have e : reading p y = fun k => b*g k := funext hy'
      rw [e,contrast_scale,hbe]
      rfl
    · have h' := normalized_mask_error p L hd x y f g a b d hf hg hx hy' hxy
      rw [hae] at h'
      exact h'

theorem mask_transport_dist {n : TreeN} (L : List (Slot n)) (z q : C) (b : TreeN)
        (hz : r173RotationUnit z) (hq : r173RotationUnit q) (x y : H p) :
        let v := maskGate p q (TwinMirror.orbit p b z x n) L
        let w := maskGate p q (TwinMirror.orbit p b z y n) L
        B p (Δ p v w) (Δ p v w) = B p (Δ p x y) (Δ p x y) := by
    dsimp only
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        mask_pair p q hq,orbit_pair p b z hz]

theorem prepared_mass {n : TreeN} (L : List (Slot n)) (z q : C) (b : TreeN)
        (hz : r173RotationUnit z) (hq : r173RotationUnit q)
        (hd : L.Pairwise (fun i j => age i ≠ age j)) :
        maskEnergy p L (maskGate p q (state p b z n) L) = totalMass b L := by
    rw [obs_energy,sumRL_add]
    exact mask_total p b z q hz hq L hd

theorem prepared_contrast {n : TreeN} (L : List (Slot n)) (z q : C) (b : TreeN)
        (hz : r173RotationUnit z) (hq : r173RotationUnit q)
        (hd : L.Pairwise (fun i j => age i ≠ age j)) :
        maskContrast p L (maskGate p q (state p b z n) L) =
            (r173RotationMul q (overlapRead b z L)).1 := by
    rw [obs_contrast,sumRL_add,sumRL_neg]
    exact mask_contrast p b z q hz hq L hd

theorem preparation_error {n : TreeN} (L : List (Slot n)) (z q : C) (b : TreeN)
        (hz : r173RotationUnit z) (hq : r173RotationUnit q)
        (hd : L.Pairwise (fun i j => age i ≠ age j)) (y : H p) (d : F)
        (hy : B p (Δ p (preparation p half) y) (Δ p (preparation p half) y) ≤ d)
        (hm : d < totalMass b L) (hpos : 𝟘 < totalMass b L) :
        let w := maskGate p q (TwinMirror.orbit p b z y n) L
        ∃ v v' : F, (r173RotationMul q (overlapRead b z L)).1 = totalMass b L*v ∧
            maskContrast p L w = maskEnergy p L w*v' ∧ 𝟘 < maskEnergy p L w ∧
            totalMass b L*((v+ -v')*(v+ -v')) ≤ CNNA.ReadError.four*d := by
    let x := maskGate p q (state p b z n) L
    let w := maskGate p q (TwinMirror.orbit p b z y n) L
    have h := mask_transport_dist p L z q b hz hq (preparation p half) y
    change B p (Δ p x w) (Δ p x w) = _ at h
    have he := prepared_mass p L z q b hz hq hd
    change maskEnergy p L x = _ at he
    have h' := normalized_exists p L x w hd d (by rw [h]; exact hy) (by rw [he]; exact hm) (by rw [he]; exact hpos)
    obtain ⟨v,v',hv,hv',hp,herr⟩ := h'
    have hc := prepared_contrast p L z q b hz hq hd
    change maskContrast p L x = _ at hc
    rw [he,hc] at hv
    rw [he] at herr
    exact ⟨v,v',hv,hv',hp,herr⟩

end CNNA.MaskError

