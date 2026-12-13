import Phase3_0196.GenesisDRPPolynomialBudget

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "C" => ffFoilRaceCell

def ffWordBankMode (p v : N) (b : TreeN) (c : Child (r248Arity b)) (j : TreeN) : H p :=
    ffBufferMode p v b (ffBufferWord b c j)

def ffWordBank (p v : N) (b : TreeN) (c : Child (r248Arity b)) : TreeN → List F → H p
    | _, [] => Z p
    | j, a :: as => A p (S p a (ffWordBankMode p v b c j)) (ffWordBank p v b c (s j) as)

def ffWordSquares : List F → F
    | [] => 𝟘
    | a :: as => a*a+ffWordSquares as

theorem ff_wb_earlier_mode_zero (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (i j : TreeN) (h : TreeN.PathLT i j) (xs : List F) :
    B p (ffWordBankMode p v b c i) (ffWordBank p v b c j xs) = 𝟘 := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons a xs ih =>
      change B p (ffWordBankMode p v b c i)
        (A p (S p a (ffWordBankMode p v b c j)) (ffWordBank p v b c (s j) xs)) = 𝟘
      have hg := (ff_buffer_arm_gram p v b c).2 i j (TreeN.ne_of_lt h)
      change B p (ffWordBankMode p v b c i) (ffWordBankMode p v b c j) = 𝟘 at hg
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hg,
        ih (s j) (TreeN.lt_trans h (TreeN.lt_succ_self j)),mul_zero,add_zero]

theorem ff_wb_head_read (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (j : TreeN) (a : F) (xs : List F) :
    B p (ffWordBankMode p v b c j) (ffWordBank p v b c j (a :: xs)) = a := by
    change B p (ffWordBankMode p v b c j)
      (A p (S p a (ffWordBankMode p v b c j)) (ffWordBank p v b c (s j) xs)) = a
    have hg := (ff_buffer_arm_gram p v b c).1 j
    change B p (ffWordBankMode p v b c j) (ffWordBankMode p v b c j) = 𝟙 at hg
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hg,
      ff_wb_earlier_mode_zero p v b c j (s j) (TreeN.lt_succ_self j),mul_one,add_zero]

theorem ff_wb_energy (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (j : TreeN) (xs : List F) : E p (ffWordBank p v b c j xs) = ffWordSquares xs := by
    induction xs generalizing j with
    | nil =>
      change E p (Z p) = 𝟘
      rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
    | cons a xs ih =>
      change E p (A p (S p a (ffWordBankMode p v b c j)) (ffWordBank p v b c (s j) xs)) = _
      rw [omegaHaarCompletion_add_comm,ff_rp_add_scaled_energy,ih (s j)]
      have hg := (ff_buffer_arm_gram p v b c).1 j
      change B p (ffWordBankMode p v b c j) (ffWordBankMode p v b c j) = 𝟙 at hg
      rw [omegaHaarCompletion_pair_comm p (ffWordBank p v b c (s j) xs),ff_wb_earlier_mode_zero p v b c j (s j)
        (TreeN.lt_succ_self j),← omegaHaarCompletion_pair_self,hg,mul_one,add_zero,mul_zero,add_zero,add_comm]
      rfl

theorem ff_wb_local (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (j : TreeN) (xs : List F) : P p (ffBufferRead v b c) (ffWordBank p v b c j xs) =
      ffWordBank p v b c j xs := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_reminimize_zero p (ffBufferRead v b c)
    | cons a xs ih =>
      change P p (ffBufferRead v b c)
        (A p (S p a (ffWordBankMode p v b c j)) (ffWordBank p v b c (s j) xs)) = _
      rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,ih (s j)]
      unfold ffWordBankMode
      rw [ff_buffer_read_same]
      rfl

theorem ff_wb_other_arm_zero (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (h : c ≠ d) (i j : TreeN) (xs : List F) :
    B p (ffWordBankMode p v b c i) (ffWordBank p v b d j xs) = 𝟘 := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons a xs ih =>
      change B p (ffWordBankMode p v b c i)
        (A p (S p a (ffWordBankMode p v b d j)) (ffWordBank p v b d (s j) xs)) = 𝟘
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,ih (s j), add_zero]
      unfold ffWordBankMode
      rw [ff_buffer_arms_orthogonal p v b c d h,mul_zero]

structure FFWordPacket where
    sourceLeft : TreeN
    restLeft : TreeN
    amp : F

def ffWordStage (source : Bool) (a b : F) : List FFWordPacket → List FFWordPacket
    | [] => []
    | ⟨k,j,x⟩ :: xs =>
      (if source then ⟨s k,j,a*x⟩ else ⟨k,s j,a*x⟩) ::
      ⟨k,j,b*x⟩ :: ffWordStage source a b xs

def ffWordLayers (a b c d : F) : List Bool → List FFWordPacket → List FFWordPacket
    | [], xs => xs
    | true :: ts, xs => ffWordLayers a b c d ts (ffWordStage true a b xs)
    | false :: ts, xs => ffWordLayers a b c d ts (ffWordStage false c d xs)

def ffWordBit (k j : TreeN) : Ordering :=
    if TreeN.PathLT j k then .gt else if TreeN.PathLT k j then .lt else .eq

def ffWordMasked (r : Ordering) (xs : List FFWordPacket) : List F :=
    xs.map (fun x => if ffWordBit x.sourceLeft x.restLeft == r then x.amp else 𝟘)

private def k0 : PE := PE.var TreeN.zero
private def k1 : PE := PE.var (TreeN.succ TreeN.zero)
private def k2 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
private def k3 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
private def k4 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
private def k5 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))

private theorem stageEnergyCert : polyCheck
    ((k0*k2)*(k0*k2)+((k1*k2)*(k1*k2)+k3))
    ((k0*k0+k1*k1)*(k2*k2)+k3) = true := by decide +kernel

theorem ff_wb_stage_budget (src : Bool) (a b : F) (h : a*a+b*b = 𝟙) (xs : List FFWordPacket) :
    ffWordSquares ((ffWordStage src a b xs).map FFWordPacket.amp) =
      ffWordSquares (xs.map FFWordPacket.amp) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨k,j,z⟩
      cases src <;>
        change (a*z)*(a*z)+((b*z)*(b*z)+ffWordSquares ((ffWordStage _ a b xs).map FFWordPacket.amp)) =
          z*z+ffWordSquares (xs.map FFWordPacket.amp) <;>
        rw [ih] <;> 
        have he := polyCheck_sound (ρ := lookup [a,b,z,ffWordSquares (xs.map FFWordPacket.amp)]) stageEnergyCert <;>
        change (a*z)*(a*z)+((b*z)*(b*z)+ffWordSquares (xs.map FFWordPacket.amp)) =
          (a*a+b*b)*(z*z)+ffWordSquares (xs.map FFWordPacket.amp) at he <;>
        rw [h,one_mul] at he <;> exact he

theorem ff_wb_layer_budget (a b c d : F) (ha : a*a+b*b = 𝟙) (hb : c*c+d*d = 𝟙)
    (ts : List Bool) (xs : List FFWordPacket) :
    ffWordSquares ((ffWordLayers a b c d ts xs).map FFWordPacket.amp) =
      ffWordSquares (xs.map FFWordPacket.amp) := by
    induction ts generalizing xs with
    | nil => rfl
    | cons src ts ih =>
      cases src
      · change ffWordSquares ((ffWordLayers a b c d ts (ffWordStage false c d xs)).map FFWordPacket.amp) = _
        rw [ih,ff_wb_stage_budget false c d hb]
      · change ffWordSquares ((ffWordLayers a b c d ts (ffWordStage true a b xs)).map FFWordPacket.amp) = _
        rw [ih,ff_wb_stage_budget true a b ha]

theorem ff_wb_native_product_energy (p v : N) (n : TreeN) (d : Child (r248Arity n))
    (a b c e : F) (ha : a*a+b*b = 𝟙) (hb : c*c+e*e = 𝟙) (ts : List Bool) :
    E p (ffWordBank p v n d o
      ((ffWordLayers a b c e ts [⟨o,o,𝟙⟩]).map FFWordPacket.amp)) = 𝟙 := by
    rw [ff_wb_energy,ff_wb_layer_budget a b c e ha hb]
    change (𝟙 : F)*𝟙 + 𝟘 = 𝟙
    rw [one_mul,add_zero]

def ffWordUnsplit (a b : F) : List FFWordPacket → List F
    | x :: y :: xs => (a*x.amp+b*y.amp) :: ffWordUnsplit a b xs
    | _ => []

private theorem stageInverseCert : polyCheck
    (k0*(k0*k2)+k1*(k1*k2)) ((k0*k0+k1*k1)*k2) = true := by decide +kernel

theorem ff_wb_stage_left_inverse (src : Bool) (a b : F) (h : a*a+b*b = 𝟙)
    (xs : List FFWordPacket) :
    ffWordUnsplit a b (ffWordStage src a b xs) = xs.map FFWordPacket.amp := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨k,j,z⟩
      have he := polyCheck_sound (ρ := lookup [a,b,z]) stageInverseCert
      change a*(a*z)+b*(b*z) = (a*a+b*b)*z at he
      rw [h,one_mul] at he
      cases src <;>
        change (a*(a*z)+b*(b*z)) :: ffWordUnsplit a b (ffWordStage _ a b xs) =
          z :: xs.map FFWordPacket.amp <;> rw [he,ih]

def ffWBDot : List F → List F → F
    | a :: xs, b :: ys => a*b+ffWBDot xs ys
    | _, _ => 𝟘

theorem ff_wb_pair (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (j : TreeN) (xs ys : List F) :
    B p (ffWordBank p v b c j xs) (ffWordBank p v b c j ys) = ffWBDot xs ys := by
    induction xs generalizing j ys with
    | nil => exact omegaHaarCompletion_pair_zero_left p _
    | cons a xs ih =>
      cases ys with
      | nil => exact omegaHaarCompletion_pair_zero_right p _
      | cons e ys =>
        let f := ffWordBankMode p v b c j
        let l := ffWordBank p v b c (s j) xs
        let r := ffWordBank p v b c (s j) ys
        change B p (A p (S p a f) l) (A p (S p e f) r) = a*e+ffWBDot xs ys
        have hg := (ff_buffer_arm_gram p v b c).1 j
        change B p f f = 𝟙 at hg
        have hr : B p f r = 𝟘 := ff_wb_earlier_mode_zero p v b c j (s j) (TreeN.lt_succ_self j) ys
        have hl : B p l f = 𝟘 :=
          (omegaHaarCompletion_pair_comm p l f).trans
            (ff_wb_earlier_mode_zero p v b c j (s j) (TreeN.lt_succ_self j) xs)
        have hi : B p l r = ffWBDot xs ys := ih (s j) ys
        simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hg,hl,hr,hi,
          mul_zero,mul_one,add_zero,zero_add,mul_comm]

theorem ff_wb_mask_pair_zero (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (j : TreeN) (l r : Ordering) (h : l ≠ r) (xs : List FFWordPacket) :
    B p (ffWordBank p v b c j (ffWordMasked l xs))
      (ffWordBank p v b c j (ffWordMasked r xs)) = 𝟘 := by
    rw [ff_wb_pair]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (if ffWordBit x.sourceLeft x.restLeft == l then x.amp else 𝟘) *
          (if ffWordBit x.sourceLeft x.restLeft == r then x.amp else 𝟘) +
            ffWBDot (ffWordMasked l xs) (ffWordMasked r xs) = 𝟘
      rw [ih,add_zero]
      generalize ffWordBit x.sourceLeft x.restLeft = q
      cases q <;> cases l <;> cases r <;>
        first | exact (h rfl).elim | exact mul_zero _ | exact zero_mul _

theorem ff_wb_mask_sum (xs : List FFWordPacket) :
    ffWordSquares (ffWordMasked .gt xs) + ffWordSquares (ffWordMasked .lt xs) +
      ffWordSquares (ffWordMasked .eq xs) = ffWordSquares (xs.map FFWordPacket.amp) := by
    induction xs with
    | nil => exact (add_zero _).trans (add_zero _)
    | cons x xs ih =>
      let q := ffWordBit x.sourceLeft x.restLeft
      let g := if q == .gt then x.amp else 𝟘
      let l := if q == .lt then x.amp else 𝟘
      let e := if q == .eq then x.amp else 𝟘
      change
        (g*g+ffWordSquares (ffWordMasked .gt xs))+
        (l*l+ffWordSquares (ffWordMasked .lt xs))+
        (e*e+ffWordSquares (ffWordMasked .eq xs)) =
          x.amp*x.amp+ffWordSquares (xs.map FFWordPacket.amp)
      rw [add_add_add_comm (g*g) (ffWordSquares (ffWordMasked .gt xs)) (l*l)
          (ffWordSquares (ffWordMasked .lt xs)),
        add_add_add_comm (g*g+l*l)
          (ffWordSquares (ffWordMasked .gt xs)+ffWordSquares (ffWordMasked .lt xs))
          (e*e) (ffWordSquares (ffWordMasked .eq xs)), ih]
      have h : g*g+l*l+e*e = x.amp*x.amp := by
        unfold g l e
        cases q <;> first
        | change (𝟘 : F)*𝟘+x.amp*x.amp+𝟘*𝟘 = _; rw [mul_zero,zero_add,add_zero]
        | change (𝟘 : F)*𝟘+𝟘*𝟘+x.amp*x.amp = _; rw [mul_zero,zero_add,zero_add]
        | change x.amp*x.amp+(𝟘 : F)*𝟘+𝟘*𝟘 = _; rw [mul_zero,add_zero,add_zero]
      rw [h]

theorem ff_wb_native_mask_total (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (j : TreeN) (xs : List FFWordPacket) :
    E p (ffWordBank p v b c j (ffWordMasked .gt xs))+
    E p (ffWordBank p v b c j (ffWordMasked .lt xs))+
    E p (ffWordBank p v b c j (ffWordMasked .eq xs)) =
    E p (ffWordBank p v b c j (xs.map FFWordPacket.amp)) := by
    simp only [ff_wb_energy]
    exact ff_wb_mask_sum xs

theorem ff_wb_cell_pair_other_bank_zero (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (h : c ≠ d) (a e : F) (j : TreeN) (xs : List F) :
    B p (C p v b c a e) (ffWordBank p v b d j xs) = 𝟘 := by
    unfold ffFoilRaceCell
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left]
    change a*B p (ffWordBankMode p v b c o) (ffWordBank p v b d j xs)+
      e*B p (ffWordBankMode p v b c (s o)) (ffWordBank p v b d j xs) = 𝟘
    rw [ff_wb_other_arm_zero p v b c d h,ff_wb_other_arm_zero p v b c d h,mul_zero,mul_zero,add_zero]

theorem ff_wb_joint_energy (p v : N) (n : TreeN)
    (l r d : Child (r248Arity n)) (hlr : l ≠ r) (hld : l ≠ d) (hrd : r ≠ d)
    (a b c e : F) (ha : a*a+b*b = 𝟙) (hb : c*c+e*e = 𝟙) (ts : List Bool) :
    E p (A p (A p (C p v n l a b) (C p v n r c e))
      (ffWordBank p v n d o ((ffWordLayers a b c e ts [⟨o,o,𝟙⟩]).map FFWordPacket.amp))) =
      (𝟙+𝟙)+𝟙 := by
    let x := A p (C p v n l a b) (C p v n r c e)
    let y := ffWordBank p v n d o ((ffWordLayers a b c e ts [⟨o,o,𝟙⟩]).map FFWordPacket.amp)
    have hxy : B p x y = 𝟘 := by
      unfold x y
      rw [omegaHaarCompletion_pair_add_left,ff_wb_cell_pair_other_bank_zero p v n l d hld,
        ff_wb_cell_pair_other_bank_zero p v n r d hrd,add_zero]
    have hyx : B p y x = 𝟘 := (omegaHaarCompletion_pair_comm p y x).trans hxy
    change E p (A p x y) = _
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_add_right p x x y,omegaHaarCompletion_pair_add_right p y x y,hxy,hyx,
      add_zero,zero_add,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    unfold x y
    rw [ff_foil_race_cells_total_energy p v n l r hlr,ff_wb_native_product_energy p v n d a b c e ha hb ts,ha,hb]

theorem ff_wb_controls_unaffected (p v : N) (n : TreeN)
    (l r d : Child (r248Arity n)) (hlr : l ≠ r) (hld : l ≠ d) (hrd : r ≠ d)
    (a b c e : F) (j : TreeN) (xs : List F) :
    ffResponseGateMarked p v n l r
      (A p (A p (C p v n l a b) (C p v n r c e)) (ffWordBank p v n d j xs)) = (a,b,c,e) := by
    let x := A p (C p v n l a b) (C p v n r c e)
    let y := ffWordBank p v n d j xs
    have hz (u w f g : F) : B p y (A p (C p v n l u w) (C p v n r f g)) = 𝟘 := by
      rw [omegaHaarCompletion_pair_comm,omegaHaarCompletion_pair_add_left]
      unfold y
      rw [ff_wb_cell_pair_other_bank_zero p v n l d hld,ff_wb_cell_pair_other_bank_zero p v n r d hrd,add_zero]
    have eq : ffResponseGateMarked p v n l r (A p x y) = ffResponseGateMarked p v n l r x := by
      unfold ffResponseGateMarked
      simp only [omegaHaarCompletion_pair_add_left,hz,add_zero]
    exact eq.trans (ff_rp_gate_marked_four_probes p v n l r hlr _ _ _ _)

def ffWordBankControl (p v : N) (n : TreeN) (l r d : Child (r248Arity n))
    (ts : List Bool) (x : H p) : H p :=
    let (a,b,c,e) := ffResponseGateMarked p v n l r x
    A p (A p (C p v n l a b) (C p v n r c e))
      (ffWordBank p v n d o ((ffWordLayers a b c e ts [⟨o,o,𝟙⟩]).map FFWordPacket.amp))

theorem ff_wb_ready_control (p v : N) (n : TreeN)
    (l r d : Child (r248Arity n)) (hlr : l ≠ r) (hld : l ≠ d) (hrd : r ≠ d)
    (a b c e : F) (ts : List Bool) :
    ffWordBankControl p v n l r d ts
      (A p (A p (C p v n l a b) (C p v n r c e)) (ffWordBank p v n d o [𝟙])) =
    A p (A p (C p v n l a b) (C p v n r c e))
      (ffWordBank p v n d o ((ffWordLayers a b c e ts [⟨o,o,𝟙⟩]).map FFWordPacket.amp)) := by
    unfold ffWordBankControl
    rw [ff_wb_controls_unaffected p v n l r d hlr hld hrd]

theorem ff_wb_ready_control_budget (p v : N) (n : TreeN)
    (l r d : Child (r248Arity n)) (hlr : l ≠ r) (hld : l ≠ d) (hrd : r ≠ d)
    (a b c e : F) (ha : a*a+b*b = 𝟙) (hb : c*c+e*e = 𝟙) (ts : List Bool) :
    let x := A p (A p (C p v n l a b) (C p v n r c e)) (ffWordBank p v n d o [𝟙])
    E p (ffWordBankControl p v n l r d ts x) = E p x := by
    change E p (ffWordBankControl p v n l r d ts _) = _
    rw [ff_wb_ready_control p v n l r d hlr hld hrd,
      ff_wb_joint_energy p v n l r d hlr hld hrd a b c e ha hb ts]
    exact (ff_wb_joint_energy p v n l r d hlr hld hrd a b c e ha hb []).symm

def ffWordMaskedRead (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (x : H p) : TreeN → List Bool → List F
    | _, [] => []
    | j, k :: ks => (if k then B p (ffWordBankMode p v b c j) x else 𝟘) ::
        ffWordMaskedRead p v b c x (s j) ks

def ffWordKeep : List Bool → List F → List F
    | k :: ks, x :: xs => (if k then x else 𝟘) :: ffWordKeep ks xs
    | _, _ => []

theorem ff_wb_mask_read_ignores_earlier (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (x : H p) (a : F) (i j : TreeN) (h : TreeN.PathLT i j) (ks : List Bool) :
    ffWordMaskedRead p v b c (A p (S p a (ffWordBankMode p v b c i)) x) j ks =
      ffWordMaskedRead p v b c x j ks := by
    induction ks generalizing j with
    | nil => rfl
    | cons k ks ih =>
      have hp := (ff_buffer_arm_gram p v b c).2 j i (Ne.symm (TreeN.ne_of_lt h))
      change B p (ffWordBankMode p v b c j) (ffWordBankMode p v b c i) = 𝟘 at hp
      change ((if k then B p (ffWordBankMode p v b c j) (A p (S p a (ffWordBankMode p v b c i)) x) else 𝟘) ::
        ffWordMaskedRead p v b c (A p (S p a (ffWordBankMode p v b c i)) x) (s j) ks) = _
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hp,mul_zero,zero_add,
        ih (s j) (TreeN.lt_trans h (TreeN.lt_succ_self j))]
      rfl

theorem ff_wb_mask_read_fixed (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (j : TreeN) (ks : List Bool) (xs : List F) (hlen : ks.map (fun _ => ()) = xs.map (fun _ => ())) :
    ffWordMaskedRead p v b c (ffWordBank p v b c j xs) j ks = ffWordKeep ks xs := by
    induction ks generalizing j xs with
    | nil => rfl
    | cons k ks ih =>
      cases xs with
      | nil => cases hlen
      | cons a xs =>
        change () :: ks.map (fun _ => ()) = () :: xs.map (fun _ => ()) at hlen
        have htail : ks.map (fun _ => ()) = xs.map (fun _ => ()) := (List.cons.inj hlen).2
        change ((if k then B p (ffWordBankMode p v b c j) (ffWordBank p v b c j (a :: xs)) else 𝟘) ::
          ffWordMaskedRead p v b c (A p (S p a (ffWordBankMode p v b c j)) (ffWordBank p v b c (s j) xs)) (s j) ks) = _
        rw [ff_wb_head_read,ff_wb_mask_read_ignores_earlier p v b c _ a j (s j) (TreeN.lt_succ_self j),
          ih (s j) xs htail]
        rfl

theorem ff_wb_count_read_is_signed (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (j : TreeN) (r : Ordering) (xs : List FFWordPacket) :
    ffWordMaskedRead p v b c (ffWordBank p v b c j (xs.map FFWordPacket.amp)) j
      (xs.map (fun x => ffWordBit x.sourceLeft x.restLeft == r)) = ffWordMasked r xs := by
    have hshape : (xs.map (fun x => ffWordBit x.sourceLeft x.restLeft == r)).map (fun _ => ()) =
        (xs.map FFWordPacket.amp).map (fun _ => ()) := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        change () :: _ = () :: _
        exact congrArg (List.cons ()) ih
    rw [ff_wb_mask_read_fixed p v b c j _ _ hshape]; clear hshape
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change ((if ffWordBit x.sourceLeft x.restLeft == r then x.amp else 𝟘) :: _) =
        (if ffWordBit x.sourceLeft x.restLeft == r then x.amp else 𝟘) :: _
      exact congrArg (List.cons _) ih

theorem ff_wb_two_layer_words (a b c d : F) :
    ffWordLayers a b c d [true,false] [⟨o,o,𝟙⟩] =
      [⟨s o,s o,c*(a*𝟙)⟩,⟨s o,o,d*(a*𝟙)⟩,
       ⟨o,s o,c*(b*𝟙)⟩,⟨o,o,d*(b*𝟙)⟩] := rfl

theorem ff_wb_two_layer_read (p v : N) (n : TreeN) (d : Child (r248Arity n))
    (a b c e : F) :
    let xs := ffWordLayers a b c e [true,false] [⟨o,o,𝟙⟩]
    E p (ffWordBank p v n d o (ffWordMasked .gt xs)) = (e*a)*(e*a) ∧
    E p (ffWordBank p v n d o (ffWordMasked .lt xs)) = (c*b)*(c*b) := by
    change E p (ffWordBank p v n d o (ffWordMasked .gt (ffWordLayers a b c e [true,false] [⟨o,o,𝟙⟩]))) = _ ∧
      E p (ffWordBank p v n d o (ffWordMasked .lt (ffWordLayers a b c e [true,false] [⟨o,o,𝟙⟩]))) = _
    rw [ff_wb_two_layer_words,ff_wb_energy,ff_wb_energy]
    change ffWordSquares [𝟘,e*(a*𝟙),𝟘,𝟘] = _ ∧ ffWordSquares [𝟘,𝟘,c*(b*𝟙),𝟘] = _
    simp only [ffWordSquares,mul_one,mul_zero,zero_add,add_zero,and_self]

theorem ff_wb_two_layer_both_nonzero (p v : N) (n : TreeN) (d : Child (r248Arity n))
    (a b c e : F) (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) (hc : c ≠ 𝟘) (he : e ≠ 𝟘) :
    let xs := ffWordLayers a b c e [true,false] [⟨o,o,𝟙⟩]
    E p (ffWordBank p v n d o (ffWordMasked .gt xs)) ≠ 𝟘 ∧
    E p (ffWordBank p v n d o (ffWordMasked .lt xs)) ≠ 𝟘 := by
    have hh := ff_wb_two_layer_read p v n d a b c e
    change E p (ffWordBank p v n d o (ffWordMasked .gt (ffWordLayers a b c e [true,false] [⟨o,o,𝟙⟩]))) ≠ 𝟘 ∧
      E p (ffWordBank p v n d o (ffWordMasked .lt (ffWordLayers a b c e [true,false] [⟨o,o,𝟙⟩]))) ≠ 𝟘
    rw [hh.1,hh.2]
    have hl := TreeR.mul_ne_zero' he ha
    have hr := TreeR.mul_ne_zero' hc hb
    exact ⟨TreeR.mul_ne_zero' hl hl,TreeR.mul_ne_zero' hr hr⟩

theorem ff_wb_bank_cut_full_output (p v : N) (n : TreeN)
    (l r d : Child (r248Arity n)) (hld : d.idx ≠ l.idx) (hrd : d.idx ≠ r.idx)
    (a b c e : F) (j : TreeN) (xs : List F) :
    P p (ffBufferRead v n d)
      (A p (A p (C p v n l a b) (C p v n r c e)) (ffWordBank p v n d j xs)) =
      ffWordBank p v n d j xs := by
    have hc (z : Child (r248Arity n)) (h : d.idx ≠ z.idx) (a' b' : F) :
        P p (ffBufferRead v n d) (C p v n z a' b') = Z p := by
      unfold ffFoilRaceCell
      rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        ff_buffer_read_cross p v n d z h,ff_buffer_read_cross p v n d z h,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
      hc l hld,hc r hrd,ff_wb_local,omegaHaarCompletion_zero_add,omegaHaarCompletion_zero_add]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_wb_earlier_mode_zero
#print axioms LocalStar.Rootless.ff_wb_head_read
#print axioms LocalStar.Rootless.ff_wb_energy
#print axioms LocalStar.Rootless.ff_wb_local
#print axioms LocalStar.Rootless.ff_wb_other_arm_zero
#print axioms LocalStar.Rootless.ff_wb_stage_budget
#print axioms LocalStar.Rootless.ff_wb_layer_budget
#print axioms LocalStar.Rootless.ff_wb_native_product_energy

#print axioms LocalStar.Rootless.ff_wb_stage_left_inverse
#print axioms LocalStar.Rootless.ff_wb_pair
#print axioms LocalStar.Rootless.ff_wb_mask_pair_zero
#print axioms LocalStar.Rootless.ff_wb_mask_sum
#print axioms LocalStar.Rootless.ff_wb_native_mask_total
#print axioms LocalStar.Rootless.ff_wb_cell_pair_other_bank_zero
#print axioms LocalStar.Rootless.ff_wb_joint_energy

#print axioms LocalStar.Rootless.ff_wb_controls_unaffected
#print axioms LocalStar.Rootless.ff_wb_ready_control
#print axioms LocalStar.Rootless.ff_wb_ready_control_budget

#print axioms LocalStar.Rootless.ff_wb_mask_read_ignores_earlier
#print axioms LocalStar.Rootless.ff_wb_mask_read_fixed
#print axioms LocalStar.Rootless.ff_wb_count_read_is_signed

#print axioms LocalStar.Rootless.ff_wb_two_layer_words
#print axioms LocalStar.Rootless.ff_wb_two_layer_read
#print axioms LocalStar.Rootless.ff_wb_two_layer_both_nonzero

#print axioms LocalStar.Rootless.ff_wb_bank_cut_full_output
