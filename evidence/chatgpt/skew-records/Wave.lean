import PairCheck
open CNNA.Powered CNNA.Powered.Arm
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit denominator recip recip_spec)
namespace CNNA.Wave
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "M" => r173RotationMul
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
open Energy Zorn
variable (p : N) (k : F) (d : Bool → F)
theorem port (a : Bool) : (a,light) ≠ (a,line) := by intro e; cases e
theorem split : (false,light) ≠ (true,light) := by decide
def mix := spin p (false,light) (true,light) k
def station (a : Bool) (x : H p) :=
    spin p (a,light) (a,line) (d a) (shift p (output a) x)
def tick (x : H p) := station p d true (station p d false (mix p k x))
def run (x : H p) (n : TreeN) := UnaryPath.iterate (tick p k d) n x
theorem iso (x y : H p) : B p (tick p k d x) (tick p k d y) = B p x y := by
    unfold tick station mix spin shift
    rw [r174AmbientRotation_pair p _ _ _ _ (frame p (port true)) _ (turn_unit _),
        ff_lateral_limit_pair,r174AmbientRotation_pair p _ _ _ _ (frame p (port false)) _ (turn_unit _),
        ff_lateral_limit_pair,r174AmbientRotation_pair p _ _ _ _ (frame p split) _ (turn_unit _)]
def back (i j : Channel) (t : F) :=
    r174AmbientRotation p (basis p i o) (basis p j o) (r173RotationInv (turn t))
def undo (a : Bool) (x : H p) :=
    L p (pipe _ _ (output a)) true (back p (a,light) (a,line) (d a) x)
def reverseTick (x : H p) :=
    back p (false,light) (true,light) k (undo p d false (undo p d true x))
theorem backwards {i j : Channel} (h : i ≠ j) (t : F) (x : H p) :
    spin p i j t (back p i j t x) = x := by
    unfold spin back
    rw [r174AmbientRotation_comp p _ _ _ (frame p h),r173Rotation_mul_inv _ (turn_unit _),
        r174AmbientRotation_one]
theorem inverse (x : H p) :
    reverseTick p k d (tick p k d x) = x ∧ tick p k d (reverseTick p k d x) = x := by
    have e (a : Bool) (y : H p) : undo p d a (station p d a y) = y := by
        unfold undo station back spin shift
        rw [r174AmbientRotation_inverse p _ _ _ (frame p (port a)) _ (turn_unit _)]
        exact ff_lateral_limit_inverse p _ false y
    have f (a : Bool) (y : H p) : station p d a (undo p d a y) = y := by
        unfold undo station shift
        have q := ff_lateral_limit_inverse p (pipe _ _ (output a)) true (back p (a,light) (a,line) (d a) y)
        change L p _ false _ = _ at q
        rw [q,backwards p (port a)]
    unfold reverseTick tick mix
    constructor
    · rw [e,e]
      exact r174AmbientRotation_inverse p _ _ _ (frame p split) _ (turn_unit _)
    · rw [backwards p split,f,f]

theorem far {a b : Bool} (h : a ≠ b) (l : Arm) (n : TreeN) (x : H p) :
    val p (a,l) n (station p d b x) = val p (a,l) n x := by
    have z (r : Arm) : (a,l) ≠ (b,r) := fun e => h (congrArg Prod.fst e)
    rw [station,outside p (port b) (z _) (z _),off p (output b) (z _) (z _)]
theorem localRead (a : Bool) (x : H p) :
    (val p (a,light) o (station p d a x),val p (a,line) o (station p d a x)) =
    M (turn (d a)) (val p (a,light) o x,val p (a,vac) o x) := by
    rw [station,readSpin p (port a),off p (output a) (by intro e; cases e) (port a),
        (flow p (output a) x o).2.1]
theorem fresh (a : Bool) (x : H p) :
    (val p (a,light) o (tick p k d x),val p (a,line) o (tick p k d x)) =
    M (turn (d a)) (val p (a,light) o (mix p k x),val p (a,vac) o x) := by
    unfold tick mix
    cases a
    · rw [far p d (by decide : false ≠ true),far p d (by decide : false ≠ true),localRead,
          outside p split (l := (false,vac)) (by decide) (by decide)]
    · rw [localRead,far p d (by decide : true ≠ false),far p d (by decide : true ≠ false),
          outside p split (l := (true,vac)) (by decide) (by decide)]
theorem archive (a : Bool) (x : H p) (n : TreeN) :
    val p (a,line) (s n) (tick p k d x) = val p (a,line) n x := by
    unfold tick station mix
    rw [older p (port true)]
    cases a
    · rw [off p (output true) (by decide) (by decide),older p (port false),
          (flow p (output false) _ n).2.2,outside p split (by decide) (by decide)]
    · rw [(flow p (output true) _ n).2.2,outside p (port false) (by decide) (by decide),
          off p (output false) (by decide) (by decide),outside p split (by decide) (by decide)]

def Dark (a : Bool) (x : H p) := ∀ n, val p (a,line) n x = 𝟘
def Recorded (a : Bool) (x : H p) := ∀ y, Dark p a y → B p y x = 𝟘
theorem retains (a : Bool) {x : H p} (h : Recorded p a x) :
    Recorded p a (tick p k d x) := by
    intro y hy
    let z := reverseTick p k d y
    have e : tick p k d z = y := (inverse p k d y).2
    have f : Dark p a z := by
        intro n
        rw [← archive p k d a z n,e,hy]
    rw [← e,iso,h z f]
theorem stays (a : Bool) {x : H p} (h : Recorded p a x) (n : TreeN) :
    Recorded p a (run p k d x n) := by
    induction n with
    | nil => exact h
    | cons i n ih => cases i; exact retains p k d a ih
theorem noReturn (a : Bool) {x : H p} (h : Recorded p a x) (n : TreeN)
        {l : Channel} (g : l ≠ (a,line)) (j : TreeN) :
    val p l j (run p k d x n) = 𝟘 :=
    stays p k d a h n _ (fun m => orth p (Ne.symm g) m j)
def component (a : Bool) (j : TreeN) (x : H p) :=
    omegaHaarCompletion_scale p (val p (a,line) j x) (basis p (a,line) j)
theorem inside (a : Bool) (j : TreeN) (x : H p) : Recorded p a (component p a j x) := by
    intro y hy
    rw [component,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p y]
    unfold Dark val at hy
    rw [hy,mul_zero]
theorem crossHistory {a b : Bool} (g : b ≠ a) (i j n : TreeN) (x : H p) :
    component p b j (run p k d (component p a i x) n) = omegaHaarCompletion_zero p := by
    change omegaHaarCompletion_scale p (val p (b,line) j (run p k d (component p a i x) n)) _ = _
    rw [noReturn p k d a (l := (b,line)) (inside p a i x) n (fun e => g (congrArg Prod.fst e)) j,
        omegaHaarCompletion_scale_zero]

def Clean (x : H p) := ∀ a n, val p (a,vac) n x = 𝟘
theorem cleanStep {x : H p} (h : Clean p x) : Clean p (tick p k d x) := by
    intro a n
    have e (b : Bool) (y : H p) :
            val p (b,vac) n (station p d b y) = val p (b,vac) (s n) y := by
        rw [station,outside p (port b) (by intro z; cases z) (output b),(flow p (output b) y n).1]
    unfold tick mix
    cases a
    · rw [far p d (by decide : false ≠ true),e,older p split,h]
    · rw [e,far p d (by decide : true ≠ false),older p split,h]
def full : Bool → F := fun _ => 𝟙
theorem matched (a : Bool) {x : H p} (h : Clean p x) :
    val p (a,light) o (tick p k full x) = 𝟘 ∧
    val p (a,line) o (tick p k full x) = val p (a,light) o (mix p k x) := by
    have e := fresh p k full a x
    rw [h,Source.fromEmpty,full,turn_one] at e
    simp only [OmegaCellTreeN.quarter,zero_mul,one_mul] at e
    exact Prod.mk.inj e
theorem quiet {x : H p} (h : Clean p x) (n : TreeN) :
    Clean p (run p k full x (s n)) ∧ ∀ a, val p (a,light) o (run p k full x (s n)) = 𝟘 := by
    have z (y : H p) (e : Clean p y) :
        Clean p (tick p k full y) ∧ ∀ a, val p (a,light) o (tick p k full y) = 𝟘 :=
        ⟨cleanStep p k full e,fun a => (matched p k a e).1⟩
    induction n with
    | nil => exact z x h
    | cons i n ih => cases i; exact z _ ih.1
theorem noSecond {x : H p} (h : Clean p x) (n : TreeN) (a : Bool) :
    val p (a,line) o (run p k full x (s (s n))) = 𝟘 := by
    obtain ⟨e,f⟩ := quiet p k h n
    have q := readSpin p split k (run p k full x (s n))
    rw [f,f,Source.still] at q
    change val p (a,line) o (tick p k full (run p k full x (s n))) = 𝟘
    rw [(matched p k a e).2]
    cases a
    · exact (Prod.mk.inj q).1
    · exact (Prod.mk.inj q).2

def pairRead (x y : H p) :=
    B p (r175SimpleAction p x y (basis p (true,line) o)) (basis p (false,line) o)
theorem minor (x y : H p) :
    pairRead p x y = val p (false,line) o x * val p (true,line) o y +
        -(val p (true,line) o x * val p (false,line) o y) := by
    unfold pairRead val
    rw [Joint.PairCheck.skewRead,omegaHaarCompletion_pair_comm p x,omegaHaarCompletion_pair_comm p y,
        mul_comm (B p (basis p (true,line) o) y)]
theorem alternating (x : H p) : pairRead p x x = 𝟘 := by
    rw [minor,mul_comm,add_neg_cancel]
theorem twoInputs {x y : H p} (e : Clean p x) (f : Clean p y) :
    pairRead p (tick p k full x) (tick p k full y) =
    val p (false,light) o x * val p (true,light) o y +
        -(val p (true,light) o x * val p (false,light) o y) := by
    rw [minor,(matched p k false e).2,(matched p k true f).2,
        (matched p k true e).2,(matched p k false f).2]
    have a := Prod.mk.inj (readSpin p split k x)
    have b := Prod.mk.inj (readSpin p split k y)
    unfold mix
    rw [a.1,a.2,b.1,b.2]
    exact Joint.PairCheck.area (turn_unit k) _ _ _ _

theorem ready (u v x y : F) : Clean p (lab p u v x y) := by
    obtain ⟨a,b⟩ := both p u v x y
    intro j
    cases j
    · exact a.2.2.2.2
    · exact b.2.2.2.2
theorem accessible :
    pairRead p (tick p k full (lab p 𝟘 𝟘 𝟙 𝟘)) (tick p k full (lab p 𝟘 𝟘 𝟘 𝟙)) = 𝟙 := by
    obtain ⟨a,b⟩ := both p 𝟘 𝟘 𝟙 𝟘
    obtain ⟨c,e⟩ := both p 𝟘 𝟘 𝟘 𝟙
    rw [twoInputs p k (ready p _ _ _ _) (ready p _ _ _ _),a.2.2.1,b.2.2.1,c.2.2.1,e.2.2.1,
        one_mul,zero_mul,neg_zero,add_zero]

theorem terminals (a : Bool) : (a,cell) ≠ (a,atom) := by intro e; cases e
def amplify (a : Bool) (x : H p) :=
    spin p (a,cell) (a,atom) (val p (a,line) o x) x
def power (x : H p) := amplify p true (amplify p false x)
def device (x : H p) := power p (tick p k d x)
theorem balance (x : H p) : B p (device p k d x) (device p k d x) = B p x x := by
    unfold device power amplify spin
    rw [r174AmbientRotation_pair p _ _ _ _ (frame p (terminals true)) _ (turn_unit _),
        r174AmbientRotation_pair p _ _ _ _ (frame p (terminals false)) _ (turn_unit _),iso]
theorem intact (j : Channel) (f : ∀ a, j ≠ (a,cell)) (g : ∀ a, j ≠ (a,atom))
        (n : TreeN) (x : H p) : val p j n (power p x) = val p j n x := by
    rw [power,amplify,outside p (terminals true) (f _) (g _),amplify,
        outside p (terminals false) (f _) (g _)]
theorem track (a : Bool) (n : TreeN) (x : H p) :
    val p (a,line) (s n) (device p k d x) = val p (a,line) n x := by
    rw [device,intact p _ (by intro b e; cases e) (by intro b e; cases e),archive]
theorem passive (a : Bool) (l : Arm) (f : l ≠ light) (g : l ≠ line) (h : l ≠ vac) (x : H p) :
    val p (a,l) o (tick p k d x) = val p (a,l) o x := by
    have z (b : Bool) (r : Arm) (e : l ≠ r) : (a,l) ≠ (b,r) := fun w => e (congrArg Prod.snd w)
    unfold tick station mix
    rw [outside p (port true) (z _ _ f) (z _ _ g),off p (output true) (z _ _ h) (z _ _ g),
        outside p (port false) (z _ _ f) (z _ _ g),off p (output false) (z _ _ h) (z _ _ g),
        outside p split (z _ _ f) (z _ _ f)]
theorem gain (a : Bool) (x : H p) :
    (val p (a,cell) o (device p k d x),val p (a,atom) o (device p k d x)) =
    M (turn (val p (a,line) o (tick p k d x))) (val p (a,cell) o x,val p (a,atom) o x) := by
    have m (y : H p) :
        (val p (a,cell) o (power p y),val p (a,atom) o (power p y)) =
        M (turn (val p (a,line) o y)) (val p (a,cell) o y,val p (a,atom) o y) := by
        unfold power amplify
        cases a
        · rw [outside p (terminals true) (by decide) (by decide),
              outside p (terminals true) (by decide) (by decide),readSpin p (terminals false)]
        · rw [readSpin p (terminals true),outside p (terminals false) (by decide) (by decide),
              outside p (terminals false) (by decide) (by decide),outside p (terminals false) (by decide) (by decide)]
    rw [device,m,passive p k d a cell (by decide) (by decide) (by decide),
        passive p k d a atom (by decide) (by decide) (by decide)]
open Source (Live transverse direct positive Genuine)
def Paid (x y : H p) (a : Bool) :=
    let r := val p (a,cell) o x
    let u := val p (a,cell) o y
    let v := val p (a,atom) o y
    val p (a,atom) o x = 𝟘 ∧ 𝟘 < v*v ∧ u*u + v*v = r*r ∧ u*u < r*r
theorem debitAt {x : H p} {a : Bool} (e : val p (a,atom) o x = 𝟘)
        (f : Live (val p (a,cell) o x)) (h : Live (val p (a,line) o (tick p k d x))) :
    Paid p x (device p k d x) a := by
    have z := gain p k d a x
    rw [e] at z
    have g := congrArg r173RotationNorm z
    rw [r173Rotation_norm_mul,show r173RotationNorm _ = 𝟙 from
        turn_unit (val p (a,line) o (tick p k d x)),one_mul] at g
    unfold r173RotationNorm at g
    dsimp only at g
    rw [mul_zero,add_zero] at g
    rw [Source.fromEmpty] at z
    have j : Live (val p (a,atom) o (device p k d x)) := by
        rw [(Prod.mk.inj z).2]
        exact TreeR.apart_mul (transverse h) f
    refine ⟨e,positive j,g,?_⟩
    have u := TreeR.add_lt_add_right (val p (a,cell) o (device p k d x) *
        val p (a,cell) o (device p k d x)) (positive j)
    rw [zero_add,add_comm,g] at u
    exact u

theorem simultaneous {u v t : F} (hu : Live u) (hv : Live v) (ht : Live t) (hk : Genuine k) :
    let x := lab p u v t 𝟘
    let y := device p k full x
    Paid p x y false ∧ Paid p x y true ∧ pairRead p y y = 𝟘 := by
    obtain ⟨a,b⟩ := both p u v t 𝟘
    have e := ready p u v t 𝟘
    have z := readSpin p split k (lab p u v t 𝟘)
    rw [a.2.2.1,b.2.2.1,Source.fromEmpty] at z
    refine ⟨debitAt p k full a.1 (a.2.1.symm ▸ hu) ?_,debitAt p k full b.1 (b.2.1.symm ▸ hv) ?_,alternating p _⟩
    · rw [(matched p k false e).2,mix,(Prod.mk.inj z).1]
      exact TreeR.apart_mul (direct hk.2) ht
    · rw [(matched p k true e).2,mix,(Prod.mk.inj z).2]
      exact TreeR.apart_mul (transverse hk.1) ht

theorem cleanPower {x : H p} (h : Clean p x) : Clean p (device p k d x) := by
    intro a n
    rw [device,intact p _ (by intro b e; cases e) (by intro b e; cases e)]
    exact cleanStep p k d h a n
theorem reflectA (x : H p) :
    val p (false,light) o (mix p 𝟙 x) = -val p (true,light) o x ∧
    val p (true,light) o (mix p 𝟙 x) = val p (false,light) o x := by
    have q := readSpin p split 𝟙 x
    rw [turn_one] at q
    simp only [OmegaCellTreeN.quarter,r173RotationMul,zero_mul,one_mul,zero_add,add_zero] at q
    exact Prod.mk.inj q
def partialB (r : F) (a : Bool) : F := if a then r else 𝟙
theorem delayed {r : F} (hr : Genuine r) :
    let x := lab p 𝟙 𝟙 𝟙 𝟘
    let y := device p 𝟙 (partialB r) x
    let z := device p 𝟙 (partialB r) y
    Paid p x y true ∧ Paid p y z false ∧
        val p (true,line) (s o) z = (turn r).2 := by
    let x := lab p 𝟙 𝟙 𝟙 𝟘
    let y := device p 𝟙 (partialB r) x
    obtain ⟨a,b⟩ := both p 𝟙 𝟙 𝟙 𝟘
    have c : Clean p x := ready p _ _ _ _
    have f := fresh p 𝟙 (partialB r) true x
    have g := fresh p 𝟙 (partialB r) false x
    rw [c,(reflectA p x).2,show val p (false,light) o x = 𝟙 from a.2.2.1,Source.fromEmpty,
        mul_one,mul_one] at f
    rw [c,(reflectA p x).1,show val p (true,light) o x = 𝟘 from b.2.2.1,neg_zero,Source.still] at g
    have w : val p (true,light) o y = (turn r).1 := by
        unfold y device
        rw [intact p _ (by intro j e; cases e) (by intro j e; cases e)]
        exact (Prod.mk.inj f).1
    have m := gain p 𝟙 (partialB r) false x
    rw [(Prod.mk.inj g).2,turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one] at m
    have j := fresh p 𝟙 (partialB r) false y
    rw [cleanPower p 𝟙 (partialB r) c false o,(reflectA p y).1,w,Source.fromEmpty,
        show partialB r false = 𝟙 from rfl,turn_one] at j
    simp only [OmegaCellTreeN.quarter,one_mul,zero_mul] at j
    refine ⟨debitAt p 𝟙 (partialB r) b.1 ?_ ?_,debitAt p 𝟙 (partialB r)
        ((Prod.mk.inj m).2.trans a.1) ?_ ?_,?_⟩
    · rw [b.2.1]; exact Source.unity
    · exact (Prod.mk.inj f).2.symm ▸ (transverse hr.1 : Live (turn (partialB r true)).2)
    · rw [(Prod.mk.inj m).1,a.2.1]; exact Source.unity
    · rw [(Prod.mk.inj j).2]
      have neg : Live (-𝟙) := TreeR.apart_of_mul_eq_one (show (-𝟙 : F)*(-𝟙) = 𝟙 by rw [neg_mul,one_mul,neg_neg])
      have t := TreeR.apart_mul neg (direct hr.2)
      rw [neg_mul,one_mul] at t
      exact t
    · rw [track,device,intact p _ (by intro i e; cases e) (by intro i e; cases e)]
      exact (Prod.mk.inj f).2
theorem counterexample :
    let x := lab p 𝟙 𝟙 𝟙 𝟘
    let u := device p 𝟙 (partialB Source.two)
    let v := device p Source.two full
    (Paid p x (u x) true ∧ Paid p (u x) (u (u x)) false) ∧
    (Paid p x (v x) false ∧ Paid p x (v x) true) := by
    have e := delayed p Source.branching
    have f := simultaneous p Source.two Source.unity Source.unity Source.unity Source.branching
    exact ⟨⟨e.1,e.2.1⟩,f.1,f.2.1⟩

def cut (a : Bool) := omegaHaarCompletion_reminimize p (ffComplexCut (pipe _ _ (output a)))
theorem foreign {a : Bool} {x : H p} (e : cut p a x = x) {j : Channel}
        (h : (a,line) ≠ j) (n : TreeN) : val p j n x = 𝟘 := by
    have q : cut p a (basis p j n) = omegaHaarCompletion_zero p :=
        ff_buffer_read_cross p (.side TreeZ.zeroZ (s o) (by decide) []) width _ (pin j)
            (fun v => distinct h (Child.ext v)) n
    unfold val
    rw [← e]
    unfold cut at *
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,q,omegaHaarCompletion_pair_zero_left]
theorem unchanged {x : H p} {i j : Channel} (e : val p i o x = 𝟘) (f : val p j o x = 𝟘)
        (t : F) : spin p i j t x = x := by
    unfold spin
    apply r174AmbientRotation_fixed_of_orthogonal
    · rw [omegaHaarCompletion_pair_comm]; exact e
    · rw [omegaHaarCompletion_pair_comm]; exact f
theorem localKeep {a b : Bool} {x : H p} (e : cut p a x = x) :
    cut p a (station p d b x) = station p d b x := by
    have z : cut p a (shift p (output b) x) = shift p (output b) x := by
        by_cases g : a = b
        · subst b; exact ff_lateral_limit_outgoing p _ x e
        have u : shift p (output b) x = x := by
            apply ff_lateral_limit_off_bank
            intro n
            exact ⟨foreign p e (j := (b,line)) (fun v => g (congrArg Prod.fst v)) n,
                foreign p e (j := (b,vac)) (by intro v; cases v) n⟩
        rw [u,e]
    have w : val p (b,line) o (shift p (output b) x) = 𝟘 :=
        (flow p (output b) x o).2.1.trans (foreign p e (by intro v; cases v) o)
    rw [station,unchanged p (foreign p z (j := (b,light)) (by intro v; cases v) o) w]
    exact z
theorem regional {a : Bool} {x : H p} (e : cut p a x = x) :
    cut p a (device p k d x) = device p k d x := by
    have m : mix p k x = x :=
        unchanged p (foreign p e (by intro v; cases v) o) (foreign p e (by intro v; cases v) o) k
    have q : cut p a (tick p k d x) = tick p k d x := by
        rw [tick,m]
        exact localKeep p d (localKeep p d e)
    have f (b : Bool) : amplify p b (tick p k d x) = tick p k d x :=
        unchanged p (foreign p q (by intro v; cases v) o) (foreign p q (by intro v; cases v) o) _
    rw [device,power,f,f]
    exact q
theorem history {a b : Bool} (h : b ≠ a) (x : H p) (n : TreeN) :
    cut p b (UnaryPath.iterate (device p k d) n (cut p a x)) = omegaHaarCompletion_zero p := by
    apply Joint.PairCheck.lasting p (P := cut p a)
    · intro y
      exact regional p k d (omegaHaarCompletion_reminimize_idem p _ _)
    · intro y
      exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ y
          (cnna111_sibling_anchors_disjoint (.side TreeZ.zeroZ (s o) (by decide) []) width
              (pin (b,line)).idx (pin (a,line)).idx
              (fun v => distinct (fun w => h (congrArg Prod.fst w)) (Child.ext v)))

def retract (a : Bool) (x : H p) :=
    back p (a,cell) (a,atom) (val p (a,line) o x) x
theorem recover (a : Bool) (x : H p) : retract p a (amplify p a x) = x := by
    rw [retract,amplify,outside p (terminals a) (by intro e; cases e) (by intro e; cases e)]
    exact r174AmbientRotation_inverse p _ _ _ (frame p (terminals a)) _ (turn_unit _)
def rewind (x : H p) := reverseTick p k d (retract p false (retract p true x))
theorem recovery (x : H p) : rewind p k d (device p k d x) = x := by
    rw [rewind,device,power,recover,recover,(inverse p k d x).1]

theorem restore (a : Bool) (x : H p) : amplify p a (retract p a x) = x := by
    have e := backwards p (terminals a) (val p (a,line) o x) x
    have f := congrArg (val p (a,line) o) e
    rw [outside p (terminals a) (by intro h; cases h) (by intro h; cases h)] at f
    rw [amplify,retract,f]
    exact e
theorem restart (x : H p) : device p k d (rewind p k d x) = x := by
    rw [device,rewind,(inverse p k d _).2,power,restore,restore]
theorem cleanOptics (a : Bool) {x : H p} (h : Clean p x) :
    val p (a,light) o (device p k full x) = 𝟘 := by
    rw [device,intact p _ (by intro b e; cases e) (by intro b e; cases e),(matched p k a h).1]
theorem singleWindow {x : H p} (h : Clean p x) (n : TreeN) (a : Bool) :
    val p (a,line) o (UnaryPath.iterate (device p k full) (s (s n)) x) = 𝟘 := by
    have c (j : TreeN) : Clean p (UnaryPath.iterate (device p k full) j x) := by
        induction j with
        | nil => exact h
        | cons i j ih => cases i; exact cleanPower p k full ih
    let y := UnaryPath.iterate (device p k full) (s n) x
    have e (b : Bool) : val p (b,light) o y = 𝟘 := cleanOptics p k b (c n)
    have q := readSpin p split k y
    rw [e,e,Source.still] at q
    change val p (a,line) o (device p k full y) = 𝟘
    rw [device,intact p _ (by intro b z; cases z) (by intro b z; cases z),(matched p k a (c (s n))).2]
    cases a
    · exact (Prod.mk.inj q).1
    · exact (Prod.mk.inj q).2
end CNNA.Wave
