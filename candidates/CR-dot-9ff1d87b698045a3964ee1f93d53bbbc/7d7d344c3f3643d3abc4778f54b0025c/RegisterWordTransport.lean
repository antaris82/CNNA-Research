import RegisterCutUpdate

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RegisterWordTransport
open ActualRegisterProjection WordRegisterTail RegisterCutUpdate

local notation "S" => LocalStar.sumL

def translate {A B : Type} (m : A → Option B) : Word A → Option (Word B)
  | [] => some []
  | c::w => (m c).bind (fun j => (translate m w).map (fun v => j::v))

def selectedRead {A B : Type} (m : A → Option B) (v : Word B)
    (f : Word B → QStar) (w : Word A) : QStar :=
  match translate m w with
  | none => 𝟘
  | some t => f (appL t v)

theorem selected_sum {A B ι : Type} (m : A → Option B) (v : Word B)
    (L : List ι) (r : ι → Word B → QStar) (k : ι → QStar) (w : Word A) :
    WordRead L (fun i => selectedRead m v (r i)) k w =
      selectedRead m v (WordRead L r k) w := by
  unfold WordRead selectedRead
  cases hw : translate m w with
  | none =>
    simp only [hw]
    exact sumL_eq_zero (fun i _ => mul_zero (k i))
  | some t => simp only [hw]

def selectedGain {A B : Type} (m : A → Option B) (g : B → QStar) (c : A) : QStar :=
  match m c with
  | none => 𝟘
  | some j => g j

def selectedPull {A B ι : Type} (m : A → Option B) (p : B → (ι → QStar) → ι → QStar)
    (c : A) (k : ι → QStar) (i : ι) : QStar :=
  match m c with
  | none => 𝟘
  | some j => p j k i

private theorem selected_tri {A B ι : Type} (m : A → Option B) (v : Word B)
    (r : ι → Word B → QStar) (g : ι → B → QStar) (L : List ι) (ht : WordTriangular g r L) :
    WordTriangular (fun i => selectedGain m (g i)) (fun i => selectedRead m v (r i)) L := by
  induction L with
  | nil => exact trivial
  | cons i L ih =>
    obtain ⟨hl,b,hb⟩ := ht
    let bt (c : A) : ι → QStar := fun j => match m c with
      | none => 𝟘
      | some x => b x j
    refine ⟨ih hl,⟨bt,?_⟩⟩
    intro c w
    rw [selected_sum]
    cases hc : m c with
    | none =>
      have hz : bt c = fun _ => 𝟘 := by simp only [bt,hc]
      rw [hz]
      cases hw : translate m w with
      | none =>
        simp only [selectedRead,translate,hc,hw,Option.bind,selectedGain,zero_mul,add_zero]
      | some t =>
        simp only [selectedRead,translate,hc,hw,Option.bind,selectedGain,zero_mul,zero_add]
        exact (sumL_eq_zero (fun j _ => zero_mul (r j (appL t v)))).symm
    | some j =>
      have hbt : bt c = b j := by simp only [bt,hc]
      rw [hbt]
      cases hw : translate m w with
      | none =>
        simp only [selectedRead,translate,hc,hw,Option.bind,Option.map,selectedGain,mul_zero,add_zero]
      | some t =>
        simp only [selectedRead,translate,hc,hw,Option.bind,Option.map,selectedGain]
        exact hb j (appL t v)

def select {A B ι : Type} (d : Bank B ι) (m : A → Option B) (v : Word B) : Bank A ι where
  ids := d.ids
  r := fun i => selectedRead m v (d.r i)
  gain := fun i => selectedGain m (d.gain i)
  pull := selectedPull m d.pull
  tri := selected_tri m v d.r d.gain d.ids d.tri
  step := by
    intro c k w
    rw [selected_sum,selected_sum]
    cases hc : m c with
    | none =>
      cases hw : translate m w with
      | none => simp only [selectedRead,translate,hc,Option.bind,hw]
      | some t =>
        simp only [selectedRead,translate,hc,Option.bind,hw]
        have hzero : selectedPull m d.pull c k = fun _ => 𝟘 := by funext i; unfold selectedPull; rw [hc]
        rw [hzero]
        exact (read_zero d (appL t v)).symm
    | some j =>
      cases hw : translate m w with
      | none => simp only [selectedRead,translate,hc,Option.bind,hw,Option.map_none]
      | some t =>
        simp only [selectedRead,translate,hc,Option.bind,hw,Option.map_some]
        have hsel : selectedPull m d.pull c k = d.pull j k := by funext i; unfold selectedPull; rw [hc]
        rw [hsel]
        exact d.step j k (appL t v)
  stable := by
    intro i hi c
    unfold selectedGain
    cases hc : m c with
    | none => exact zero_lt_one
    | some j => exact d.stable i hi j

theorem select_eval {A B ι : Type} (d : Bank B ι) (m : A → Option B) (v : Word B)
    (k : ι → QStar) (w : Word A) :
    (select d m v).read k w = selectedRead m v (d.read k) w :=
  selected_sum m v d.ids d.r k w

theorem translate_some_map {A B : Type} (m : A → B) (w : Word A) :
    translate (fun c => some (m c)) w = some (mapL m w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change (translate (fun j => some (m j)) w).map (fun t => m c::t) = _
    rw [ih]
    rfl

def restrict {A B ι : Type} (d : Bank B ι) (m : A → B) (v : Word B) : Bank A ι :=
  select d (fun c => some (m c)) v

theorem restrict_eval {A B ι : Type} (d : Bank B ι) (m : A → B) (v : Word B)
    (k : ι → QStar) (w : Word A) :
    (restrict d m v).read k w = d.read k (appL (mapL m w) v) := by
  rw [restrict,select_eval,selectedRead,translate_some_map]

end LocalStar.Rootless.RegisterWordTransport
