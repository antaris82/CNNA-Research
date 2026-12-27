import Phase3_0270.ReturnStep

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
namespace CNNA.PaperELag

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)

def total (f : TreeN → F) : TreeN → F
  | [] => 𝟘
  | _::n => total f n + f n

theorem total_next (f : TreeN → F) (n : TreeN) :
    total f (s n) = total f n + f n := rfl

theorem next_num (n : TreeN) : num (s n) = num n + 𝟙 := by
  rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one]

theorem total_add (f g : TreeN → F) (n : TreeN) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | nil => exact (zero_add _).symm
  | cons d n ih =>
    cases d
    change total _ n + _ = (total f n + f n) + (total g n + g n)
    rw [ih,add_assoc,← add_assoc (total g n),add_comm (total g n),add_assoc,← add_assoc]

theorem total_neg (f : TreeN → F) (n : TreeN) :
    total (fun i => -f i) n = -total f n := by
  induction n with
  | nil => exact neg_zero.symm
  | cons d n ih =>
    cases d
    change total _ n + _ = -(total f n + f n)
    rw [ih,neg_add]

theorem total_const (x : F) (n : TreeN) : total (fun _ => x) n = num n*x := by
  induction n with
  | nil => exact (zero_mul x).symm
  | cons d n ih =>
    cases d
    change total _ n + x = num (s n)*x
    rw [ih,next_num,right_distrib,one_mul]

theorem total_mono {f g : TreeN → F} (h : ∀ i, f i ≤ g i) (n : TreeN) :
    total f n ≤ total g n := by
  induction n with
  | nil => exact TreeR.le_refl _
  | cons d n ih => cases d; exact TreeR.add_le_add ih (h n)

def Bdd (f : TreeN → F) : Prop := ∀ n, 𝟘 ≤ f n ∧ f n ≤ 𝟙

theorem total_bounds {f : TreeN → F} (h : Bdd f) (n : TreeN) :
    𝟘 ≤ total f n ∧ total f n ≤ num n := by
  have a := total_mono (f:=fun _ => 𝟘) (g:=f) (fun i => (h i).1) n
  have b := total_mono (f:=f) (g:=fun _ => 𝟙) (fun i => (h i).2) n
  rw [total_const,mul_zero] at a
  rw [total_const,mul_one] at b
  exact ⟨a,b⟩

theorem total_append (f : TreeN → F) (m n : TreeN) :
    total f (m+n) = total f m + total (fun i => f (m+i)) n := by
  induction n with
  | nil => rw [show ([] : TreeN) = o from rfl,TreeN.add_zero]; exact (add_zero _).symm
  | cons d n ih =>
    cases d
    change total f (m+s n) = total f m + (total _ n + f (m+n))
    rw [TreeN.add_succ,total_next,ih,add_assoc]

theorem band_diff {x y a : F} (hx : 𝟘 ≤ x ∧ x ≤ a) (hy : 𝟘 ≤ y ∧ y ≤ a) :
    Tiny (x + -y) a := by
  have l := TreeR.add_le_add hx.1 (flip hy.2)
  have r := TreeR.add_le_add hx.2 (flip hy.1)
  rw [zero_add] at l
  rw [neg_zero,add_zero] at r
  exact ⟨l,r⟩

theorem boundary {f : TreeN → F} (h : Bdd f) (m n : TreeN) :
    Tiny (total (fun i => f (m+i)) n + -total f n) (num m) := by
  have a := total_append f m n
  rw [TreeN.add_comm,total_append] at a
  have b := congrArg (fun x => x + -total f m) a
  change _ + -total f m = _ + -total f m at b
  rw [add_right_comm (total f m),add_neg_cancel,zero_add,add_assoc] at b
  rw [← b,add_comm (total f n),add_assoc,add_neg_cancel,add_zero]
  exact band_diff (total_bounds (f:=fun i => f (n+i)) (fun i => h _) m) (total_bounds h m)

def Mean (f : TreeN → F) (x : F) : Prop :=
  ∀ e : F, 𝟘 < e → ∃ K : F, ∀ n : TreeN, Tiny (total f n + -(num n*x)) (K + num n*e)

theorem Mean.congr {f g : TreeN → F} {x : F} (h : Mean f x) (he : ∀ i, f i = g i) :
    Mean g x := (funext he : f = g) ▸ h

theorem Mean.const (x : F) : Mean (fun _ => x) x := by
  intro e he
  refine ⟨𝟘,fun n => ?_⟩
  rw [total_const,add_neg_cancel,zero_add]
  have h := num_times_nonneg n he
  exact ⟨by have a := flip h; rwa [neg_zero] at a,h⟩

theorem Mean.plus {f g : TreeN → F} {x y : F} (h : Mean f x) (t : Mean g y) :
    Mean (fun i => f i + g i) (x+y) := by
  intro e he
  have hp := TreeR.mul_pos c109_half_pos he
  obtain ⟨a,ha⟩ := h (H*e) hp
  obtain ⟨b,hb⟩ := t (H*e) hp
  refine ⟨a+b, fun n => ?_⟩
  have q := (ha n).plus (hb n)
  rw [add_assoc,← add_assoc (-(num n*x)),add_comm (-(num n*x)),add_assoc (total g n),
      ← neg_add,← left_distrib,← add_assoc,add_assoc a,← add_assoc (num n*(H*e)),
      add_comm (num n*(H*e)) b,add_assoc b,← left_distrib,half_split,← add_assoc a] at q
  rw [total_add]
  exact q

theorem Mean.negate {f : TreeN → F} {x : F} (h : Mean f x) :
    Mean (fun i => -f i) (-x) := by
  intro e he
  obtain ⟨a,ha⟩ := h e he
  refine ⟨a, fun n => ?_⟩
  rw [total_neg,mul_neg,← neg_add]
  exact (ha n).negate

theorem Mean.replace {f g : TreeN → F} {x K : F} (h : Mean f x)
    (b : ∀ n, Tiny (total g n + -total f n) K) : Mean g x := by
  intro e he
  obtain ⟨a,ha⟩ := h e he
  refine ⟨K+a, fun n => ?_⟩
  have q := (b n).plus (ha n)
  rw [← add_assoc,add_assoc (total g n),neg_add_cancel,add_zero,← add_assoc K] at q
  exact q

