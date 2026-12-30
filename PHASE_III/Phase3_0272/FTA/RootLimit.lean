import Phase3_0272.FTA.RootChain
import Phase3_0272.FTA.Deflation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track

def embedded (u : Point) : C := (ofQ u.1, ofQ u.2)

def Approaches (f : TreeN → C) (x : C) : Prop :=
    TreeR.ConvergesTo (fun n => (f n).1) x.1 ∧ TreeR.ConvergesTo (fun n => (f n).2) x.2

theorem Approaches.unique {f : TreeN → C} {x y : C} (h : Approaches f x)
        (k : Approaches f y) : x = y :=
    Prod.ext (TreeR.limit_unique h.1 k.1) (TreeR.limit_unique h.2 k.2)

theorem constant (a : C) : Approaches (fun _ => a) a :=
    ⟨omegaRealConverges_constant a.1,omegaRealConverges_constant a.2⟩

theorem Approaches.add {f g : TreeN → C} {x y : C} (h : Approaches f x)
        (k : Approaches g y) : Approaches (fun n => f n + g n) (x+y) :=
    ⟨TreeR.converges_add h.1 k.1,TreeR.converges_add h.2 k.2⟩

theorem Approaches.mul {f g : TreeN → C} {x y : C} (h : Approaches f x)
        (k : Approaches g y) : Approaches (fun n => f n * g n) (x*y) :=
    ⟨TreeR.converges_add (TreeR.converges_mul h.1 k.1)
        (TreeR.converges_neg (TreeR.converges_mul h.2 k.2)),
     TreeR.converges_add (TreeR.converges_mul h.2 k.1) (TreeR.converges_mul h.1 k.2)⟩

theorem Approaches.eval {f : TreeN → C} {x : C} (h : Approaches f x)
        (a : C) (cs : List C) :
        Approaches (fun n => horner a cs (f n)) (horner a cs x) := by
    induction cs with
    | nil => exact constant a
    | cons c cs ih => exact (ih.mul h).add (constant c)

def Mesh.limit (M : Mesh) : C := (mkR M.x, mkR M.y)

theorem Mesh.converges (M : Mesh) : Approaches (fun n => embedded (M.path n)) M.limit :=
    ⟨TreeR.ofQ_seq_converges M.x,TreeR.ofQ_seq_converges M.y⟩

def small (n : TreeN) (x : R) : Prop :=
    x ≤ ofQ (eps n) ∧ 𝟘 ≤ x + ofQ (eps n)

def test (n : TreeN) (x : C) : Prop := small n x.1 ∧ small n x.2

theorem drops (f : TreeN → R) (h : ∀ n, small n (f n)) : TreeR.ConvergesTo f 𝟘 := by
    intro k
    refine ⟨k,?_⟩
    intro n hk
    have hu : ofQ (eps n) ≤ (ofQ (eps k) : R) := TreeR.ofQ_le_ofQ (eps_le_eps hk)
    rw [zero_add]
    exact ⟨TreeR.le_trans (h n).1 hu,TreeR.le_trans (h n).2 (TreeR.add_le_add_left _ hu)⟩

theorem zero_limit (f : TreeN → C) (h : ∀ n, test n (f n)) : Approaches f 𝟘 :=
    ⟨drops _ (fun n => (h n).1),drops _ (fun n => (h n).2)⟩

def Checks (M : Mesh) (a : C) (cs : List C) : Prop :=
    ∀ n u, u ∈ M.nodes n → test n (horner a cs (embedded u))

theorem Mesh.vanishes (M : Mesh) (a : C) (cs : List C) (h : Checks M a cs) :
        horner a cs M.limit = 𝟘 :=
    (M.converges.eval a cs).unique (zero_limit _ (fun n => h n _ (M.lives n)))

def Meshes (a : C) : Prop := ∀ (c : C) (cs : List C), ∃ M : Mesh, Checks M a (c::cs)

theorem complete_split (a : C) (h : Meshes a) : AllSplit a := by
    apply one_to_all
    intro c cs
    obtain ⟨M, hM⟩ := h c cs
    exact ⟨M.limit,M.vanishes a (c::cs) hM⟩

theorem leading_unit (a : C) (h : EveryRoot a) : ∃ b : C, a * b = 𝟙 := by
    obtain ⟨r, hr⟩ := h (-𝟙) []
    change a * r + -𝟙 = 𝟘 at hr
    exact ⟨r,CRing.add_right_cancel (hr.trans (add_neg_cancel 𝟙).symm)⟩

theorem linear_exact (a b : C) (h : a*b = 𝟙) (c : C) :
        horner a [c] (-(b*c)) = 𝟘 := by
    change a * -(b*c) + c = 𝟘
    rw [mul_neg,← mul_assoc,h,one_mul,neg_add_cancel]

end CNNA.WordPolar.Track
