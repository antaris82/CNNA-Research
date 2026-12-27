import Phase3_0270.EarlyInlet

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain
open CNNA.ReducedScores
namespace CNNA.EarlyInlet

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "W" => omegaHaarCompletion_energy
local notation "R" => nativeOutletSurvival
local notation "P" => cl104Pow
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE

local notation "cn" => (natCast : TreeN → QStar)
def scaledTime (b j : TreeN) : F := ofQ (cn j*(c109T b*c109T b))

theorem time_mono (b : TreeN) {i j : TreeN} (h : i ≤ₚ j) :
        scaledTime b i ≤ scaledTime b j :=
    ofQ_le_ofQ (TOField.mul_le_mul_of_nonneg_right (mul_self_nonneg _) (TOField.natCast_le h))

theorem time_nonneg (b j : TreeN) : 𝟘 ≤ scaledTime b j := by
    have h := time_mono b (TreeN.zero_le j)
    have h0 : scaledTime b o = 𝟘 := by
        change ofQ ((𝟘 : QStar)*(c109T b*c109T b)) = 𝟘
        rw [zero_mul,ofQ_zero]
    rw [h0] at h
    exact h

def RightAtZero (f : F → F) : Prop :=
    ∀ k, ∃ l, ∀ t : F, 𝟘 ≤ t → t ≤ E l → Near k (f t) (f 𝟘)

def sample (f : F → F) (b : TreeN) (u : C) (v : State) (d : Bool) : TreeN → F
    | [] => 𝟘
    | _::n => weight d (pulse b u v n) * f (scaledTime b n) + sample f b u v d n

theorem sample_bound (f : F → F) (b : TreeN) (u : C) (v : State) (d : Bool) (k n : TreeN)
        (h : ∀ j, j ≤ₚ n → Near k (f (scaledTime b j)) (f 𝟘)) :
        let S := book (weight d) b u v n
        let T := sample f b u v d n
        T ≤ S*f 𝟘 + S*E k ∧ S*f 𝟘 ≤ T + S*E k := by
    induction n with
    | nil =>
        change 𝟘 ≤ 𝟘*f 𝟘 + 𝟘*E k ∧ 𝟘*f 𝟘 ≤ 𝟘 + 𝟘*E k
        rw [zero_mul,zero_mul,zero_add]
        exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
    | cons j n ih =>
        cases j
        have h1 := h n (TreeN.le_succ n)
        have h2 := ih (fun i hi => h i (TreeN.le_trans hi (TreeN.le_succ n)))
        let y := weight d (pulse b u v n)
        let S := book (weight d) b u v n
        let T := sample f b u v d n
        have hy : 𝟘 ≤ y := positive_weight d _
        have step {a a' t t' : F} (ha : a ≤ a' + E k) (ht : t ≤ t' + S*E k) :
                y*a + t ≤ y*a' + t' + (y*E k + S*E k) := by
            have hz := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left hy ha) ht
            rw [left_distrib,add_add_add_comm] at hz
            exact hz
        change y*f (scaledTime b n)+T ≤ (y+S)*f 𝟘 + (y+S)*E k ∧
            (y+S)*f 𝟘 ≤ y*f (scaledTime b n)+T + (y+S)*E k
        rw [right_distrib,right_distrib]
        exact ⟨step h1.1 h2.1,step h1.2 h2.2⟩


theorem sample_uniform (f : F → F) (hf : RightAtZero f) (L : TreeN → TreeN)
        (hl : ConvergesTo (fun b => scaledTime b (L b)) 𝟘) (p : N) (x : V p) (k : TreeN) :
        ∃ m : TreeN, ∀ b, m ≤ₚ b → ∀ n, n ≤ₚ L b → ∀ y : V p, W p y ≤ W p x →
        ∀ (c : SixArm.Site) (u : C), r173RotationUnit u → ∀ d,
          Near k (sample f b u (SixArm.read p c y) d n)
                 (SixArm.score p c b u (weight d) y n * f 𝟘) := by
    obtain ⟨j,hj⟩ := dyadic (W p x) k
    obtain ⟨l,hf'⟩ := hf j
    obtain ⟨m,hm⟩ := hl l
    refine ⟨m,?_⟩
    intro b hb n hn y hy c u hu d
    have he : scaledTime b (L b) ≤ E l := by
        have h := (hm b hb).1
        rw [zero_add] at h
        exact h
    have h' := sample_bound f b u (SixArm.read p c y) d j n (fun i hi =>
        hf' _ (time_nonneg b i) (TreeR.le_trans (time_mono b (TreeN.le_trans hi hn)) he))
    have hj0 : 𝟘 ≤ E j := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (eps_nonneg _)
    have h1 := TreeR.le_trans (score_bound p c b u hu y n d) hy
    rw [SixArm.score_eq p c b u hu] at h1 ⊢
    have h2 := TreeR.mul_le_mul_of_nonneg_left hj0 h1
    rw [mul_comm,mul_comm (E j)] at h2
    have ht := TreeR.le_trans h2 hj
    exact ⟨TreeR.le_trans h'.1 (TreeR.add_le_add_left _ ht),
           TreeR.le_trans h'.2 (TreeR.add_le_add_left _ ht)⟩

private theorem join_err {x y z : F} {k : TreeN}
        (h : x ≤ y+E (s k)) (g : y ≤ z+E (s k)) : x ≤ z+E k := by
    have hh := TreeR.le_trans h (TreeR.add_le_add_right (E (s k)) g)
    rw [add_assoc,half] at hh
    exact hh

theorem sample_limit (f : F → F) (hf : RightAtZero f) (L : TreeN → TreeN)
        (hl : ConvergesTo (fun b => scaledTime b (L b)) 𝟘) (p : N) (x : V p)
        (y : TreeN → V p) (hy : ∀ b, W p (y b) ≤ W p x)
        (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ b, r173RotationUnit (u b)) (d : Bool) (m : F)
        (h : ConvergesTo (fun b => SixArm.score p (c b) b (u b) (weight d) (y b) (L b)) m) :
        ConvergesTo (fun b => sample f b (u b) (SixArm.read p (c b) (y b)) d (L b)) (m*f 𝟘) := by
    intro k
    obtain ⟨i,hi⟩ := sample_uniform f hf L hl p x (s k)
    obtain ⟨j,hj⟩ := TreeR.converges_mul h (omegaRealConverges_constant (f 𝟘)) (s k)
    refine ⟨TreeN.maxN i j,?_⟩
    intro b hb
    have ha := hi b (TreeN.le_trans (TreeN.le_maxN_left _ _) hb) (L b) (TreeN.le_refl _)
        (y b) (hy b) (c b) (u b) (hu b) d
    have ht := hj b (TreeN.le_trans (TreeN.le_maxN_right _ _) hb)
    exact ⟨join_err ha.1 ht.1,join_err ht.2 ha.2⟩

theorem weak_atom (f : F → F) (hf : RightAtZero f) (L : TreeN → TreeN)
        (hL : JointReduction.Deep L) (hl : ConvergesTo (fun b => scaledTime b (L b)) 𝟘)
        (p : N) (x : V p) (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ b, r173RotationUnit (u b)) (d : Bool) (m : F)
        (h : ConvergesTo (fun b => mass p (c b) x d) m) :
        ConvergesTo (fun b => sample f b (u b) (SixArm.read p (c b) x) d (L b)) (m*f 𝟘) :=
    sample_limit f hf L hl p x (fun _ => x) (fun _ => TreeR.le_refl _) c u hu d m
        ((atom_iff p x L hL (short_gain L hl) c u hu d m).mp h)

theorem reduced_weak_atom (f : F → F) (hf : RightAtZero f) (L : TreeN → TreeN)
        (hL : JointReduction.Deep L) (hl : ConvergesTo (fun b => scaledTime b (L b)) 𝟘)
        (p : N) (x : V p) (e : TreeN → OmegaHaarAnchorIndex) (he : ReducedDecision.Exhausts e)
        (H : TreeN → TreeN) (hH : JointReduction.Deep H)
        (c : TreeN → SixArm.Site) (u : TreeN → C)
        (hu : ∀ b, r173RotationUnit (u b)) (d : Bool) (m : F)
        (h : ConvergesTo (fun b => mass p (c b) x d) m) :
        ConvergesTo (fun b => sample f b (u b)
            (SixArm.read p (c b) (JointReduction.cut p (c b) x (e b) (H b))) d (L b)) (m*f 𝟘) :=
    sample_limit f hf L hl p x (fun b => JointReduction.cut p (c b) x (e b) (H b))
        (fun b => JointReduction.contract p (c b) x (e b) (H b)) c u hu d m
        ((reduced_atom_iff p x e he H hH L hL (short_gain L hl) c u hu d m).mp h)


theorem discounted_time :
        ∃ m : TreeN, ∀ b, m ≤ₚ b → ∀ n, P (R b) n * scaledTime b n ≤ gain b n := by
    obtain ⟨m,hm⟩ := eventual_scaled_emission_lower
    refine ⟨m,?_⟩
    intro b hb n
    let z := ofQ (c109T b*c109T b)
    have hz : z ≤ cl104Beta b * cl104Beta b := by
        rw [cl104_beta_sq_rational]
        apply ofQ_le_ofQ
        have h := TOField.mul_le_mul_of_nonneg_left (mul_self_nonneg (c109T b)) (hm b hb)
        have h1 : (c109T b*c109T b) * (r249P b*r249P b) = 𝟙 := by
            rw [mul_comm,mul_mul_mul_comm (r249P b) (r249P b) (c109T b),c109_Pt,mul_one]
        rw [mul_one,← mul_assoc,h1,one_mul] at h
        exact h
    have h0 : scaledTime b o = 𝟘 := by
        change ofQ ((𝟘 : QStar)*(c109T b*c109T b)) = 𝟘
        rw [zero_mul,ofQ_zero]
    have hs (j : TreeN) : scaledTime b (s j) = z + scaledTime b j := by
        change ofQ ((𝟙+cn j)*(c109T b*c109T b)) = _
        rw [right_distrib,one_mul,ofQ_add]
        rfl
    have h := discounted b 𝟘 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one)
        (scaledTime b) (fun _ => 𝟘) (fun _ => z) (fun _ => 𝟘) h0 rfl hs (fun _ => (zero_add _).symm)
        (fun _ => by rw [zero_mul,zero_add,mul_one]; exact hz) n
    rw [zero_mul,mul_zero,zero_add,mul_one] at h
    exact h

theorem short_iff (L : TreeN → TreeN) :
        ConvergesTo (fun b => scaledTime b (L b)) 𝟘 ↔
        ConvergesTo (fun b => gain b (L b)) 𝟘 := by
    refine ⟨short_gain L,?_⟩
    intro h k
    obtain ⟨i,hi⟩ := discounted_time
    obtain ⟨j,hj⟩ := h (s o)
    obtain ⟨l,hl⟩ := h (s k)
    refine ⟨TreeN.maxN (TreeN.maxN i j) l,?_⟩
    intro b hb
    let n := L b
    have hh := TreeN.le_of_maxN_le_left hb
    have hd := hi b (TreeN.le_of_maxN_le_left hh) n
    have h1 := (hj b (TreeN.le_of_maxN_le_right hh)).1
    have h2 := (hl b (TreeN.le_of_maxN_le_right hb)).1
    have hg : gain b n ≤ P (R b) n := by
        rw [zero_add] at h1
        have ha := TreeR.add_le_add h1 h1
        rw [half] at ha
        change gain b n + gain b n ≤ ofQ (eps o) at ha
        rw [eps_zero,ofQ_one] at ha
        have he : 𝟙 + -gain b n = P (R b) n := by
            rw [gain,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
        have ht := TreeR.add_le_add_right (-gain b n) ha
        change gain b n + gain b n + -gain b n ≤ 𝟙 + -gain b n at ht
        rw [add_assoc,add_neg_cancel,add_zero,he] at ht
        exact ht
    have h3 := TreeR.mul_le_mul_of_nonneg_left (time_nonneg b n) hg
    rw [mul_comm,mul_comm (scaledTime b n)] at h3
    have h4 := TreeR.add_le_add hd (TreeR.le_trans h3 hd)
    have he : P (R b) n + gain b n = 𝟙 := by
        rw [gain,add_comm 𝟙,← add_assoc,add_neg_cancel,zero_add]
    rw [← right_distrib,he,one_mul] at h4
    rw [zero_add] at h2
    have h5 := TreeR.add_le_add h2 h2
    rw [half] at h5
    have hp : 𝟘 ≤ E k := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (eps_nonneg _)
    rw [zero_add]
    exact ⟨TreeR.le_trans h4 h5,c109_add_nonneg (time_nonneg b n) hp⟩

end CNNA.EarlyInlet
