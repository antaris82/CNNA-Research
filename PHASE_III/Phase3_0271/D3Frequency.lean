import Phase3_0271.D3Cesaro
import Phase3_0271.D3Window

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperELag
open CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration CNNA.PaperECompletion

namespace CNNA.PaperEWaiting

local notation "F" => TreeR QStar
local notation "num" => (TreeR.natR : TreeN → F)
local notation "N" => OmegaNode TreeN.zero

def ArcBounds (f : TreeN → F) (x : F) : Prop :=
    ∀ δ : F, 𝟘 < δ → ∃ lo hi : TreeN → F, ∃ a b : F,
      Mean lo a ∧ Mean hi b ∧ (∀ i, lo i ≤ f i ∧ f i ≤ hi i) ∧ x ≤ a + δ ∧ b ≤ x + δ

private theorem side {a x δ u t K : F} (n : TreeN)
    (ht : t ≤ u) (hu : u ≤ num n*a + (K + num n*δ)) (ha : a ≤ x+δ) :
    t ≤ num n*x + (K + num n*(δ+δ)) := by
    have h := TreeR.add_le_add_right (K+num n*δ)
        (TreeR.mul_le_mul_of_nonneg_left (CNNA.PaperECompletion.num_nonneg n) ha)
    rw [left_distrib,add_assoc,add_left_comm (num n*δ),← left_distrib] at h
    exact TreeR.le_trans (TreeR.le_trans ht hu) h

private theorem base_nonneg {f : TreeN → F} {a e K : F}
    (h : ∀ n : TreeN, Tiny (total f n + -(num n*a)) (K + num n*e)) : 𝟘 ≤ K := by
    have z := (h TreeN.zero).2
    rw [TreeR.natR_zero,zero_mul,zero_mul,neg_zero,add_zero,add_zero] at z
    exact z

theorem arc_mean {f : TreeN → F} {x : F} (h : ArcBounds f x) : Mean f x := by
    intro e he
    have hd := TreeR.mul_pos c109_half_pos he
    obtain ⟨lo,hi,a,b,hl,hr,ht,ha,hb⟩ := h _ hd
    obtain ⟨A,hA⟩ := hl _ hd
    obtain ⟨B,hB⟩ := hr _ hd
    refine ⟨A+B,fun n => ?_⟩
    have yl := (from_small (hA n)).2
    have yr := (from_small (hB n)).1
    have lt := total_mono (f:=lo) (g:=f) (fun i => (ht i).1) n
    have rt := total_mono (f:=f) (g:=hi) (fun i => (ht i).2) n
    have us := side n rt yr hb
    rw [half_split] at us
    have ls := TreeR.mul_le_mul_of_nonneg_left (CNNA.PaperECompletion.num_nonneg n) ha
    rw [left_distrib] at ls
    have t := TreeR.le_trans ls (TreeR.add_le_add_right _ (TreeR.le_trans yl
        (TreeR.add_le_add_right _ lt)))
    rw [add_assoc,add_assoc A,← left_distrib,half_split] at t
    have l := TreeR.add_le_add_right (-(num n*x)) t
    rw [add_neg_cancel,add_right_comm (total f n)] at l
    have q := TreeR.add_le_add_left (-(A+num n*e)) l
    rw [add_zero,add_left_comm,neg_add_cancel,add_zero] at q
    have r := TreeR.add_le_add_right (-(num n*x)) us
    rw [add_right_comm (num n*x),add_neg_cancel,zero_add] at r
    have s := TreeR.add_le_add_left A (base_nonneg hB)
    have v := TreeR.add_le_add_right B (base_nonneg hA)
    rw [add_zero] at s
    rw [zero_add] at v
    exact ⟨TreeR.le_trans (flip (TreeR.add_le_add_right _ s)) q,
        TreeR.le_trans r (TreeR.add_le_add_right _ v)⟩

def smallStart (κ G : F) (v : TreeN → F) (m i : TreeN) : Prop :=
    𝟘 < v i ∧ bound κ m * (G*v i) < 𝟙

def largeWindow (κ : F) (v : TreeN → F) (m i : TreeN) : Prop :=
    𝟘 < v i ∧ (κ + -𝟙) * (amplifier (factor κ) m * v i) < factor κ

def waiting (p : N) (g : FFLateralSite) (κ G : F) (v : TreeN → F) (m i : TreeN) : Prop :=
    𝟘 < v i ∧ lamp p g (orbit p g κ (start_cell p g (G*v i)) m) < 𝟙

theorem frequency (p : N) (g : FFLateralSite) {κ G : F} (hk : 𝟙 < κ) (hg : 𝟙 ≤ G)
    {v : TreeN → F} (hv : ∀ i, v i ≤ 𝟙) (m : TreeN)
    {lo f hi : TreeN → F} (hl : Codes lo (smallStart κ G v m))
    (hf : Codes f (waiting p g κ G v m)) (hr : Codes hi (largeWindow κ v m))
    {a x b : F} (ha : Mean lo a) (hx : ArcBounds f x) (hb : Mean hi b) :
    (∀ n, total lo n ≤ total f n ∧ total f n ≤ total hi n) ∧
    TreeR.ConvergesTo (average f) x ∧ a ≤ x ∧ x ≤ b := by
    have l := code_order hl hf (fun i t => ⟨t.1,
        (window p g hk hg (TreeR.le_of_lt t.1) (hv i) m).1 t.2⟩)
    have r := code_order hf hr (fun i t => ⟨t.1,
        (window p g hk hg (TreeR.le_of_lt t.1) (hv i) m).2 t.2⟩)
    have h := arc_mean hx
    exact ⟨fun n => ⟨total_mono l n,total_mono r n⟩,h.converges,
        mean_order ha h l,mean_order h hb r⟩

end CNNA.PaperEWaiting
