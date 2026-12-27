import Phase3_0270.Barrier

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)


local notation "two" => TreeN.two

private theorem scale_two (a : F) : num two*(a*H) = a := by
  rw [show two = s u from rfl,successor,TreeR.natR_one,right_distrib,one_mul,
    ← left_distrib,c109_half_double,mul_one]

private theorem budget {a e : F} {p m l : TreeN} (ha : 𝟘<a) (hp : L two p)
    (he : e<a+ -num l) (st : Step a e p m) : L (s l) m := by
  apply TreeN.succ_le_of_lt
  apply (TreeN.le_or_lt m l).resolve_left
  intro hl
  have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (TreeR.mul_pos ha c109_half_pos))
    (cast_le hp)
  rw [mul_comm _ (num two),scale_two,mul_comm _ (num p)] at hh
  exact TreeR.not_lt_of_le (TreeR.add_le_add hh (negative (cast_le hl)))
    (TreeR.lt_of_le_of_lt st.small he)

private theorem paired {a : F} {p k m v l : TreeN}
    (h : p=k+two) (g : m=s l+v) :
    drift a (two+p) (l+m) = a+ -num l + drift a p m ∧
    drift a k v = num (s l)+ -a + drift a p m := by
  constructor
  · rw [drift_add,drift,scale_two]
  · rw [h,g,TreeN.add_comm k,drift_add,drift,drift,scale_two,← add_assoc,add_assoc (num (s l)),
      ← add_assoc (-a),neg_add_cancel,zero_add,add_neg_cancel,zero_add]

private theorem combine {x y d f t e : F} (h : 𝟘 ≤ x+d) (g : 𝟘 ≤ y+f)
    (hx : x+y=𝟙+(t+t)) (ht : t≤e)
    (hd : d≤margin two+e) (hf : f≤margin (s two)+e) :
    𝟘 ≤ 𝟙+(margin two+margin (s two))+(e+e+(e+e)) := by
  have hh := TreeR.add_le_add h g
  rw [zero_add,add_add_add_comm,hx] at hh
  have hz := TreeR.le_trans hh (TreeR.add_le_add
    (TreeR.add_le_add_left 𝟙 (TreeR.add_le_add ht ht)) (TreeR.add_le_add hd hf))
  rwa [add_add_add_comm _ e,add_add_add_comm] at hz

theorem no_pair {a : F} {l N : TreeN} (ha : 𝟘<a)
    (hl : num l<a) (hu : a<num (s l)) (hr : Returns a)
    (rule : ∀ k m, L N (s k) → 𝟘<drift a (s k) m → 𝟘 ≤ drift a (s k) m + margin (s k)) :
    False := by
  let d := margin two+margin (s two)
  have hd : 𝟘 < -(𝟙+d) := by
    have hh : d < -𝟙 := SeedBounds.pair_lt
    have hg := TreeR.add_lt_add_right (𝟙:F) hh
    rw [add_comm d,neg_add_cancel] at hg
    have hn := strictneg hg
    rwa [neg_zero] at hn
  obtain ⟨f,hf,hfd,hfl⟩ := shrink hd (ltgap.mpr hl)
  obtain ⟨e,he,hef,_⟩ := shrink hf hf
  have h4 := ltplus (TreeR.le_of_lt hef) hef
  have h2 := TreeR.add_lt_add_right f hf
  have h1 := TreeR.add_lt_add_right e he
  rw [zero_add] at h2 h1
  apply hr (two+N) e he
  rintro ⟨p,m,hp,st⟩
  have hm := budget ha (TreeN.le_trans (TreeN.le_add two N) (TreeN.le_of_lt hp))
    (TreeR.lt_trans (TreeR.lt_trans h1 hef) (TreeR.lt_trans h2 hfl)) st
  obtain ⟨v,hv⟩ := TreeN.exists_of_le hm
  obtain ⟨j,hj⟩ := TreeN.exists_of_le (TreeN.succ_le_of_lt hp)
  rw [← TreeN.add_succ,TreeN.add_assoc,TreeN.succ_add N,TreeN.add_comm two] at hj
  let k := N+j
  have hk : L N (s k) := TreeN.le_trans (TreeN.le_add N j) (TreeN.le_succ k)
  have hn : L N (two+p) := TreeN.le_trans
    (TreeN.le_trans (TreeN.le_add_left N two) (TreeN.le_of_lt hp)) (TreeN.le_add_left p two)
  obtain ⟨hplus,hminus⟩ := paired (a:=a) hj hv
  have hpos : 𝟘 < drift a (two+p) (l+m) := by
    have hh := pluslt (ltgap.mpr hl) st.nonneg
    rwa [zero_add,← hplus] at hh
  have hneg : 𝟘 < drift a (s k) v := by
    have hh := pluslt (ltgap.mpr hu) st.nonneg
    rwa [zero_add,← hminus] at hh
  have both : drift a (two+p) (l+m)+drift a (s k) v=𝟙+(drift a p m+drift a p m) := by
    rw [hplus,hminus,successor,add_add_add_comm,add_right_comm (num l),
      add_add_add_comm a,add_comm (num l) (-a),← add_assoc a,add_neg_cancel,zero_add,
      ← add_assoc (num l),add_neg_cancel,zero_add]
  have first : 𝟘 ≤ drift a (two+p) (l+m)+margin (two+p) := by
    rw [show two = s u from rfl,TreeN.succ_add] at hn hpos ⊢
    exact rule _ _ hn hpos
  have final := combine first (rule k v hk hneg) both st.small (st.upper two) (st.back _ hj)
  have hh := TreeR.add_lt_add_right (𝟙+d) (TreeR.lt_trans h4 hfd)
  rw [neg_add_cancel,add_comm] at hh
  exact TreeR.not_lt_of_le final hh

end CNNA.PaperECalibration
