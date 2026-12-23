import Sync12Returns
import Herald12Order

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
open CNNA.PaperELagCoding CNNA.PaperELag CNNA.PaperEHerald
namespace CNNA.PaperESync

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT

variable {p : N} {h : TreeN → Bool} {E : TreeN → Prop} {n : TreeN} {d : TreeN → TreeN}

def Decodes (f : TreeN → Bool) (e : TreeN → Prop) := ∀ t, f t = true ↔ e t

theorem compare_indices {i j t v : TreeN} (hi : Accepted h i t) (hj : Accepted h j v) :
    Lt i j ↔ Lt t v := by
  refine ⟨fun lt => ?_,ordering h hi hj⟩
  rcases TreeN.lt_or_eq_or_gt t v with l|e|g
  · exact l
  · rw [e] at hi
    exact False.elim (TreeN.ne_of_lt lt (hi.2.symm.trans hj.2))
  · exact False.elim (TreeN.not_lt_of_le (TreeN.le_of_lt lt) (ordering h hj hi g))

theorem ordinal_iff (hf : Decodes h E) (k t : TreeN) :
    ordinal E k t ↔ Accepted h k t := by
  induction k generalizing t with
  | nil =>
    constructor
    · rintro ⟨ht,hh⟩
      refine ⟨(hf t).mpr ht,?_⟩
      rcases TreeN.eq_or_lt_of_le (TreeN.zero_le (prior h t)) with e|l
      · exact e.symm
      obtain ⟨j,hj,hk⟩ := accepted_before h l
      exact False.elim (hh j hj ((hf j).mp hk.1))
    · intro he
      refine ⟨(hf t).mp he.1,fun j hj hE => ?_⟩
      exact TreeN.not_lt_zero _ (ordering h (i:=prior h j) ⟨(hf j).mpr hE,rfl⟩ he hj)
  | cons c k ih =>
    cases c
    change ordinal E (s k) t ↔ Accepted h (s k) t
    constructor
    · rintro ⟨ht,v,hv,hvt,he⟩
      have ha := (ih v).mp hv
      have hb : Accepted h (prior h t) t := ⟨(hf t).mpr ht,rfl⟩
      refine ⟨hb.1,?_⟩
      rcases TreeN.eq_or_lt_of_le (TreeN.succ_le_of_lt (ordering h ha hb hvt)) with e|l
      · exact e.symm
      obtain ⟨j,hj,hk⟩ := accepted_before h l
      have hl := (compare_indices ha hk).mp (TreeN.lt_succ_self k)
      exact False.elim (he j hl hj ((hf j).mp hk.1))
    · intro hb
      have hk : Lt k (prior h t) := hb.2.symm ▸ TreeN.lt_succ_self k
      obtain ⟨v,hv,ha⟩ := accepted_before h hk
      refine ⟨(hf t).mp hb.1,v,(ih v).mpr ha,hv,fun j l r e => ?_⟩
      have hx : Accepted h (prior h j) j := ⟨(hf j).mpr e,rfl⟩
      exact TreeN.not_lt_of_le (TreeN.succ_le_of_lt (ordering h ha hx l)) (ordering h hx hb r)

theorem decoded_iff (hf : Decodes h E) (ha : aligned n d E) (k t : TreeN) :
    Accepted h k t ↔ L (s k) n ∧ t = lead d k :=
  (ordinal_iff hf k t).symm.trans (indexed n d ha k t)

theorem emitted (p : N) (q : C) (hf : Decodes h E) (ha : aligned n d E)
    {k : TreeN} (hk : L (s k) n) :
    h (lead d k) = true ∧
    recover p (marked p h q (lead d k)) = turn q k ∧
    marked p h q (s (lead d k)) = journey p q (s k) ∧
    ∀ a, balance p h q a (lead d k) = acc a q k := by
  have ht := (decoded_iff hf ha k (lead d k)).mpr ⟨hk,rfl⟩
  have he := per_event p h q ht
  exact ⟨ht.1,he.2.2,he.2.1,(prescribed p h q _ _ ht.2).2⟩

theorem finite_pair (p : N) (hf : Decodes h E) (ha : aligned n d E)
    {k l : TreeN} (hk : L (s (s (k+l))) n) :
    found p h ideal false (s (k+l)) ∧ found p h ideal true (s k) ↔ event l k = 𝟙 := by
  have ht := (decoded_iff hf ha (s (k+l)) _).mpr ⟨hk,rfl⟩
  apply by_rank p h k l (endTime:=s (lead d (s (k+l))))
  rw [prior_succ,ht.1,ht.2]
  exact TreeN.lt_succ_self _

theorem finite_count (p : N) (hf : Decodes h E) (ha : aligned n d E)
    (l m : TreeN) (hk : L (s (s (m+l))) n) (x : TreeN → Bool)
    (hx : ∀ i, Lt i m → (x i = true ↔
      found p h ideal false (s (i+l)) ∧ found p h ideal true (s i))) :
    total (event l) m = TreeR.natR (countMarks x m) := by
  apply total_marks
  intro i hi
  have hl := TreeN.add_le_add_right l (TreeN.le_of_lt hi)
  have he : L (s (s (i+l))) n := TreeN.le_trans (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ hl)) hk
  exact ((hx i hi).trans (finite_pair p hf ha he)).symm

end CNNA.PaperESync
