import SixArmDecision

namespace CNNA.NamedCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.JointStep CNNA.SixArmBudget CNNA.RealProtectedDecision CNNA.SixArmDecision

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "N" => OmegaNode TreeN.zero
local notation "Xc" => OmegaHaarNamedEnergyCauchy
local notation "J" => omegaHaarNamedEnergy_class
local notation "E" => (fun k => (ofQ (eps k) : F))

private theorem margin {w x : F} (h : w < x) : ∃ k : TreeN, w + E k < x := by
    obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between ((TreeR.pos_iff (x+ -w)).2 h)
    have hq0 : 𝟘 < q := by
        apply TreeR.lt_of_ofQ_lt
        rw [ofQ_zero]
        exact hq
    obtain ⟨k,hk⟩ := TOField.exists_eps_lt hq0
    have hh := TreeR.add_lt_add_right w (TreeR.lt_trans (TreeR.ofQ_lt_ofQ hk) hq')
    rw [add_assoc,neg_add_cancel,add_zero,add_comm] at hh
    exact ⟨k,hh⟩

private theorem smaller {l r a d : F} (h : a ≤ d) (hk : Locked l r d) : Locked l r a :=
    hk.imp (fun hl => TreeR.lt_of_le_of_lt (TreeR.add_le_add_left _ h) hl)
        (fun hr => TreeR.lt_of_le_of_lt (TreeR.add_le_add_left _ h) hr)

private theorem widened {a : F} (l : Ledger a) (m : TreeN → TreeN) (hf : l.Fires) :
        ∃ k n, TreeN.PathLE (m k) n ∧ Locked (l.left n) (l.right n) (l.rest n + E k) := by
    obtain ⟨j,hj|hj⟩ := hf
    · obtain ⟨k,hk⟩ := margin ((left_lock_iff_majority (l.balance j)).mp hj)
      let n := TreeN.maxN (m k) j
      have hh := (l.accounts_monotone (TreeN.le_maxN_right (m k) j)).1
      have e : l.left n + l.right n + (l.rest n + E k) = a + E k := by
          rw [← add_assoc,l.balance]
      exact ⟨k,n,TreeN.le_maxN_left _ _,Or.inl ((left_lock_iff_majority e).mpr
          (TreeR.lt_of_lt_of_le hk (TreeR.add_le_add hh hh)))⟩
    · have h := l.balance j
      rw [add_comm (l.left j)] at h
      obtain ⟨k,hk⟩ := margin ((left_lock_iff_majority h).mp hj)
      let n := TreeN.maxN (m k) j
      have hh := (l.accounts_monotone (TreeN.le_maxN_right (m k) j)).2
      have e : l.right n + l.left n + (l.rest n + E k) = a + E k := by
          rw [← add_assoc,add_comm (l.right n),l.balance]
      exact ⟨k,n,TreeN.le_maxN_left _ _,Or.inr ((left_lock_iff_majority e).mpr
          (TreeR.lt_of_lt_of_le hk (TreeR.add_le_add hh hh)))⟩

def Certified (p : N) (c : SixArm.Site) (b : TreeN) (u : C) (X : Xc p) : Prop :=
    ∃ k n, TreeN.PathLE (inletMod p X k) n ∧
        Locked (SixArm.score p c b u plus (J p X) n) (SixArm.score p c b u minus (J p X) n)
            (D (SixArm.bank p c (SixArm.path p c b u (J p X) n)) + E k)

theorem certificate_iff_fires (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (X : Xc p) (I : F)
        (hI : ∀ n, inputPrefix (SixArm.inlet p c (J p X)) n ≤ I)
        (hIC : ConvergesTo (inputPrefix (SixArm.inlet p c (J p X))) I) :
        Certified p c b u X ↔ (omegaLedger p c b u hu (J p X) I hI).Fires := by
    let l := omegaLedger p c b u hu (J p X) I hI
    let a := SixArm.inlet p c (J p X)
    constructor
    · rintro ⟨k,n,hn,h⟩
      have hh := TreeR.le_trans (inlet_total_modulus p c X I hIC k)
          (TreeR.add_le_add_right (E k) (prefix_mono a hn))
      have ht := TreeR.add_le_add_right (-inputPrefix a n) hh
      rw [add_right_comm (inputPrefix a n),add_neg_cancel,zero_add] at ht
      obtain ⟨hl,hr,hk⟩ := omega_ledger_reads p c b u hu (J p X) I hI n
      refine ⟨n,?_⟩
      rw [hl,hr,hk]
      exact smaller (TreeR.add_le_add_left _ ht) h
    · intro hf
      obtain ⟨k,n,hn,h⟩ := widened l (inletMod p X) hf
      obtain ⟨hl,hr,hk⟩ := omega_ledger_reads p c b u hu (J p X) I hI n
      unfold l at h
      rw [hl,hr,hk] at h
      have hh := TreeR.add_le_add_left (D (SixArm.bank p c (SixArm.path p c b u (J p X) n)))
          ((TreeR.nonneg_iff (I+ -inputPrefix a n)).2 (hI n))
      rw [add_zero] at hh
      exact ⟨k,n,hn,smaller (TreeR.add_le_add_right _ hh) h⟩

theorem certificate_iff_apart (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (X : Xc p) :
        ∃ L S, ConvergesTo (SixArm.score p c b u plus (J p X)) L ∧
            ConvergesTo (SixArm.score p c b u minus (J p X)) S ∧
            (Certified p c b u X ↔ S<L ∨ L<S) := by
    obtain ⟨I,hI,L,S,hIC,hL,hS,_,_,hf⟩ := omega_complete_decision p c b u hu (J p X)
    exact ⟨L,S,hL,hS,(certificate_iff_fires p c b u hu X I hI hIC).trans hf⟩

end CNNA.NamedCertificate
