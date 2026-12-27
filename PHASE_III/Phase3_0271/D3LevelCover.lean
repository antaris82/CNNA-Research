import Phase3_0271.D3CircularCover

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeBinary CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.RealLattice CNNA.PaperEWaiting.ClosedIntervalMean CNNA.PaperEWaiting.FiniteUnionBounds
open CNNA.PaperEWaiting.BandAlgebra CNNA.PaperEWaiting.CircularCover CNNA.PaperEWaiting.CoverMeanBound
open CNNA.PaperEWaiting.TransverseArcBound CNNA.PaperEWaiting.TransverseStability
open CNNA.PaperEWaiting.ProfileRadius CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.ActualWaitingMean
open CNNA.PaperEWaiting.EarlyBox CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.LevelCover
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

theorem block_add (b : Bool) (n t : TreeN) :
    ActualIntervals.block b (n+t)=ActualIntervals.block b n+(t+t) := by
  have eq : (n+t)+(n+t)=(n+n)+(t+t) := by
    rw [TreeN.add_assoc,← TreeN.add_assoc t n t,TreeN.add_comm t n,TreeN.add_assoc n t t,← TreeN.add_assoc]
  cases b
  · exact eq
  · change s ((n+t)+(n+t))=s (n+n)+(t+t)
    rw [eq,TreeN.succ_add]

private theorem nonnegative_square_sum (a b : F) : 𝟘≤a*a+b*b := by
  have z:=TreeR.add_le_add (c109_mul_self_nonneg a) (c109_mul_self_nonneg b)
  rwa [zero_add] at z

theorem common_bound (a b d : F) (hP : 𝟘<a*a+b*b) :
    ∃ R : F, 𝟘<R ∧ Tiny d R ∧ radius a b≤R := by
  let T:=absR d
  let S:=radius a b
  let R:=T+S+𝟙
  have ht:=absR_nonneg d
  have hs:=TreeR.le_of_lt (radius_square a b hP).1
  have htS:=TreeR.add_le_add ht hs
  rw [zero_add] at htS
  have hp:=TreeR.add_le_add_right 𝟙 htS
  rw [zero_add] at hp
  have hR:=TreeR.lt_of_lt_of_le TreeR.zero_lt_one hp
  have hT : T≤R := by
    have z:=TreeR.add_le_add_left T hs
    rw [add_zero] at z
    exact TreeR.le_trans z (TreeR.le_of_lt (above TreeR.zero_lt_one))
  have hS : S≤R := by
    have z:=TreeR.add_le_add_right S ht
    rw [zero_add] at z
    exact TreeR.le_trans z (TreeR.le_of_lt (above TreeR.zero_lt_one))
  have hd := flip (neg_le_absR d)
  rw [neg_neg] at hd
  exact ⟨R,hR,(show Tiny d T from ⟨hd,le_absR d⟩).widen hT,hS⟩

private theorem cap_product (C ε : F) (hC : 𝟘≤C) (hε : 𝟘<ε) :
    ∃ u : F, 𝟘<u ∧ u≤ε ∧ ∀ δ, 𝟘≤δ → δ≤u → C*δ<𝟙 := by
  have hC' : 𝟘<C+𝟙 := by
    have z:=TreeR.add_le_add_right 𝟙 hC
    rw [zero_add] at z
    exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one z
  obtain ⟨r,hr,hrr⟩:=positive_inverse (C+𝟙) hC'
  obtain ⟨u,hu,huε,hur⟩:=smaller hε hr
  refine ⟨u,hu,TreeR.le_of_lt huε,?_⟩
  intro δ hd hdu
  have h1 : C*δ≤(C+𝟙)*δ := by
    have t:=TreeR.mul_le_mul_of_nonneg_left hd (TreeR.le_of_lt (above (x:=C) TreeR.zero_lt_one))
    rwa [mul_comm δ C,mul_comm δ (C+𝟙)] at t
  have h2:=TreeR.mul_lt_mul_of_pos_left hC' (TreeR.lt_of_le_of_lt hdu hur)
  rw [hrr] at h2
  exact TreeR.lt_of_le_of_lt h1 h2

def NearLevel (a b d δ : F) (parity : Bool) (n : TreeN) : Prop :=
  Tiny (sig a b (ActualIntervals.block parity n)+ -d) δ

def NearBranch (a b d δ : F) (parity sign : Bool) (n : TreeN) : Prop :=
  NearLevel a b d δ parity n ∧
    (if sign then 𝟘≤slp a b (ActualIntervals.block parity n) else slp a b (ActualIntervals.block parity n)≤𝟘)

theorem inside_cover (j : Child (r248Arity o)) (a b d : F) (parity : Bool)
    (hP : 𝟘<a*a+b*b) (hd : d*d<a*a+b*b) :
    ∃ ε C : F, 𝟘<ε ∧ 𝟘≤C ∧ ∀ δ, 𝟘≤δ → δ≤ε →
      ¬¬∃ l : List Interval, lengthSum l≤C*δ ∧
        ∀ n, NearLevel a b d δ parity n→¬¬anyClosure l (phaseAt (base parity) n) := by
  obtain ⟨R,hR,hD,hRad⟩:=common_bound a b d hP
  obtain ⟨ε,C,hε,hC,hbound⟩:=transverse_arc_bound j a b d R hP hR hD hd hRad
  obtain ⟨u,hu,huε,hcap⟩:=cap_product C ε hC hε
  let K:=(C+C)+(C+C)
  have hK : 𝟘≤K := by
    have z:=TreeR.add_le_add hC hC
    rw [zero_add] at z
    have t:=TreeR.add_le_add z z
    rwa [zero_add] at t
  refine ⟨u,K+K,hu,by
    have t:=TreeR.add_le_add hK hK
    rwa [zero_add] at t,?_⟩
  intro δ hδ hδu
  let E:=C*δ
  have hE:=r84C_mul_nonneg hC hδ
  have hPair (sign : Bool) (n m : TreeN) (hn : NearBranch a b d δ parity sign n)
      (hm : NearBranch a b d δ parity sign m) : CircularNear (phaseAt (base parity) n) (phaseAt (base parity) m) E := by
    rw [phase_block,phase_block]
    have hPair' : ∀ n r : TreeN, NearBranch a b d δ parity sign n→NearBranch a b d δ parity sign (n+r)→
        CircularNear (D (ActualIntervals.block parity n)) (D (ActualIntervals.block parity (n+r))) E := by
      intro n r hn hm
      have eq := block_add parity n r
      rw [eq]
      apply d_shift_near _ _ _ hE
      have a' : Tiny (sig a b (ActualIntervals.block parity n+(r+r))+ -d) δ := by
        have z:=hm.1
        unfold NearLevel at z
        rwa [eq] at z
      apply hbound (ActualIntervals.block parity n) (r+r) δ (TreeR.le_trans hδu huε) (hcap δ hδ hδu) hn.1 a'
      cases sign
      · right
        have h':slp a b (ActualIntervals.block parity (n+r))≤𝟘:=hm.2
        rw [eq] at h'
        exact ⟨hn.2,h'⟩
      · left
        have h':𝟘≤slp a b (ActualIntervals.block parity (n+r)):=hm.2
        rw [eq] at h'
        exact ⟨hn.2,h'⟩
    rcases TreeN.le_total n m with h|h
    · obtain ⟨r,hr⟩:=TreeN.exists_of_le h
      subst m
      exact hPair' n r hn hm
    · obtain ⟨r,hr⟩:=TreeN.exists_of_le h
      subst n
      exact circular_symm (hPair' m r hm hn)
  have hp:=bounded_branch (base parity) (NearBranch a b d δ parity true) E hE (hPair true)
  have hn:=bounded_branch (base parity) (NearBranch a b d δ parity false) E hE (hPair false)
  apply nn_bind hp
  rintro ⟨l,hl,hcl⟩
  apply nn_map hn
  rintro ⟨r,hr,hcr⟩
  refine ⟨l++r,?_,?_⟩
  · rw [lengthSum_append]
    have z:=TreeR.add_le_add hl hr
    have eq : (E+E)+(E+E)=K*δ := by
      unfold E K
      rw [right_distrib,right_distrib (C) C δ]
    rw [eq,← right_distrib] at z
    exact z
  · intro n h
    apply nn_map (nn_excluded_middle (slp a b (ActualIntervals.block parity n)<𝟘))
    intro v
    rcases v with v|v
    · exact (append_closure _ _ _).2 (Or.inr (hcr n ⟨h,TreeR.le_of_lt v⟩))
    · exact (append_closure _ _ _).2 (Or.inl (hcl n ⟨h,TreeR.le_of_not_lt v⟩))

theorem outside_empty (j : Child (r248Arity o)) (a b d : F) (hP : 𝟘<a*a+b*b)
    (hd : a*a+b*b<d*d) :
    ∃ ε : F, 𝟘<ε ∧ ∀ k δ, 𝟘≤δ→δ≤ε→¬Tiny (sig a b k+ -d) δ := by
  obtain ⟨R,hR,hD,hRad⟩:=common_bound a b d hP
  let gap:=d*d+ -(a*a+b*b)
  have hgap:=gap_pos hd
  have hRR := TreeR.lt_trans hR (above (x:=R) hR)
  obtain ⟨r,hr,hr'⟩:=positive_inverse (R+R) hRR
  let ε:=r*(H*gap)
  have hε:=TreeR.mul_pos hr (TreeR.mul_pos c109_half_pos hgap)
  have heq : ε*(R+R)=H*gap := by
    unfold ε
    rw [mul_comm (r*(H*gap)),← mul_assoc,hr',one_mul]
  have hsmall : H*gap<gap := by
    have z:=above (x:=H*gap) (TreeR.mul_pos c109_half_pos hgap)
    rwa [half_split] at z
  refine ⟨ε,hε,?_⟩
  intro k δ hδ hδε h
  have hS:=signal_bounded a b (phaseX k) (phaseY k) (phase_unit_actual j k) hP
  have hS':Tiny (sig a b k) R := (show Tiny (sig a b k) (radius a b) from hS).widen hRad
  have hSq:=square_bounded (sig a b k) (radius a b) hS
  rw [(radius_square a b hP).2] at hSq
  have hdiff:=tiny_product h (hS'.plus hD)
  rw [← square_difference] at hdiff
  have h1 := hdiff.negate.2
  rw [neg_add,neg_neg,add_comm] at h1
  have h2:=TreeR.add_le_add_right (sig a b k*sig a b k) h1
  rw [add_assoc,neg_add_cancel,add_zero] at h2
  have h3:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hRR) hδε
  rw [mul_comm (R+R) δ,mul_comm (R+R) ε,heq] at h3
  have h4:=TreeR.add_le_add h3 hSq
  have h5:=TreeR.le_trans h2 h4
  have h6:=TreeR.add_lt_add_right (a*a+b*b) hsmall
  rw [add_assoc,neg_add_cancel,add_zero] at h6
  exact TreeR.not_lt_of_le h5 h6

theorem single_level_cover (j : Child (r248Arity o)) (a b d : F) (parity : Bool)
    (hP : 𝟘<a*a+b*b) (hd : d*d<a*a+b*b ∨ a*a+b*b<d*d) :
    ∃ ε C : F, 𝟘<ε ∧ 𝟘≤C ∧ ∀ δ, 𝟘≤δ → δ≤ε →
      ¬¬∃ l : List Interval, lengthSum l≤C*δ ∧
        ∀ n, NearLevel a b d δ parity n→¬¬anyClosure l (phaseAt (base parity) n) := by
  rcases hd with h|h
  · exact inside_cover j a b d parity hP h
  · obtain ⟨ε,hε,he⟩:=outside_empty j a b d hP h
    refine ⟨ε,𝟘,hε,TreeR.le_refl _,fun δ hδ hd nn=>nn ⟨[],?_,?_⟩⟩
    · change (𝟘:F)≤𝟘*δ
      rw [zero_mul]; exact TreeR.le_refl _
    · intro n h
      exact False.elim (he _ _ hδ hd h)

end CNNA.PaperEWaiting.LevelCover
