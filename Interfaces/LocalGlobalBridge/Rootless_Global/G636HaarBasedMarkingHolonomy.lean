import Rootless_Global.G635HaarReversibleMarkingSteps

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

inductive r173MarkingPath (p v : OmegaNode TreeN.zero) (c : TreeN) :
    (M N : r173Marking c) → r173MarkingIso p v c M N → Prop where
  | stay (M : r173Marking c) : r173MarkingPath p v c M M (r173PlaneIso_id p _ _)
  | left (M N : r173Marking c) (I : r173MarkingIso p v c M N)
      (hfixed : M.right=N.right) (hsub : ∀ j, InL j M.left → InL j N.left)
      (hne : countL M.left ≠ countL N.left)
      (hor : r172LeftOriented p v c M.left M.right N.left I.forward) : r173MarkingPath p v c M N I
  | right (M N : r173Marking c) (I : r173MarkingIso p v c M N)
      (hfixed : M.left=N.left) (hsub : ∀ j, InL j M.right → InL j N.right)
      (hne : countL M.right ≠ countL N.right)
      (hor : r172RightOriented p v c M.left M.right N.right I.forward) : r173MarkingPath p v c M N I
  | reverse {M N : r173Marking c} {I : r173MarkingIso p v c M N}
      (h : r173MarkingPath p v c M N I) : r173MarkingPath p v c N M (r173PlaneIso_reverse p _ _ _ _ I)
  | join {M N O : r173Marking c} {I : r173MarkingIso p v c M N} {J : r173MarkingIso p v c N O}
      (hI : r173MarkingPath p v c M N I) (hJ : r173MarkingPath p v c N O J) :
      r173MarkingPath p v c M O (r173PlaneIso_comp p _ _ _ _ _ _ I J)

def r173Holonomy (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c)
    (H : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) : Prop :=
  ∃ I : r173MarkingIso p v c M M, r173MarkingPath p v c M M I ∧
    ∀ U, r173MarkingMember p v c M U → H U=I.forward U

theorem r173Holonomy_id (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c) :
    r173Holonomy p v c M id :=
  ⟨r173PlaneIso_id p _ _,.stay M,fun _ _ => rfl⟩

theorem r173Holonomy_member (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c)
    (H : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hH : r173Holonomy p v c M H) (U : OmegaHaarNamedEnergyCompletion p) (hU : r173MarkingMember p v c M U) :
    r173MarkingMember p v c M (H U) := by
  obtain ⟨I,_,h⟩ := hH
  rw [h U hU]
  exact I.forward_mem U hU

theorem r173Holonomy_pair (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c)
    (H : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hH : r173Holonomy p v c M H) (U V : OmegaHaarNamedEnergyCompletion p)
    (hU : r173MarkingMember p v c M U) (hV : r173MarkingMember p v c M V) :
    omegaHaarCompletion_pair p (H U) (H V)=omegaHaarCompletion_pair p U V := by
  obtain ⟨I,_,h⟩ := hH
  rw [h U hU,h V hV]
  exact I.forward_pair U V hU hV

theorem r173Holonomy_comp (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c)
    (H K : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hH : r173Holonomy p v c M H) (hK : r173Holonomy p v c M K) :
    r173Holonomy p v c M (fun U => K (H U)) := by
  obtain ⟨I,hI,hi⟩ := hH
  obtain ⟨J,hJ,hj⟩ := hK
  refine ⟨r173PlaneIso_comp p _ _ _ _ _ _ I J,.join hI hJ,?_⟩
  intro U hU
  change K (H U)=J.forward (I.forward U)
  rw [hi U hU,hj _ (I.forward_mem U hU)]

theorem r173Holonomy_inverse (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c)
    (H : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hH : r173Holonomy p v c M H) :
    ∃ K : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p,
      r173Holonomy p v c M K ∧ ∀ U, r173MarkingMember p v c M U → K (H U)=U ∧ H (K U)=U := by
  obtain ⟨I,hI,hi⟩ := hH
  refine ⟨I.backward,⟨r173PlaneIso_reverse p _ _ _ _ I,.reverse hI,fun _ _ => rfl⟩,?_⟩
  intro U hU
  constructor
  · rw [hi U hU,I.left_inverse U hU]
  · rw [hi _ (I.backward_mem U hU),I.right_inverse U hU]

theorem r173Holonomy_congr (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c)
    (H K : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hH : r173Holonomy p v c M H) (he : ∀ U, r173MarkingMember p v c M U → K U=H U) :
    r173Holonomy p v c M K := by
  obtain ⟨I,hI,hi⟩ := hH
  exact ⟨I,hI,fun U hU => (he U hU).trans (hi U hU)⟩

theorem r173MarkedRectangle_holonomy_exists (p v : OmegaNode TreeN.zero) (c : TreeN) (cs es ds fs : List TreeN)
    (hc : NodupL cs) (he : NodupL es) (hd : NodupL ds) (hf : NodupL fs)
    (hv : InL c cs) (hl : ∀ j, InL j cs → InL j es) (hr : ∀ j, InL j ds → InL j fs)
    (hleft : countL cs ≠ countL es) (hright : countL ds ≠ countL fs)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hb : TreeN.PathLT TreeN.zero (countL es))
    (hm : TreeN.PathLT TreeN.zero (countL ds)) (hn : TreeN.PathLT TreeN.zero (countL fs)) :
    let M : r173Marking c := ⟨cs,ds,hc,hd,hv,ha,hm⟩
    ∃ H : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p,
      r173Holonomy p v c M H ∧ H (r173MarkingA p v c M) ≠ r173MarkingA p v c M := by
  dsimp only
  let M : r173Marking c := ⟨cs,ds,hc,hd,hv,ha,hm⟩
  let N : r173Marking c := ⟨es,ds,he,hd,hl c hv,hb,hm⟩
  let O : r173Marking c := ⟨cs,fs,hc,hf,hv,ha,hn⟩
  let S : r173Marking c := ⟨es,fs,he,hf,hl c hv,hb,hn⟩
  obtain ⟨L,hL⟩ := r173MarkedLeft_reversible p v c cs ds es hc hd he hv hl hleft ha hm hb
  obtain ⟨R,hR⟩ := r173MarkedRight_reversible p v c cs ds fs hc hd hf hv hr hright ha hm hn
  obtain ⟨R',hR'⟩ := r173MarkedRight_reversible p v c es ds fs he hd hf (hl c hv) hr hright hb hm hn
  obtain ⟨L',hL'⟩ := r173MarkedLeft_reversible p v c cs fs es hc hf he hv hl hleft ha hn hb
  have hPL : r173MarkingPath p v c M N L := .left M N L rfl hl hleft hL
  have hPR : r173MarkingPath p v c M O R := .right M O R rfl hr hright hR
  have hPR' : r173MarkingPath p v c N S R' := .right N S R' rfl hr hright hR'
  have hPL' : r173MarkingPath p v c O S L' := .left O S L' rfl hl hleft hL'
  let I : r173MarkingIso p v c M S := r173PlaneIso_comp p _ _ _ _ _ _ L R'
  let J : r173MarkingIso p v c M S := r173PlaneIso_comp p _ _ _ _ _ _ R L'
  let K : r173MarkingIso p v c M M := r173PlaneIso_comp p _ _ _ _ _ _ I (r173PlaneIso_reverse p _ _ _ _ J)
  have hI : r173MarkingPath p v c M S I := .join hPL hPR'
  have hJ : r173MarkingPath p v c M S J := .join hPR hPL'
  have hK : r173MarkingPath p v c M M K := .join hI (.reverse hJ)
  refine ⟨K.forward,⟨K,hK,fun _ _ => rfl⟩,?_⟩
  let A := r173MarkingA p v c M
  change K.forward A ≠ A
  intro heq
  have h := congrArg J.forward heq
  change J.forward (J.backward (I.forward A))=J.forward A at h
  rw [J.right_inverse _ (I.forward_mem A (r173MarkingA_mem p v c M))] at h
  change R'.forward (L.forward A)=L'.forward (R.forward A) at h
  exact (r172MarkedRectangle_nonflat p v c cs es ds fs hc he hd hf hv (hl c hv) hleft hright ha hb hm hn
    L.forward R.forward R'.forward L'.forward (r172LeftOriented_fixed p v c cs ds es _ hL)
    (r172RightOriented_fixed p v c cs ds fs _ hR) (r172RightOriented_fixed p v c es ds fs _ hR')
    (r172LeftOriented_fixed p v c cs fs es _ hL')) h

end Rootless
end LocalStar
