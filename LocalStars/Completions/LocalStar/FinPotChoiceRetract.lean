module

public import LocalStar.CompCompleteness
public import LocalStar.BarycentricChoiceRetract
public import LocalStar.BarycentricLocalObstructions

@[expose] public section

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.SComplex

open FTree Ground Energy

variable {b : TreeN}

private theorem r25FinPot_eq (u v : FinPot b) (hf : u.fn = v.fn)
    (hs : u.supp = v.supp) : u = v := by
  cases u with
  | mk uf us uh =>
    cases v with
    | mk vf vs vh =>
      change uf = vf at hf
      change us = vs at hs
      cases hf
      cases hs
      rfl

private theorem r25CodeSupport (f : Word (Child b) → QStar) (s : List (Word (Child b))) :
    mapL Prod.fst (mapL (fun v => (v, f v)) s) = s := by
  induction s with
  | nil => rfl
  | cons v vs ih => exact congrArg (List.cons v) ih

theorem r25CodeFinPot_exact (u : FinPot b) :
    codeFinPot (mapL (fun v => (v, u.fn v)) u.supp) = u := by
  apply r25FinPot_eq
  · funext v
    change lookupQ (mapL (fun w => (w, u.fn w)) u.supp) v = u.fn v
    cases e : memB v u.supp with
    | true => exact lookupQ_map_mem u.fn _ ((memB_iff v _).mp e)
    | false =>
      have h := (memB_false_iff v _).mp e
      rw [lookupQ_map_not_mem u.fn _ h, u.vanish v h]
  · exact r25CodeSupport u.fn u.supp

def r25FinPotDecode (b : TreeN) (n : TreeN) : FinPot b := codeFinPot (decCoefList b n)

theorem r25FinPotDecode_surj (u : FinPot b) : ∃ n, r25FinPotDecode b n = u := by
  obtain ⟨n, hn⟩ := decCoefList_surj (mapL (fun v => (v, u.fn v)) u.supp)
  refine ⟨n, ?_⟩
  unfold r25FinPotDecode
  rw [hn]
  exact r25CodeFinPot_exact u

def r25CountWitness (b : TreeN) (n : TreeN) : FinPot b :=
  ⟨fun _ => 𝟘, mapL (fun _ : UnitChild => ([] : Word (Child b))) n, fun _ _ => rfl⟩

theorem r25CountWitness_count (b : TreeN) (n : TreeN) : (countL (r25CountWitness b n).supp) = n := by
  induction n with
  | nil => rfl
  | cons c p ih =>
    cases c
    change TreeN.succ (countL (r25CountWitness b p).supp) = TreeN.succ p
    exact congrArg TreeN.succ ih

theorem r25FinPotChoice_iff_choiceNN (b : TreeN) : FinPotChoice b ↔ TreeR.ChoiceNN := by
  constructor
  · intro h
    exact choiceNN_iff.mpr (choiceInto_of_surj (show ChoiceInto (FinPot b) from h)
      (fun u => countL u.supp) (fun n => ⟨r25CountWitness b n, r25CountWitness_count b n⟩))
  · intro h
    exact choiceInto_of_decoder h (r25FinPotDecode b) r25FinPotDecode_surj

theorem r25BaryChoice_iff_FinPotChoice (c : Child b) : BaryChoice b ↔ FinPotChoice b :=
  (adv_baryChoice_iff_choiceNN c).trans (r25FinPotChoice_iff_choiceNN b).symm

theorem r25BaryChoice_zero : BaryChoice TreeN.zero := by
  intro P hP
  let z := BaryPtE.mk (vertexPt (b := TreeN.zero) [])
  refine ⟨fun _ => z, ?_⟩
  intro k
  obtain ⟨x, hx⟩ := hP k
  have h := baryPtE_zero_arity_eq x z
  rw [← h]
  exact hx

end LocalStar.SComplex
end
