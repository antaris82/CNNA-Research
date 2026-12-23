import ServiceProgram
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService
namespace CNNA.DotServiceFirst
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "T" => TreeN.PathLT
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm

theorem none_prefix (f : TreeN → Bool) (b : TreeN) :
    probe f b = none → ∀ j, L j b → f j = false := by
    induction b with
    | nil =>
        intro h j hj
        have e : j = o := TreeN.le_antisymm hj (TreeN.zero_le j)
        rw [e]
        change (if f o then some o else none) = none at h
        cases he : f o with
        | false => rfl
        | true => rw [he] at h; contradiction
    | cons i b ih =>
        cases i
        intro h j hj
        change probe f (s b) = none at h
        rw [show s b = UnitChild.only :: b from rfl,probe] at h
        cases hprev : probe f b with
        | some a => rw [hprev] at h; contradiction
        | none =>
            rw [hprev] at h
            rcases TreeN.lt_or_eq_or_gt j (s b) with hlt | he | hgt
            · exact ih hprev j (TreeN.le_of_lt_succ hlt)
            · rw [he]
              cases hf : f (s b) with
              | false => rfl
              | true => rw [hf] at h; contradiction
            · exact False.elim (TreeN.lt_irrefl j (TreeN.lt_of_le_of_lt hj hgt))

theorem first_prefix (f : TreeN → Bool) (b : TreeN) :
    ∀ d, probe f b = some d → ∀ j, T j d → f j = false := by
    induction b with
    | nil =>
        intro d h j hj
        change (if f o then some o else none) = some d at h
        cases he : f o with
        | false => rw [he] at h; contradiction
        | true =>
            rw [he] at h
            have e : o = d := Option.some.inj h
            rw [← e] at hj
            exact False.elim (TreeN.not_lt_zero j hj)
    | cons i b ih =>
        cases i
        intro d h j hj
        change probe f (s b) = some d at h
        rw [show s b = UnitChild.only :: b from rfl,probe] at h
        cases he : probe f b with
        | some a =>
            rw [he] at h
            exact ih a he j ((Option.some.inj h).symm ▸ hj)
        | none =>
            rw [he] at h
            cases hf : f (s b) with
            | false => rw [hf] at h; contradiction
            | true =>
                rw [hf] at h
                have e : s b = d := Option.some.inj h
                rw [← e] at hj
                exact none_prefix f b he j (TreeN.le_of_lt_succ hj)

variable (p : N) (g : FFLateralSite)
theorem local_first_release (k l y m : Quad) {xs : List (H p)}
    (hm : eval m = mass p g xs) (b d : TreeN) (h : localPoll k l y m b = some d) :
    Release p g (eval k) (eval l) (eval y) xs d ∧
    ∀ j, T j d → ¬ Release p g (eval k) (eval l) (eval y) xs j := by
    refine ⟨(permission_iff p g k l y m hm d).mp ((probe_sound (permission k l y m) b).1 d h),?_⟩
    intro j hj hr
    have ht := (permission_iff p g k l y m hm j).mpr hr
    have hf := first_prefix (permission k l y m) b d h j hj
    rw [hf] at ht
    contradiction

theorem deadline_unique (k l y m : Quad) {xs : List (H p)}
    (hm : eval m = mass p g xs) (b c d e : TreeN)
    (h : localPoll k l y m b = some d) (h' : localPoll k l y m c = some e) : d = e := by
    have hd := local_first_release p g k l y m hm b d h
    have he := local_first_release p g k l y m hm c e h'
    rcases TreeN.lt_or_eq_or_gt d e with hlt | heq | hgt
    · exact False.elim (he.2 d hlt hd.1)
    · exact heq
    · exact False.elim (hd.2 e hgt he.1)

end CNNA.DotServiceFirst
