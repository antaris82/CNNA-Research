import NativeMixTurn
import RationalQuarterCrossing

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeMixOrbit
open ConjugateCompiler NativeMixTurn

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "Cut" => OmegaHaarAnchorIndex
local notation "run" => PrimitiveConjugateMark.run
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def cosine0 (beta : QStar) : QStar := (𝟙+𝟙)*(beta*beta) + -𝟙
def cosine (beta : QStar) : QStar := (𝟙+𝟙)*(cosine0 beta*cosine0 beta) + -𝟙

theorem cosine_lift (beta : QStar) : aa (ofQ beta) = ofQ (cosine beta) := by
    unfold aa a cosine cosine0
    have he : (omegaRealTwo : F) = 𝟙+𝟙 := rfl
    rw [he]
    simp only [ofQ_add,ofQ_mul,ofQ_neg,ofQ_one]

def embed (p : N) (b f : H p) (beta : QStar) (z : QStar × QStar) : H p :=
    plane p b f (ofQ beta) (ofQ z.1)
      ((mass (ofQ beta)*kk (ofQ beta))*ofQ z.2)

theorem embed_step (p : N) (b f : H p) (beta : QStar) (z : QStar × QStar)
    (hb : B p b b = 𝟙) (hf : B p f f = 𝟙) (hbf : B p b f = ofQ beta) :
    turn p b f (turn p b f (embed p b f beta z)) =
      embed p b f beta (RationalQuarterCrossing.step (cosine beta) z) := by
    unfold embed
    rw [double_plane p b f (ofQ beta) _ _ hb hf hbf]
    congr 1
    · change aa (ofQ beta)*ofQ z.1 + -(kk (ofQ beta)*(mass (ofQ beta)*kk (ofQ beta)*ofQ z.2)) =
        ofQ (cosine beta*z.1 + -(RationalQuarterCrossing.defect (cosine beta)*z.2))
      rw [mul_left_comm (kk (ofQ beta)) (mass (ofQ beta)*kk (ofQ beta)),
        mul_assoc (mass (ofQ beta)) (kk (ofQ beta)),
        ← mul_assoc (kk (ofQ beta)) (kk (ofQ beta)),
        ← mul_assoc (mass (ofQ beta)) (kk (ofQ beta)*kk (ofQ beta)),
        ← double_defect,cosine_lift]
      unfold RationalQuarterCrossing.defect
      simp only [ofQ_add,ofQ_mul,ofQ_neg,ofQ_one]
    · change mass (ofQ beta)*kk (ofQ beta)*ofQ z.1 +
        aa (ofQ beta)*(mass (ofQ beta)*kk (ofQ beta)*ofQ z.2) =
        mass (ofQ beta)*kk (ofQ beta)*ofQ (z.1+cosine beta*z.2)
      rw [cosine_lift,ofQ_add,ofQ_mul,left_distrib,mul_left_comm (ofQ (cosine beta))]

def normal (p : N) (g : Mark) : H p := run p g.conjugator (U p g.edge)

theorem normal_unit (p : N) (g : Mark) : B p (normal p g) (normal p g) = 𝟙 := by
    unfold normal PrimitiveConjugateMark.run
    rw [p3dk_primitive_word_pair,r163EdgeUnit_pair_self]

def twice (g h : Mark) : List Mark := [h,g,h,g]

theorem twice_actual (p : N) (g h : Mark) (x : H p) :
    program p (twice g h) x = turn p (normal p g) (normal p h)
      (turn p (normal p g) (normal p h) x) := by
    change ideal p h (ideal p g (ideal p h (ideal p g x))) = _
    simp only [ideal_rank,normal,turn]

theorem program_append (p : N) (G L : List Mark) (x : H p) :
    program p (appL G L) x = program p G (program p L x) := by
    induction G with
    | nil => rfl
    | cons g G ih =>
      change ideal p g (program p (appL G L) x) = _
      rw [ih]
      rfl

def repeats (g h : Mark) : TreeN → List Mark
    | [] => []
    | _::n => appL (twice g h) (repeats g h n)

theorem orbit_bind (p : N) (g h : Mark) (beta : QStar)
    (he : B p (normal p g) (normal p h) = ofQ beta) (n : TreeN) (z : QStar × QStar) :
    program p (repeats g h n) (embed p (normal p g) (normal p h) beta z) =
      embed p (normal p g) (normal p h) beta (RationalQuarterCrossing.orbit (cosine beta) n z) := by
    induction n with
    | nil => rfl
    | cons i n ih =>
      cases i
      change program p (appL (twice g h) (repeats g h n)) _ = _
      rw [program_append,twice_actual,ih]
      exact embed_step p _ _ beta _ (normal_unit p g) (normal_unit p h) he

end LocalStar.Rootless.NativeMixOrbit
