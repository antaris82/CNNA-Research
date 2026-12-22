import LocalStar.PolyIdentity

open CSR CRing LocalStar PolyId
namespace CNNA.TerminalSupport

variable {K : Type} [CRing K]
local notation "oz" => TreeN.zero
local notation "sn" => TreeN.succ
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem packet_split (x y : K) :
        (((x + y) * (x + y)) + (-((x + (-y)) * (x + (-y))))) =
        ((𝟙 + 𝟙) * ((x * y) + (y * x))) := by
    let x' := PE.var oz
    let y' := PE.var (sn oz)
    exact polyCheck_sound (lookup [x, y]) (show polyCheck
        (((x' + y') * (x' + y')) + (-((x' + (-y')) * (x' + (-y')))))
        ((PE.one + PE.one) * ((x' * y') + (y' * x'))) = true from by decide +kernel)

theorem lossless_step (a x b w : K) :
        ((((a * x) + (-(b * w))) * ((a * x) + (-(b * w)))) + (((b * x) + (a * w)) * ((b * x) + (a * w)))) =
        (((a * a) + (b * b)) * ((x * x) + (w * w))) := by
    let a' := PE.var oz
    let x' := PE.var (sn oz)
    let b' := PE.var (sn (sn oz))
    let w' := PE.var (sn (sn (sn oz)))
    exact polyCheck_sound (lookup [a, x, b, w]) (show polyCheck
        ((((a' * x') + (-(b' * w'))) * ((a' * x') + (-(b' * w')))) + (((b' * x') + (a' * w')) * ((b' * x') + (a' * w'))))
        (((a' * a') + (b' * b')) * ((x' * x') + (w' * w'))) = true from by decide +kernel)

theorem backward_step (a x b w : K) :
        ((a * ((a * x) + (-(b * w)))) + (b * ((b * x) + (a * w)))) =
        (((a * a) + (b * b)) * x) := by
    let a' := PE.var oz
    let x' := PE.var (sn oz)
    let b' := PE.var (sn (sn oz))
    let w' := PE.var (sn (sn (sn oz)))
    exact polyCheck_sound (lookup [a, x, b, w]) (show polyCheck
        ((a' * ((a' * x') + (-(b' * w')))) + (b' * ((b' * x') + (a' * w'))))
        (((a' * a') + (b' * b')) * x') = true from by decide +kernel)

theorem adjoint_telescope (h a b x w : K) :
        (((h * ((a * a) + (b * b))) * x) + (-((a * h) * ((a * x) + (-(b * w)))))) =
        ((b * h) * ((b * x) + (a * w))) := by
    let h' := PE.var oz
    let a' := PE.var (sn oz)
    let b' := PE.var (sn (sn oz))
    let x' := PE.var (sn (sn (sn oz)))
    let w' := PE.var (sn (sn (sn (sn oz))))
    exact polyCheck_sound (lookup [h, a, b, x, w]) (show polyCheck
        (((h' * ((a' * a') + (b' * b'))) * x') + (-((a' * h') * ((a' * x') + (-(b' * w'))))))
        ((b' * h') * ((b' * x') + (a' * w'))) = true from by decide +kernel)

theorem score_compression (x q p y : K) :
        ((x * ((q * x) + (p * y))) + (y * ((p * x) + (-(q * y))))) =
        ((q * ((x * x) + (-(y * y)))) + ((((𝟙 + 𝟙) * p) * x) * y)) := by
    let x' := PE.var oz
    let q' := PE.var (sn oz)
    let p' := PE.var (sn (sn oz))
    let y' := PE.var (sn (sn (sn oz)))
    exact polyCheck_sound (lookup [x, q, p, y]) (show polyCheck
        ((x' * ((q' * x') + (p' * y'))) + (y' * ((p' * x') + (-(q' * y')))))
        ((q' * ((x' * x') + (-(y' * y')))) + ((((PE.one + PE.one) * p') * x') * y')) = true from by decide +kernel)

theorem gram_square_first (q x p y : K) :
        ((q * ((q * x) + (p * y))) + (p * ((p * x) + (-(q * y))))) =
        (((q * q) + (p * p)) * x) := by
    let q' := PE.var oz
    let x' := PE.var (sn oz)
    let p' := PE.var (sn (sn oz))
    let y' := PE.var (sn (sn (sn oz)))
    exact polyCheck_sound (lookup [q, x, p, y]) (show polyCheck
        ((q' * ((q' * x') + (p' * y'))) + (p' * ((p' * x') + (-(q' * y')))))
        (((q' * q') + (p' * p')) * x') = true from by decide +kernel)

theorem gram_square_second (p q x y : K) :
        ((p * ((q * x) + (p * y))) + (-(q * ((p * x) + (-(q * y)))))) =
        (((q * q) + (p * p)) * y) := by
    let p' := PE.var oz
    let q' := PE.var (sn oz)
    let x' := PE.var (sn (sn oz))
    let y' := PE.var (sn (sn (sn oz)))
    exact polyCheck_sound (lookup [p, q, x, y]) (show polyCheck
        ((p' * ((q' * x') + (p' * y'))) + (-(q' * ((p' * x') + (-(q' * y'))))))
        (((q' * q') + (p' * p')) * y') = true from by decide +kernel)

theorem gram_resolvent_first (x t q p y : K) :
        ((x + (t * ((q * x) + (p * y)))) + (-(t * ((q * (x + (t * ((q * x) + (p * y))))) + (p * (y + (t * ((p * x) + (-(q * y)))))))))) =
        ((𝟙 + (-((t * t) * ((q * q) + (p * p))))) * x) := by
    let x' := PE.var oz
    let t' := PE.var (sn oz)
    let q' := PE.var (sn (sn oz))
    let p' := PE.var (sn (sn (sn oz)))
    let y' := PE.var (sn (sn (sn (sn oz))))
    exact polyCheck_sound (lookup [x, t, q, p, y]) (show polyCheck
        ((x' + (t' * ((q' * x') + (p' * y')))) + (-(t' * ((q' * (x' + (t' * ((q' * x') + (p' * y'))))) + (p' * (y' + (t' * ((p' * x') + (-(q' * y'))))))))))
        ((PE.one + (-((t' * t') * ((q' * q') + (p' * p'))))) * x') = true from by decide +kernel)

theorem gram_resolvent_second (y t p x q : K) :
        ((y + (t * ((p * x) + (-(q * y))))) + (-(t * ((p * (x + (t * ((q * x) + (p * y))))) + (-(q * (y + (t * ((p * x) + (-(q * y))))))))))) =
        ((𝟙 + (-((t * t) * ((q * q) + (p * p))))) * y) := by
    let y' := PE.var oz
    let t' := PE.var (sn oz)
    let p' := PE.var (sn (sn oz))
    let x' := PE.var (sn (sn (sn oz)))
    let q' := PE.var (sn (sn (sn (sn oz))))
    exact polyCheck_sound (lookup [y, t, p, x, q]) (show polyCheck
        ((y' + (t' * ((p' * x') + (-(q' * y'))))) + (-(t' * ((p' * (x' + (t' * ((q' * x') + (p' * y'))))) + (-(q' * (y' + (t' * ((p' * x') + (-(q' * y')))))))))))
        ((PE.one + (-((t' * t') * ((q' * q') + (p' * p'))))) * y') = true from by decide +kernel)

theorem weighted_squares (u v t : K) :
        ((𝟙 + 𝟙) * (((u * u) + (v * v)) + ((((𝟙 + 𝟙) * t) * u) * v))) =
        ((((𝟙 + t) * (u + v)) * (u + v)) + (((𝟙 + (-t)) * (u + (-v))) * (u + (-v)))) := by
    let u' := PE.var oz
    let v' := PE.var (sn oz)
    let t' := PE.var (sn (sn oz))
    exact polyCheck_sound (lookup [u, v, t]) (show polyCheck
        ((PE.one + PE.one) * (((u' * u') + (v' * v')) + ((((PE.one + PE.one) * t') * u') * v')))
        ((((PE.one + t') * (u' + v')) * (u' + v')) + (((PE.one + (-t')) * (u' + (-v'))) * (u' + (-v')))) = true from by decide +kernel)

theorem support_remainder (u x t y v : K) :
        (((((u + (-x)) + (t * y)) * ((u + (-x)) + (t * y))) + (((v + (-y)) + (t * x)) * ((v + (-y)) + (t * x)))) + ((((𝟙 + 𝟙) * t) * ((u + (-x)) + (t * y))) * ((v + (-y)) + (t * x)))) =
        (((((u * u) + (v * v)) + ((((𝟙 + 𝟙) * t) * u) * v)) + (-(((𝟙 + 𝟙) * (𝟙 + (-(t * t)))) * ((u * x) + (v * y))))) + ((𝟙 + (-(t * t))) * (((x * x) + (y * y)) + (-((((𝟙 + 𝟙) * t) * x) * y))))) := by
    let u' := PE.var oz
    let x' := PE.var (sn oz)
    let t' := PE.var (sn (sn oz))
    let y' := PE.var (sn (sn (sn oz)))
    let v' := PE.var (sn (sn (sn (sn oz))))
    exact polyCheck_sound (lookup [u, x, t, y, v]) (show polyCheck
        (((((u' + (-x')) + (t' * y')) * ((u' + (-x')) + (t' * y'))) + (((v' + (-y')) + (t' * x')) * ((v' + (-y')) + (t' * x')))) + ((((PE.one + PE.one) * t') * ((u' + (-x')) + (t' * y'))) * ((v' + (-y')) + (t' * x'))))
        (((((u' * u') + (v' * v')) + ((((PE.one + PE.one) * t') * u') * v')) + (-(((PE.one + PE.one) * (PE.one + (-(t' * t')))) * ((u' * x') + (v' * y'))))) + ((PE.one + (-(t' * t'))) * (((x' * x') + (y' * y')) + (-((((PE.one + PE.one) * t') * x') * y'))))) = true from by decide +kernel)

theorem prepared_pulse (b x t z y : K) :
        ((b * (x + (-(t * z)))) + ((t * b) * (z + (-y)))) =
        (b * (x + (-(t * y)))) := by
    let b' := PE.var oz
    let x' := PE.var (sn oz)
    let t' := PE.var (sn (sn oz))
    let z' := PE.var (sn (sn (sn oz)))
    let y' := PE.var (sn (sn (sn (sn oz))))
    exact polyCheck_sound (lookup [b, x, t, z, y]) (show polyCheck
        ((b' * (x' + (-(t' * z')))) + ((t' * b') * (z' + (-y'))))
        (b' * (x' + (-(t' * y')))) = true from by decide +kernel)

theorem prepared_bank (a x t z b y : K) :
        (((a * a) * (x + (-(t * z)))) + (-(((b * b) * t) * (z + (-y))))) =
        (((a * a) * x) + (-(t * ((((a * a) + (b * b)) * z) + (-((b * b) * y)))))) := by
    let a' := PE.var oz
    let x' := PE.var (sn oz)
    let t' := PE.var (sn (sn oz))
    let z' := PE.var (sn (sn (sn oz)))
    let b' := PE.var (sn (sn (sn (sn oz))))
    let y' := PE.var (sn (sn (sn (sn (sn oz)))))
    exact polyCheck_sound (lookup [a, x, t, z, b, y]) (show polyCheck
        (((a' * a') * (x' + (-(t' * z')))) + (-(((b' * b') * t') * (z' + (-y')))))
        (((a' * a') * x') + (-(t' * ((((a' * a') + (b' * b')) * z') + (-((b' * b') * y')))))) = true from by decide +kernel)

theorem future_score (x t y : K) :
        (((𝟙 + 𝟙) * (x + (-(t * y)))) * (y + (-(t * x)))) =
        (((((𝟙 + (t * t)) * (𝟙 + 𝟙)) * x) * y) + (-(((𝟙 + 𝟙) * t) * ((x * x) + (y * y))))) := by
    let x' := PE.var oz
    let t' := PE.var (sn oz)
    let y' := PE.var (sn (sn oz))
    exact polyCheck_sound (lookup [x, t, y]) (show polyCheck
        (((PE.one + PE.one) * (x' + (-(t' * y')))) * (y' + (-(t' * x'))))
        (((((PE.one + (t' * t')) * (PE.one + PE.one)) * x') * y') + (-(((PE.one + PE.one) * t') * ((x' * x') + (y' * y'))))) = true from by decide +kernel)

theorem future_cost (t e g d : K) :
        ((((𝟙 + (t * t)) * e) + (-(((𝟙 + 𝟙) * t) * g))) + (-((e + (-(((𝟙 + 𝟙) * t) * g))) + (((t * t) * d) * e)))) =
        (((t * t) * (𝟙 + (-d))) * e) := by
    let t' := PE.var oz
    let e' := PE.var (sn oz)
    let g' := PE.var (sn (sn oz))
    let d' := PE.var (sn (sn (sn oz)))
    exact polyCheck_sound (lookup [t, e, g, d]) (show polyCheck
        ((((PE.one + (t' * t')) * e') + (-(((PE.one + PE.one) * t') * g'))) + (-((e' + (-(((PE.one + PE.one) * t') * g'))) + (((t' * t') * d') * e'))))
        (((t' * t') * (PE.one + (-d'))) * e') = true from by decide +kernel)

theorem adjacent_margin (t b : K) :
        (((𝟙 + (-(t * t))) * ((𝟙 + (𝟙 + (𝟙 + (𝟙 + 𝟙)))) + ((𝟙 + 𝟙) * t))) + (-(((𝟙 + (𝟙 + (𝟙 + (𝟙 + 𝟙)))) + (-((((𝟙 + 𝟙) * (𝟙 + 𝟙)) * t) * t))) * (𝟙 + b)))) =
        (((((𝟙 + 𝟙) * t) + (-(t * t))) + (-((((𝟙 + 𝟙) * t) * t) * t))) + (-(((𝟙 + (𝟙 + (𝟙 + (𝟙 + 𝟙)))) + (-((((𝟙 + 𝟙) * (𝟙 + 𝟙)) * t) * t))) * b))) := by
    let t' := PE.var oz
    let b' := PE.var (sn oz)
    exact polyCheck_sound (lookup [t, b]) (show polyCheck
        (((PE.one + (-(t' * t'))) * ((PE.one + (PE.one + (PE.one + (PE.one + PE.one)))) + ((PE.one + PE.one) * t'))) + (-(((PE.one + (PE.one + (PE.one + (PE.one + PE.one)))) + (-((((PE.one + PE.one) * (PE.one + PE.one)) * t') * t'))) * (PE.one + b'))))
        (((((PE.one + PE.one) * t') + (-(t' * t'))) + (-((((PE.one + PE.one) * t') * t') * t'))) + (-(((PE.one + (PE.one + (PE.one + (PE.one + PE.one)))) + (-((((PE.one + PE.one) * (PE.one + PE.one)) * t') * t'))) * b'))) = true from by decide +kernel)

theorem sharp_margin (t e g d b : K) :
        (((𝟙 + (-(t * t))) * (e + (t * g))) + (-((𝟙 + (-((t * t) * d))) * (e + b)))) =
        ((((t * g) + (-(((t * t) * (𝟙 + (-d))) * e))) + (-(((t * t) * t) * g))) + (-(b * (𝟙 + (-((t * t) * d)))))) := by
    let t' := PE.var oz
    let e' := PE.var (sn oz)
    let g' := PE.var (sn (sn oz))
    let d' := PE.var (sn (sn (sn oz)))
    let b' := PE.var (sn (sn (sn (sn oz))))
    exact polyCheck_sound (lookup [t, e, g, d, b]) (show polyCheck
        (((PE.one + (-(t' * t'))) * (e' + (t' * g'))) + (-((PE.one + (-((t' * t') * d'))) * (e' + b'))))
        ((((t' * g') + (-(((t' * t') * (PE.one + (-d'))) * e'))) + (-(((t' * t') * t') * g'))) + (-(b' * (PE.one + (-((t' * t') * d')))))) = true from by decide +kernel)

theorem chord_cost (a x y : K) :
        (((a + (-x)) * (a + (-x))) + (y * y)) =
        ((((𝟙 + (-a)) * (𝟙 + (-a))) + (a * (((𝟙 + (-x)) * (𝟙 + (-x))) + (y * y)))) + ((𝟙 + (-a)) * (((x * x) + (y * y)) + (-𝟙)))) := by
    let a' := PE.var oz
    let x' := PE.var (sn oz)
    let y' := PE.var (sn (sn oz))
    exact polyCheck_sound (lookup [a, x, y]) (show polyCheck
        (((a' + (-x')) * (a' + (-x'))) + (y' * y'))
        ((((PE.one + (-a')) * (PE.one + (-a'))) + (a' * (((PE.one + (-x')) * (PE.one + (-x'))) + (y' * y')))) + ((PE.one + (-a')) * (((x' * x') + (y' * y')) + (-PE.one)))) = true from by decide +kernel)

theorem marked_release (e j : K) :
        ((e + j) * (e + (-j))) =
        ((e * e) + (-(j * j))) := by
    let e' := PE.var oz
    let j' := PE.var (sn oz)
    exact polyCheck_sound (lookup [e, j]) (show polyCheck
        ((e' + j') * (e' + (-j')))
        ((e' * e') + (-(j' * j'))) = true from by decide +kernel)

end CNNA.TerminalSupport
