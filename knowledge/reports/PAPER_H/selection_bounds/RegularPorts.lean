import LocalStar.PolyIdentity

open CSR CRing LocalStar PolyId
namespace CNNA.RegularPorts

variable {K : Type} [CRing K]
local notation "oz" => TreeN.zero
local notation "sn" => TreeN.succ
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem two_roots (x p q y : K) :
        ((x + (-p)) * (x + (-q))) =
        ((x * (((x + y) + (-p)) + (-q))) + (-((x * y) + (-(p * q))))) := by
    let x' := PE.var oz
    let p' := PE.var (sn oz)
    let q' := PE.var (sn (sn oz))
    let y' := PE.var (sn (sn (sn oz)))
    exact polyCheck_sound (lookup [x, p, q, y]) (show polyCheck
        ((x' + (-p')) * (x' + (-q')))
        ((x' * (((x' + y') + (-p')) + (-q'))) + (-((x' * y') + (-(p' * q'))))) = true from by decide +kernel)

theorem product_sum (x y : K) :
        ((x * y) + (-((𝟙 + (-x)) * (𝟙 + (-y))))) =
        ((x + y) + (-𝟙)) := by
    let x' := PE.var oz
    let y' := PE.var (sn oz)
    exact polyCheck_sound (lookup [x, y]) (show polyCheck
        ((x' * y') + (-((PE.one + (-x')) * (PE.one + (-y')))))
        ((x' + y') + (-PE.one)) = true from by decide +kernel)

theorem sharp_switch (p t q : K) :
        (((p + (t * (q + (-p)))) * (q + (t * (p + (-q))))) + (-(p * q))) =
        (((t * (𝟙 + (-t))) * (p + (-q))) * (p + (-q))) := by
    let p' := PE.var oz
    let t' := PE.var (sn oz)
    let q' := PE.var (sn (sn oz))
    exact polyCheck_sound (lookup [p, t, q]) (show polyCheck
        (((p' + (t' * (q' + (-p')))) * (q' + (t' * (p' + (-q'))))) + (-(p' * q')))
        (((t' * (PE.one + (-t'))) * (p' + (-q'))) * (p' + (-q'))) = true from by decide +kernel)

theorem midpoint_loss (p q : K) :
        (((p + q) * (p + q)) + (-((((𝟙 + 𝟙) * (𝟙 + 𝟙)) * p) * q))) =
        ((p + (-q)) * (p + (-q))) := by
    let p' := PE.var oz
    let q' := PE.var (sn oz)
    exact polyCheck_sound (lookup [p, q]) (show polyCheck
        (((p' + q') * (p' + q')) + (-((((PE.one + PE.one) * (PE.one + PE.one)) * p') * q')))
        ((p' + (-q')) * (p' + (-q'))) = true from by decide +kernel)

theorem cayley_norm (k b : K) :
        (((𝟙 + (-((k * k) * b))) * (𝟙 + (-((k * k) * b)))) + ((b * ((𝟙 + 𝟙) * k)) * ((𝟙 + 𝟙) * k))) =
        ((𝟙 + ((k * k) * b)) * (𝟙 + ((k * k) * b))) := by
    let k' := PE.var oz
    let b' := PE.var (sn oz)
    exact polyCheck_sound (lookup [k, b]) (show polyCheck
        (((PE.one + (-((k' * k') * b'))) * (PE.one + (-((k' * k') * b')))) + ((b' * ((PE.one + PE.one) * k')) * ((PE.one + PE.one) * k')))
        ((PE.one + ((k' * k') * b')) * (PE.one + ((k' * k') * b'))) = true from by decide +kernel)

theorem cayley_energy_right (c s w u v : K) :
        (((((c + (-(s * w))) * (c + (-(s * w)))) * u) + (((((𝟙 + 𝟙) * (c + (-(s * w)))) * s) * u) * w)) + ((((s * s) * u) * u) * v)) =
        (u * ((c * c) + ((s * s) * ((u * v) + (-(w * w)))))) := by
    let c' := PE.var oz
    let s' := PE.var (sn oz)
    let w' := PE.var (sn (sn oz))
    let u' := PE.var (sn (sn (sn oz)))
    let v' := PE.var (sn (sn (sn (sn oz))))
    exact polyCheck_sound (lookup [c, s, w, u, v]) (show polyCheck
        (((((c' + (-(s' * w'))) * (c' + (-(s' * w')))) * u') + (((((PE.one + PE.one) * (c' + (-(s' * w')))) * s') * u') * w')) + ((((s' * s') * u') * u') * v'))
        (u' * ((c' * c') + ((s' * s') * ((u' * v') + (-(w' * w')))))) = true from by decide +kernel)

theorem cayley_energy_left (c s w v u : K) :
        (((((c + (s * w)) * (c + (s * w))) * v) + (-(((((𝟙 + 𝟙) * (c + (s * w))) * s) * v) * w))) + ((((s * s) * v) * v) * u)) =
        (v * ((c * c) + ((s * s) * ((u * v) + (-(w * w)))))) := by
    let c' := PE.var oz
    let s' := PE.var (sn oz)
    let w' := PE.var (sn (sn oz))
    let v' := PE.var (sn (sn (sn oz)))
    let u' := PE.var (sn (sn (sn (sn oz))))
    exact polyCheck_sound (lookup [c, s, w, v, u]) (show polyCheck
        (((((c' + (s' * w')) * (c' + (s' * w'))) * v') + (-(((((PE.one + PE.one) * (c' + (s' * w'))) * s') * v') * w'))) + ((((s' * s') * v') * v') * u'))
        (v' * ((c' * c') + ((s' * s') * ((u' * v') + (-(w' * w')))))) = true from by decide +kernel)

theorem skew_invariant (c s w v u : K) :
        ((((((c + (-(s * w))) * (c + (s * w))) * w) + (-((((c + (-(s * w))) * s) * v) * u))) + (((s * u) * (c + (s * w))) * v)) + (-((((s * s) * u) * v) * w))) =
        (w * ((c * c) + ((s * s) * ((u * v) + (-(w * w)))))) := by
    let c' := PE.var oz
    let s' := PE.var (sn oz)
    let w' := PE.var (sn (sn oz))
    let v' := PE.var (sn (sn (sn oz)))
    let u' := PE.var (sn (sn (sn (sn oz))))
    exact polyCheck_sound (lookup [c, s, w, v, u]) (show polyCheck
        ((((((c' + (-(s' * w'))) * (c' + (s' * w'))) * w') + (-((((c' + (-(s' * w'))) * s') * v') * u'))) + (((s' * u') * (c' + (s' * w'))) * v')) + (-((((s' * s') * u') * v') * w')))
        (w' * ((c' * c') + ((s' * s') * ((u' * v') + (-(w' * w')))))) = true from by decide +kernel)

theorem signed_marker (c s w x u h y v z : K) :
        (((((c + (-(s * w))) * x) + (-((s * u) * h))) * (((c + (s * w)) * y) + (-((s * v) * z)))) + ((((c + (-(s * w))) * z) + ((s * u) * y)) * (((c + (s * w)) * h) + ((s * v) * x)))) =
        (((x * y) + (z * h)) * ((c * c) + ((s * s) * ((u * v) + (-(w * w)))))) := by
    let c' := PE.var oz
    let s' := PE.var (sn oz)
    let w' := PE.var (sn (sn oz))
    let x' := PE.var (sn (sn (sn oz)))
    let u' := PE.var (sn (sn (sn (sn oz))))
    let h' := PE.var (sn (sn (sn (sn (sn oz)))))
    let y' := PE.var (sn (sn (sn (sn (sn (sn oz))))))
    let v' := PE.var (sn (sn (sn (sn (sn (sn (sn oz)))))))
    let z' := PE.var (sn (sn (sn (sn (sn (sn (sn (sn oz))))))))
    exact polyCheck_sound (lookup [c, s, w, x, u, h, y, v, z]) (show polyCheck
        (((((c' + (-(s' * w'))) * x') + (-((s' * u') * h'))) * (((c' + (s' * w')) * y') + (-((s' * v') * z')))) + ((((c' + (-(s' * w'))) * z') + ((s' * u') * y')) * (((c' + (s' * w')) * h') + ((s' * v') * x'))))
        (((x' * y') + (z' * h')) * ((c' * c') + ((s' * s') * ((u' * v') + (-(w' * w')))))) = true from by decide +kernel)

theorem direction_inverse (c s w x u y v : K) :
        (((c + (s * w)) * (((c + (-(s * w))) * x) + ((s * u) * y))) + (-((s * u) * (((c + (s * w)) * y) + (-((s * v) * x)))))) =
        (((c * c) + ((s * s) * ((u * v) + (-(w * w))))) * x) := by
    let c' := PE.var oz
    let s' := PE.var (sn oz)
    let w' := PE.var (sn (sn oz))
    let x' := PE.var (sn (sn (sn oz)))
    let u' := PE.var (sn (sn (sn (sn oz))))
    let y' := PE.var (sn (sn (sn (sn (sn oz)))))
    let v' := PE.var (sn (sn (sn (sn (sn (sn oz))))))
    exact polyCheck_sound (lookup [c, s, w, x, u, y, v]) (show polyCheck
        (((c' + (s' * w')) * (((c' + (-(s' * w'))) * x') + ((s' * u') * y'))) + (-((s' * u') * (((c' + (s' * w')) * y') + (-((s' * v') * x'))))))
        (((c' * c') + ((s' * s') * ((u' * v') + (-(w' * w'))))) * x') = true from by decide +kernel)

theorem signed_defect (x y a b : K) :
        ((((x * x) + (y * y)) * ((a * a) + (b * b))) + (-(((x * a) + (y * b)) * ((x * a) + (y * b))))) =
        (((x * b) + (-(y * a))) * ((x * b) + (-(y * a)))) := by
    let x' := PE.var oz
    let y' := PE.var (sn oz)
    let a' := PE.var (sn (sn oz))
    let b' := PE.var (sn (sn (sn oz)))
    exact polyCheck_sound (lookup [x, y, a, b]) (show polyCheck
        ((((x' * x') + (y' * y')) * ((a' * a') + (b' * b'))) + (-(((x' * a') + (y' * b')) * ((x' * a') + (y' * b')))))
        (((x' * b') + (-(y' * a'))) * ((x' * b') + (-(y' * a')))) = true from by decide +kernel)

theorem clock_deficit (e t k j : K) :
        ((((e + (t * k)) * (e + (t * k))) + (-(((t * t) * j) * j))) + (-(e * e))) =
        ((((((𝟙 + 𝟙) * e) * k) * t) * (𝟙 + (-t))) + ((t * t) * (((k * k) + (((𝟙 + 𝟙) * e) * k)) + (-(j * j))))) := by
    let e' := PE.var oz
    let t' := PE.var (sn oz)
    let k' := PE.var (sn (sn oz))
    let j' := PE.var (sn (sn (sn oz)))
    exact polyCheck_sound (lookup [e, t, k, j]) (show polyCheck
        ((((e' + (t' * k')) * (e' + (t' * k'))) + (-(((t' * t') * j') * j'))) + (-(e' * e')))
        ((((((PE.one + PE.one) * e') * k') * t') * (PE.one + (-t'))) + ((t' * t') * (((k' * k') + (((PE.one + PE.one) * e') * k')) + (-(j' * j'))))) = true from by decide +kernel)

theorem recoil_work (u v : K) :
        (((u + v) * (u + v)) + (-((u + (-v)) * (u + (-v))))) =
        ((((𝟙 + 𝟙) * (𝟙 + 𝟙)) * u) * v) := by
    let u' := PE.var oz
    let v' := PE.var (sn oz)
    exact polyCheck_sound (lookup [u, v]) (show polyCheck
        (((u' + v') * (u' + v')) + (-((u' + (-v')) * (u' + (-v')))))
        ((((PE.one + PE.one) * (PE.one + PE.one)) * u') * v') = true from by decide +kernel)

theorem contact_chord (k l : K) :
        (((((𝟙 + (-(k * k))) * (𝟙 + (l * l))) + (-((𝟙 + (-(l * l))) * (𝟙 + (k * k))))) * (((𝟙 + (-(k * k))) * (𝟙 + (l * l))) + (-((𝟙 + (-(l * l))) * (𝟙 + (k * k)))))) + (((((𝟙 + 𝟙) * k) * (𝟙 + (l * l))) + (-(((𝟙 + 𝟙) * l) * (𝟙 + (k * k))))) * ((((𝟙 + 𝟙) * k) * (𝟙 + (l * l))) + (-(((𝟙 + 𝟙) * l) * (𝟙 + (k * k))))))) =
        ((((((𝟙 + 𝟙) * (𝟙 + 𝟙)) * (k + (-l))) * (k + (-l))) * (𝟙 + (k * k))) * (𝟙 + (l * l))) := by
    let k' := PE.var oz
    let l' := PE.var (sn oz)
    exact polyCheck_sound (lookup [k, l]) (show polyCheck
        (((((PE.one + (-(k' * k'))) * (PE.one + (l' * l'))) + (-((PE.one + (-(l' * l'))) * (PE.one + (k' * k'))))) * (((PE.one + (-(k' * k'))) * (PE.one + (l' * l'))) + (-((PE.one + (-(l' * l'))) * (PE.one + (k' * k')))))) + (((((PE.one + PE.one) * k') * (PE.one + (l' * l'))) + (-(((PE.one + PE.one) * l') * (PE.one + (k' * k'))))) * ((((PE.one + PE.one) * k') * (PE.one + (l' * l'))) + (-(((PE.one + PE.one) * l') * (PE.one + (k' * k')))))))
        ((((((PE.one + PE.one) * (PE.one + PE.one)) * (k' + (-l'))) * (k' + (-l'))) * (PE.one + (k' * k'))) * (PE.one + (l' * l'))) = true from by decide +kernel)

end CNNA.RegularPorts
