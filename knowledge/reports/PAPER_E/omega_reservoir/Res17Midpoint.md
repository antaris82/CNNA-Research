# A three-input test for the remaining reserve

Lean module `Res17Midpoint`, namespace `CNNA.Radiative.Midpoint`. The only import is
`LiveLedger`. The comparison is made at the same time and on the same observable
in all three runs. No extra reference pulse is used.

## The actual step

Fix the site, outlet parameter and loading amplitudes r and u. Let x be
`LoadedContact.loaded p c r u`, let h = t W_d on the incoming mode with delay d,
and compare x, x+h and x−h. These are precisely the pulses of amplitudes
0, t and −t. At every step d+2+n, n ≥ 0, read the square of the remaining
amplitude on the original reserve mode L₀. Write R(v) for this weight on the
run with pulse v. Define

$$
G=\big[(\operatorname{turn}(ut)(r,0))_2\big]^2
 = r^2 \left(\frac{2ut}{1+(ut)^2}\right)^2 .
$$

Here G is the weight transferred out of the reserve at the contact.
It need not have reached the external storage by that time. The theorem
`balance` uses `Radiative.isolate`, the even first coordinate of the Cayley
rotation and norm preservation. It gives

$$
R(0)=r^2,\qquad R(-t)=R(t),\qquad R(t)+G=r^2.
$$

At ut = 1, `triplet` gives the exact triple (r², 0, 0). The common
pilot is fixed across all three runs, including the untriggered run.

## Comparator class

Let f be any additive map on the original completion into a carrier X
with an associative sum. Take any common extra load z in X and any
biadditive real form D on X with D(y,y) ≥ 0 for every y. No upper bound,
symmetry, norm, finite dimension, inverse or continuity on X is required.
Set Q(y) = D(z+f(y),z+f(y)). Theorem `parallelogram` gives

$$
Q(x+h)+Q(x-h)=2Q(x)+2D(f(h),f(h)).
$$

Thus `positive_midpoint` holds for any common loading x. Theorem `direct`
specializes to an arbitrary positive biadditive form on the original
completion. A common linear unitary followed by a fixed positive quadratic
observable is covered by choosing its evolution for f. An additional
common reservoir before linear evolution contributes its evolved vector
to z. Only the diagonal of D enters the observable.

## Robust separation

Define Q₀ = Q(x) and Q± = Q(x±h). The only approximation hypotheses in
`robust` are R(0) ≤ Q₀+ε, Q+ ≤ R(t)+ε and Q− ≤ R(−t)+ε. They follow, for
example, from absolute errors at most ε in the three predictions.
Combining the two identities gives

$$
G + D(f(h),f(h)) \le 2\varepsilon .
$$

At ut = 1 the error allowance must be at least r²/2 (`quarter_gap`).
For positive r², `exclusion` rules out an exact fit at any fixed
post-contact time. There is no assumption of uniformity in time or delay
on the comparator. The result remains valid if a different comparator
is chosen for each common time, provided it is fixed across the triple.

The test concerns a positive quadratic observation of **remaining reserve**
with an additive preparation family. It does not impose this convexity on
the difference of two readings, a conditional ratio, a nonlinear encoding,
or a different family of normalized inputs. The prepared total energies
in the quiet and triggered runs differ. In particular, three normalized
states with equal energy cannot simply be substituted for this additive
triple. This is a distinction between the proposed nonlinear contact and a
specified linear explanation, not a general obstruction to unitary
measurement models or experimental evidence of metastability.
