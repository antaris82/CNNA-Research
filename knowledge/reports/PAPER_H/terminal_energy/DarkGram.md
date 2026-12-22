# CL-285 · Directional Gram inverse from the quiet score

The unsealed native module DarkGram.lean imports QuietTerminal and DarkCost. Work in the original real bank coordinates z = (x,y). Write v = (p,q) for the terminal doubled-phase moment of the native rotor and r = a² for its survival fraction. Put K = 1+3r. For the ordinary real scalar product, the maps in the source have matrices

    S = [[q,p],[p,−q]],
    G = (Id+S)/2,
    N = K (Id−S).

The identity gram_form gives ⟨z,Gz⟩ = (D(z)+Im(z²v))/2, with D the squared Euclidean norm. The theorem score_limit proves for every unit bank z that this expression is precisely the terminal plus score for the quiet preparation on the named Ω carrier. This binds the direction to the original score and fixes both off-diagonal signs.

The elementary identity S² = D(v) Id and the native moment equation K D(v) = 1−r give G N = N G = 2r Id. The theorem coefficients determines Kp and Kq directly from the native moment denominator. Substituting these into the quadratic form and using the rotor unit identity gives

    ⟨z,Nz⟩ = 2r D(z) + cost(b,z).

The theorem gram_inverse constructs a positive scalar i with 2ri = 1 and proves a two-sided inverse together with the identity

    ⟨z,G⁻¹z⟩ = D(z) + i cost(b,z).

Together with the separately proved lower bound and attained feedback, the least required incoming energy for the negative axis to remain dark at all ticks is exactly ⟨z,G⁻¹z⟩−D(z). The realized state has full initial energy ⟨z,G⁻¹z⟩. The two-dimensional Gram matrix is identified by its quadratic form on unit quiet preparations. No general Hilbert-space spectral theorem, physical filtering law or intrinsic choice of input is assumed.

Lean 4.35.0 with warnings as errors and leanchecker replay passed. Three of the thirteen public statements use only Quot.sound, and ten use propext and Quot.sound. All statements are author-side evidence.
