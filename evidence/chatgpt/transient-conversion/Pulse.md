# A transient response at a shared contact

How much of a detection event can transport alone explain? We ask whether an incoming packet can briefly populate a local mode, leave an outgoing signal and free the mode for reuse. A separate question is whether only one detector responds.

## A choice of coupling

We work in the real energy completion on Ω. Two disjoint regions A and B lie inside the laboratory. A third region C lies outside. Each has an orthonormal sequence of incoming and outgoing modes. Write the last incoming position as −1 and the first outgoing position as 0. At A and B we observe position 0 as the internal excitation and position 1 as the signal. These assignments specify what is read. They supply no threshold or rule for choosing a detector.

Let v be the sum of the unit modes at A0, B0 and C(−1). One step reflects the state w to

$$
w-2v\frac{\langle v,w\rangle}{\langle v,v\rangle}
$$

and advances each of the three bilateral shifts by one position. Orthogonality gives a squared norm of three for v. The resulting coefficient 2/3 follows from this choice of normal. Geometry alone has not fixed the normal. The shared reflection couples spatially distinct modes in one update. No propagation speed or microscopic locality follows. The same operator acts at every step and preserves the inner product on the whole completion.

## Passage of a packet

Prepare real amplitudes x, y and u at A(−1), B(−1) and C(−2), with no other component. The offsets arrange simultaneous arrival at the contact. No external clock switches the coupling. Initially the observed modes are empty. After one step the internal readings are x and y, and the exterior contribution has reached C(−1). Write

$$
k=2(x+y+u)/3,\qquad (a,b,c)=(x-k,y-k,u-k).
$$

After two steps the entire state has amplitudes a, b and c at A1, B1 and C0. After another n steps these same amplitudes occupy A(n+1), B(n+1) and Cn. Thus both internal readings vanish from step two onward. The two signal readings vanish from step three onward. The outgoing packet still carries the full squared norm

$$
a^2+b^2+c^2=x^2+y^2+u^2.
$$

This is recovery of specified coordinates for an isolated packet. Other modes in the same regions still carry energy. The construction provides neither thermal equilibrium nor a permanent memory. Steps have no assigned duration.

## When does only one signal appear?

A vanishes precisely when x = 2(y+u). Exchanging A and B gives the other condition. With a quiet exterior and equal nonzero incident energies, real amplitudes obey either y = x or y = −x. The respective signal pairs are (−x/3, −x/3) and (x, −x). Both channels carry energy in each case.

| Incident amplitudes (x,y,u) | Outgoing amplitudes (a,b,c) |
| --- | --- |
| (3,0,0) | (1,−2,−2) |
| (2,1,0) | (0,−1,−2) |
| (2,−2,3) | (0,−4,1) |
| (2,−2,−3) | (4,0,−1) |
| (0,0,3) | (−2,−2,1) |

The first row exhibits a signal in B even though its internal mode was empty. This is cross talk through the shared contact. B carries four times the signal energy of A in this example. In the third and fourth rows reversing the exterior sign changes which signal survives at fixed input energies. That sign was prepared. Cancellation requires simultaneous arrival. Delaying the exterior input by one step leaves the first signal pair unchanged from the case with a quiet exterior. A nonzero delayed exterior input then generates a second pair at a distinct age. The final row shows that the exterior input itself drives both signals.

A nonzero outgoing amplitude is a field reading. Identifying such a reading with a discrete electrical pulse would require an additional physical argument. In particular, this construction has no distinct electronic degrees of freedom, gain supply, quantized absorption or dissipation law. The local stages here are positions on a shift. A stronger model would distinguish an optical input from a material excitation and test whether the latter releases energy from a locally prepared detector. The single-arm and exterior-only controls would then test whether the other detector can respond without its own absorption.
