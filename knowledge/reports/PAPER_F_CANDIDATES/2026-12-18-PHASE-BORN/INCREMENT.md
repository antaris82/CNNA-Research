### Testing whether an interaction has actually stopped

`NativePhaseIncrementDraft.lean` compares the response to a signed probe with and without a background state. Take $z$ to be the state already present and $x$ a probe on the same Haar carrier. Take $T$ to include all subsequent fixed operations up to and including a vector readout. For any additive $T$, the counterfactual change of the vector is

$$
T(z+x)-T(z)=T(x).
$$

Thus any representation $T(z+x)=T(z)+C_z(x)$ valid for all $z,x$ necessarily has the same $C_z(x)$ for every background (`clock_transfer_unique`). This statement requires no normalization, invertibility or orthogonality. It applies to probes added to the existing state with no subsequent renormalization. It does not cover a control encoded in a joint tensor state or a change of the word in response to the state.

The quadratic observable behaves differently. With $E(y)=\langle y,y\rangle$ set $G_\pm=E(T(z\pm x))-E(Tz)$. The exact expansion and the native parallelogram law give

$$
G_\pm=E(Tx)\pm2\langle Tz,Tx\rangle,\qquad
G_++G_-=2E(Tx).
$$

These signed differences need not be positive. If one falls strictly below the isolated probe energy, the opposite one lies strictly above it. Interference can therefore cancel the total response to a particular preparation. It cannot attenuate both signs of the incremental energy for that same background, readout and fixed evolution.

The native instances include arbitrary powers of the CL‑107 word and CL‑104 outlet with a final cut. For the actual CL‑107 contrast, the signed two-channel read of the vector difference is exactly the rotated probe read (`cl107_read_increment`). For CL‑104, adding any already separated outlet tail to a probe leaves its future bank projection unchanged (`cl104_tail_unchanged_response`). Conversely a fresh unit input $v_0$ changes the very next bank vector by $-\beta u\ne0$ for **every** $z$ (`cl104_live_probe`). This includes histories whose unperturbed bank has become identically zero. The statement compares two possible continuations. It does not assume that a probe arrives in the unperturbed trajectory.

Finally `cross_word_no_gain_switch` applies to the explicit composition of $m$ sibling words followed by $n$ outlet steps on the same carrier, then any fixed cut. The numbers $m,n$ are arbitrary external comparison times. No physical law selecting this composition or these times has been inferred.
