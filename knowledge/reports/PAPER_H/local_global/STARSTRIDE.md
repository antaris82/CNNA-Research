# Sampling the finite star at any positive stride

[StarStrideDraft.lean](StarStrideDraft.lean) imports [StarCompressionDraft.lean](StarCompressionDraft.lean) and [VisibleStrideDraft.lean](VisibleStrideDraft.lean). The four public theorems below belong to `LocalStar.Rootless.StarStride`. Symbols for the finite star follow [STAR.md](STAR.md). Here $W=R_D R_E$ denotes a single ordered pair of reflections. In particular, two applications of $W$ give the squared word in that note.

## The recurrence is an identity of actual readings

Take a visible contrast $v$, $\mu=(m-q)/(q(m-1))$ for actual arities $q<m$, and $d=\mu v-Ev$. Write $y_j(x)=\langle v,W^j x\rangle$. Since $Dv=v$, this is also a reading of $DW^j x$. The theorem `recurrence` proves

$$
y_{j+2}(x)=u y_{j+1}(x)-y_j(x),\qquad u=2(2\mu-1).
$$

It applies to every initial vector $x$ on the named Ω energy completion. The one-step identity comes from `StarCompression.turn_visible`, `turn_detail`, `star_detail`, self-adjointness, and $d=\mu v-Ev$. Substituting $W^j x$ gives every later step. This argument needs no orbit assumption for $x$ and no embedding of the star in a postulated coordinate plane.

Let $C_0=1$, $C_1=u$ and $C_{n+2}=u C_{n+1}-C_n$, as implemented by `LocalStar.Rootless.VisibleStride.coeff`. The two inputs $d$ and $0$ have identical initial parent projection. Theorems `visible_response` and `zero_response` give

$$
y_{n+1}(d)=-2 C_n\langle d,d\rangle,\qquad y_{n+1}(0)=0.
$$

At stride two this recovers $4(1-2\mu)\langle d,d\rangle$. The recursion transports the actual hidden-input response and does not assume the size of the first signal.

## Scope of the obstruction

For each $n$ such that $C_n\ne0$, `obstruction` proves

$$
\neg\exists L\colon H\to H,\quad \forall x\in H,\quad DW^{n+1}x=L(Dx).
$$

It uses `StarCompression.witness` and `detail_nonzero` to obtain a nonzero signal. The nonvanishing coefficient is an explicit hypothesis here. A zero coefficient alone would only make this test fail to distinguish the two inputs. The result concerns one current parent reading for unrestricted preparations. The scalar recurrence already gives a closed update for two consecutive readings of the chosen contrast at unit stride.

The isolated module compiled with Lean using one thread and passed module replay with `leanchecker --verbose StarStrideDraft`. All four public theorems depend only on `propext` and `Quot.sound` in the axiom audit. The scalar identity uses a kernel-checked polynomial certificate.
