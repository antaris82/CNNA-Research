# Repeated histories on the global response algebra

Paper G research draft at `8932a488320890b89753a7478fa28312c078131e`. Independent review and integration remain open.

Fix a pin $p$ and a finite list $w$ of ordered anchor pairs. Use the actual G716 and G717 history element $U_w$ and its Heisenberg action $T_w(x)=U_w^*xU_w$ on the real algebra $A_p$. All equalities are in the quotient by equality of action on the named energy completion.

* **Reversibility.** G716 gives $U_w^*U_w=1$. The G563 reflection involution and G716 evaluation give $R_a^2=1$ in the quotient. Cancelling reflections in the opposite order yields $U_wU_w^*=1$. The inverse history reverses the list and swaps each ordered pair. Its element is $U_w^*$ (`g_tick_reverse`). Concatenation gives $T_{wv}=T_v\circ T_w$. The action preserves the unit, addition, scalar multiplication, multiplication and star. The reversed history is its two-sided inverse.
* **Integer action.** Choose any one history $w$ as the repeated step. For $s$ in the native `TreeZ`, form the finite history of $s^+$ forward copies followed by the inverse of $s^-$ copies. Its action $\alpha_s$ satisfies $\alpha_0=1_{\mathrm{End}}$, $\alpha_1=T_w$, $\alpha_{s+t}=\alpha_s\circ\alpha_t$ and $\alpha_s^{-1}=\alpha_{-s}$. The addition proof cancels common forward iterates via the native signed-pair identity. If every pair of $w$ lies in a region, $x$ belongs to its regional algebra exactly when $\alpha_s(x)$ does (`g_tick_time_local`).
* **Nontriviality.** For the one-pair history $[(a,b)]$, $T(P_a)=P_a$ holds exactly when neither orientation satisfies `R251Cross` (`g_tick_cross_iff`). In fact $P_a$ already commutes with $R_a$, and commutation with $R_b$ is classified in Phase3_0118. Existing noncommuting sectors supply a moving projection at each pin. This tests that specific projection. It does not characterize the action on all other observables.
* **State test.** Each $f_r=r\,gSpine+(1-r)\,gEscape$ with $0\le r\le1$ is stationary. More strongly, for all $x,y,z\in A_p$ and every signed tick, $f_r(x\,\alpha_s(y)\,z)=f_r(xyz)$ (`g_tick_time_correlations`). Each endpoint character is invariant and multiplicative. Linearity in $r$ then gives the identity even for mixtures. These tests are blind to motion of the intervening observable despite nontrivial motion in the algebra.

The choice to repeat one history supplies a discrete parameter. No preferred history, physical duration, positive generator, continuous extension or identification with the arm dynamics follows.

## Replay

Put the two prior drafts and this file in a temporary directory. Put the existing native project object directories on `LEAN_PATH`. With Lean 4.35.0 run

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -o EscapeCharacterDraft.olean EscapeCharacterDraft.lean
lean -j1 -o GStateSelectionDraft.olean GStateSelectionDraft.lean
lean -j1 -o GHistoryTimeDraft.olean GHistoryTimeDraft.lean
```

This isolated run reused the built state draft and native dependencies. The two directly imported native source files matched the cache checkout. Compilation produced no warnings. The 32 public declaration reports from `#print axioms` used at most `propext` and `Quot.sound`. The [joint replay](../joint/README.md) binds the sources and the axiom census.
