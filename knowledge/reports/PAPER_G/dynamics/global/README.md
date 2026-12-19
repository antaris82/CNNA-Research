# Which symmetries select the exterior state?

Paper G research draft at `8932a488320890b89753a7478fa28312c078131e`. Independent review and integration remain open.

Fix a pin $p$. Work on the actual unital real response algebra $A_p$ modulo equality of action on the named energy completion $H_p$. Scalars are $K=\mathrm{TreeR}\,\mathrm{QStar}$. A state here is a normalized $K$-linear map $f$ satisfying $f(x^*)=f(x)$ and $0\le f(x^*x)$ for all $x$. Star symmetry is explicit because we work over real scalars.

## Counterexample to uniqueness

Write $W$ for the exterior character `gEscape`. The second character $V$ (`gSpine`) assigns one to every spine-rooted sector and zero to all side-rooted sectors, at every arity. Both assign one to the unit.

Why does this assignment descend to the quotient? Put $J_t=(\mathrm{spine}(t),0)$, using the binary cut. For each fixed finite expression $x$ there is a threshold such that for every later $t$ and every $u$ fixed by $P_{J_t}$, the expression acts on $u$ as $V(x)u$. A sufficiently late binary cut lies under a given spine anchor by selected reachability. It misses all edges of a given side anchor by the base of its source. Take a common threshold at each sum or product. This makes the screening mechanism of `Phase3_0172.GenesisFixedReadout` explicit in terms of the scalar, with a threshold in spine height. A named unit vector in the later cut then witnesses equality of scalars for equal operators (`g_spine_eventual`, `g_spine_respects_eval`).

Both characters are positive and unchanged by rebasing and by $x\mapsto t^*xt$ for every $t\in A_p$ with $t^*t=1$. They agree on the unit and differ on every spine projection. For $r\in K$ with $0\le r\le1$, the states

$$f_r=rV+(1-r)W$$

are tracial and invariant under all these inner isometries. Evaluation on a binary spine projection recovers $r$ (`g_state_mix`, `g_state_mix_injective`). This gives a family of distinct states without classifying the full state space.

No $f_r$ has a global vector representative on $H_p$. Indeed a constant vector expectation on the nested binary spine projections forces all projected vectors to be equal by the squared norm of their difference. Every fixed edge is omitted by a sufficiently late cut. Self-adjointness and edge-coordinate extensionality (G593) force the common vector to vanish. Hence $r=0$, and `g_escape_no_vector` excludes this last case (`g_spine_constant_read_zero`, `g_state_mix_no_vector`).

## A sufficient spatial condition

For any state in the stated sense, $f(P_c)+f(P_d)\le f(P_a)$ whenever $c,d$ are edge-disjoint subanchors of $a$. Expand the positive square of $P_a-P_c-P_d$ using nesting and orthogonality (`g_state_split_bound`). Equality of the parent projection with the sum of child projections is unnecessary.

Let $a_0,a_1$ be the first two children of $a$ with unchanged arity. The following conditions are equivalent for such a state.

1. $f=W$.
2. At every fixed arity, sector expectations are independent of the root (`g_state_root_homogeneous`).
3. For every anchor there is a dominating anchor $a$ satisfying $2f(P_a)\le f(P_{a_0})+f(P_{a_1})$ (`g_state_cofinal_selection`).

The inequality and split bound force $f(P_a)=0$ at the selected anchors. To propagate that zero, use the symmetric form $B(x,y)=f(x^*y)$. If $B(x,x)=0$, put $r=B(x,y)$ and $b=B(y,y)$. Positivity on $-(b+1)x+ry$ gives $0\le -(b+1)r^2-r^2$, hence $r=0$ without division (`g_state_null_left`). Nesting now kills every subanchor expectation. Induction on expressions then gives $f(xy)=W(x)f(y)$. Set $y=1$.

Root independence is an additional spatial assumption. The example $V$ shows why inner invariance alone cannot justify it. Neither this condition nor a choice of physical vacuum, dynamics, positive generator, complex completion or spacetime symmetry is derived here.

## Replay

In a temporary directory with the built native project modules on `LEAN_PATH`, copy the existing `knowledge/reports/PAPER_G/state/EscapeCharacterDraft.lean` and this draft to the same directory. With Lean 4.35.0 run

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -o EscapeCharacterDraft.olean EscapeCharacterDraft.lean
lean -j1 -o GStateSelectionDraft.olean GStateSelectionDraft.lean
```

The two isolated builds succeeded without warnings. The 1,032 reachable native project sources matched the cache checkout at `b17b9d542c35fbc89c035da53dc1caa162f574a0` byte for byte. All corresponding compiled objects were present. Existing dependencies were reused. The 39 public declaration reports from `#print axioms` use at most `propext` and `Quot.sound`. The [joint replay](../joint/README.md) binds the sources and the axiom census.
