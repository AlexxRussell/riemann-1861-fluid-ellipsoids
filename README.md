# Global uniqueness of Riemann's S-type fluid ellipsoids

Alexander J. D. Russell · [ORCID](https://orcid.org/0009-0005-1759-4460) · [Paper and archive](https://doi.org/10.5281/zenodo.25677859)

For each pair of squared invariants $A>0$ and $B\geq 0$, the aligned ellipsoid has exactly one stationary shape in each ordering of its equatorial axes. The stationary point has negative energy, minimizes the energy strictly throughout its chamber, and has a positive definite two-variable shape Hessian.

This is the Lean 4.37.1 development for [Question 10 of *Forgotten open questions II*](https://github.com/KokunoYumeto/forgotten-open-questions/blob/567cdc41d105e38dda0eb9f6fa9c0b3f4c2dedcf/volume2/forgotten_open_questions_II.pdf). It concerns the shape variables of the aligned problem with fixed volume. The polar axis may pass through equality with an equatorial axis. The case $A=0$, the equatorial diagonal, general nonaligned motion and dynamical stability are outside the claim.

## Three statements

[Challenge.lean](Challenge.lean) spells out the integrals and domains using only Mathlib. [Solution.lean](Solution.lean) proves the same statements by importing the [proof library](Ellipsoids.lean).

* **`fluid_ellipsoids_question_10`** works with $0<a<b$, $c=1/(ab)$ and $\varepsilon\pi=1$. The energy is
  $$G=\frac{A}{(b-a)^2}+\frac{B}{(b+a)^2}-2\int_0^\infty\frac{dt}{\sqrt{(t+a^2)(t+b^2)(t+c^2)}}.$$
  It is twice continuously differentiable on this chamber. There is a unique point where its Fréchet derivative vanishes. There the energy is negative, every nonzero second variation is positive, and all other points have higher energy.
* **`riemann_article_7_equations`** gives existence and uniqueness in the same chamber for the pair of integral equations in [Riemann's memoir](https://www.maths.tcd.ie/pub/HistMath/People/Riemann/Ellipsd/Ellipsd.pdf). With the common radical, the sum of the two inverse-cube terms equals the force integral at $b$ and their difference equals the force integral at $a$. [LiteralEquations](Ellipsoids/LiteralEquations.lean) identifies this system with stationarity.
* **`article9_both_chambers`** restores $abc=\rho^3$ and arbitrary $\rho,\varepsilon>0$. The gravitational term is $-2\varepsilon\pi$ times the integral with factors $1+t/a^2$, $1+t/b^2$, $1+t/c^2$ under the square root. The full critical-point, differentiability, minimum and Hessian conclusions hold separately on $0<a<b$ and $0<b<a$. This is [`Ellipsoid.article9_both`](Ellipsoids/Dimensional.lean) with its definitions expanded.

## Proof

[Scaling and compactness](Ellipsoids/Minimum.lean) give a negative minimum. In coordinates $\log(a+b),\log(ab)$, [Carlson duplication](Ellipsoids/Duplication.lean) and the [iteration inequalities](Ellipsoids/Geometric.lean) give logarithmic concavity of the gravitational integral. On a negative stationary energy level $-h$, compare the logarithm of the kinetic term plus $h$ with the logarithm of twice the gravitational integral. The [strict comparison](Ellipsoids/LevelComparison.lean) yields the Hessian sign and the strict global minimum at every stationary point, so there cannot be two. [Theorem](Ellipsoids/Theorem.lean) assembles the normalized result. Scaling and swapping the axes give the physical result.

The library also contains the [holomorphic continuation argument](Ellipsoids/GlobalRay.lean). The three declarations selected here concern real shapes. No priority claim is made.

## Verification

Use the pinned toolchain and committed Lake manifest. From a fresh checkout with Elan, Git and Linux bubblewrap available, run

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The three deliberate placeholders in the isolated Challenge are the questions for Comparator. No proof module imports that file. The Solution prints its axiom dependencies. The allowlist in [comparator.json](comparator.json) is `propext`, `Classical.choice` and `Quot.sound`. The [preflight](.github/workflows/palomar.yml) runs Palomar's full reusable verification on pushes to this branch.

The [Lean 4.33.1 release](https://github.com/AlexxRussell/riemann-1861-fluid-ellipsoids/tree/v1.0.0) preserves the paper and original checks. This branch contains the 53 source modules in module mode and the separate statement and proof entry points. [formalization.yaml](formalization.yaml) records the mathematical sources, automated assistance, review and scope. This checkout is licensed under [MIT](LICENSE). The archived paper retains its original licence.
