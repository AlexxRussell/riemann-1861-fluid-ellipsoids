# Global Uniqueness of Riemann's S-Type Fluid Ellipsoids

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25677859](https://doi.org/10.5281/zenodo.25677859)

[Read the paper (PDF)](paper/riemann.pdf) · [LaTeX source](paper/riemann.tex) · [Lean 4.33.1 formalization](lean/) · [Citation metadata](ZENODO_METADATA.json)

## Main Theorem

In Art. 9 of his 1861 memoir on the motion of a homogeneous self-gravitating fluid ellipsoid, Bernhard Riemann stated that prescribed invariants $\tau^2 > 0$ and $(\tau')^2 \ge 0$ determine a unique stationary shape in each ordered chamber of the aligned (S-type) ellipsoid problem, while omitting his complex-analytic uniqueness proof. Answering Question 10 of *Forgotten Open Questions II*, we prove:

1. **Global uniqueness and strict minimum:** For every $\tau^2 > 0$ and $(\tau')^2 \ge 0$, Riemann's reduced energy has a unique critical point in the ordered chamber $0 < a < b$ (with $c = (ab)^-1$), which is a strict global minimum of negative energy.
2. **Strict Hessian positivity:** The two-variable shape Hessian is strictly positive definite at every critical point across all axis orderings (including $c = a$).
3. **Analytic continuation proof:** A fourth-root reparametrization of the ray parameter lifts the critical branch holomorphically through the sphere and along the entire positive ray, yielding an independent modern continuation proof of the count.

## Proof Idea

Tracking the sum and product of two arguments through Carlson's duplication identity proves logarithmic concavity of the gravitational integral in coordinates adapted to the kinetic energy. Comparing energies on fixed negative level sets makes every critical point a strict global minimum with strictly positive-definite two-variable Hessian.

## Formal Verification (Stock Lean 4.33.1)

The main uniqueness, duplication, smoothness, curvature, and global-minimum theorems are formally verified in unmodified stock Lean `4.33.1` across the modules in `lean/` (using only `propext`, `Classical.choice`, and `Quot.sound`).

## Acknowledgements and Use of Automated Tools

The author directed the investigation, formalization, and verification and takes full responsibility for the mathematical content. Large language models and automated reasoning tools were used to assist with proof search, literature checks, drafting, and Lean 4 formalization. The unmodified Lean 4.33.1 kernel independently checked the formal proofs in `lean/`.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the Lean formalization and scripts.
