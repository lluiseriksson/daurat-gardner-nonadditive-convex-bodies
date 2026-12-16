# Refutation of the Daurat-Gardner Ridge-Function Representation Problem and Infinite Families of Non-Additive Convex Bodies in All Dimensions

**Author:** Lluis Eriksson

This repository contains the complete manuscript and multi-layer verification suite accompanying the paper *"Refutation of the Daurat-Gardner Ridge-Function Representation Problem and Infinite Families of Non-Additive Convex Bodies in All Dimensions"*.

## Summary of Results

1. **Complete Refutation of Daurat-Gardner Problem 1.46 (AIM 2005):** Exhibits an explicit 16-point integer switching component $(X_4^+, X_4^-) \subset \mathbb{Z}^2$ for the canonical four-direction Gardner-McMullen set $V_4 = \{(1,0), (0,1), (2,1), (-1,2)\}$, strictly separated by the rotated square $Q_4' = \{|4x_1 + x_2| \le 18,\ |-x_1 + 4x_2| \le 18\}$ and by the smooth real-analytic strictly convex $\ell_8$-ball $\{(4x_1 + x_2)^8 + (-x_1 + 4x_2)^8 \le 15 \cdot 10^9\}$. Establishes pointwise and almost-everywhere non-additivity for arbitrary (not necessarily measurable) univariate functions, the quantitative $L^1$ lower bound $\lambda_2(Q_4' \triangle A) \ge \pi/17$, open Hausdorff stability of radius $1/\sqrt{17}$, explicit measurable X-ray non-uniqueness, and non-additivity for every Euclidean square rotated by $\phi \in (0, \arctan(1/2)) \pmod{\pi/2}$.
2. **Universal Two-Parameter Infinite Family:** Generalizes the construction to $4(a+b)$-point switching configurations $(X_{a,b}^+(s), X_{a,b}^-(s))$ for all $(a,b) \in \mathbb{Z}_{\ge 1}^2$ and $s > 0$, refuting additivity and measurable X-ray uniqueness for every four-direction Gardner-McMullen set whose projective cross-ratio orbit contains $-N$ ($N \ge 4$), with exact optimal separation ratio $\rho_{\max}(N) = 1 + (N + \sqrt{N(N+1)})^{-1}$ at $s_*(N) = \sqrt{1 + 1/N}$.
3. **All-Dimensions $d \ge 2$ Lifting:** Lifts both polytopal and smooth real-analytic $\ell_{2p}$-ball obstructions to every Euclidean dimension $d \ge 2$ for codimension-1 ridge functions (with arbitrarily many directions $m \ge 4$ for $d \ge 3$) and for 1-dimensional parallel X-rays.
4. **Positive Complement and Angular Contrast:** Establishes explicit pointwise additivity of $V$-polytopes, $V$-aligned $\ell_p$-bodies, and ellipsoids ($m \ge 3$ in $\mathbb{R}^2$), yielding a sharp angular contrast for squares under $V_4$.

## Repository Structure

- `paper/main.tex`, `paper/main.pdf`: Full LaTeX manuscript and compiled PDF.
- `verify/verify_zero_float.py`: Zero-float exact rational and integer verifier (AST audited to `(0, 0, 0)` float literals, float calls, and floating-point imports).
- `verify/hp_check.py`: 55-digit `mpmath` numerical verification of optimal ratios, $\ell_q$ thresholds, angular coverage, and regular polygon cross-ratio exclusion.
- `tests/test_verification.py`: Adversarial `pytest -W error` test suite including negative controls.
- `lean/DauratGardner.lean`, `lean/AuditAxioms.lean`: `Init`-only Lean 4.36.0 formalization of 21 audited theorems with `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, and axioms strictly contained in `{propext, Quot.sound}`.

## Reproducing All Verification Layers

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -W error -v
lean -DwarningAsError=true -o lean/DauratGardner.olean lean/DauratGardner.lean
LEAN_PATH=lean lean -DwarningAsError=true lean/AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
