# Refutation of the Daurat-Gardner Ridge-Function Representation Problem and Infinite Families of Non-Additive Convex Bodies in All Dimensions

**Author:** Lluis Eriksson

This repository contains the complete manuscript and multi-layer verification suite accompanying the paper *"Refutation of the Daurat-Gardner Ridge-Function Representation Problem and Infinite Families of Non-Additive Convex Bodies in All Dimensions"*.

## Summary of Results

1. **Refutation of Daurat-Gardner Problem 1.46 (AIM 2005):** Exhibits an explicit 16-point integer switching component $(X_4^+, X_4^-) \subset \mathbb{Z}^2$ for the canonical four-direction Gardner-McMullen set $V_4 = \{(1,0), (0,1), (2,1), (-1,2)\}$, strictly separated by the rotated square $Q_4' = \{|4x_1 + x_2| \le 18,\ |-x_1 + 4x_2| \le 18\}$ and by the smooth real-analytic strictly convex $\ell_8$-ball $\{(4x_1 + x_2)^8 + (-x_1 + 4x_2)^8 \le 15 \cdot 10^9\}$. Establishes pointwise and almost-everywhere non-additivity for arbitrary (not necessarily measurable) extended-real functions $f_i : \mathbb{R} \to \mathbb{R} \cup \{-\infty\}$, the quantitative $L^1$ lower bound $\lambda_2(Q_4' \triangle A) \ge \pi/17$, open Hausdorff stability of radius $1/\sqrt{17}$, explicit measurable X-ray non-uniqueness, non-additivity for every Euclidean square with edge-normal angle $\phi \in (0, \arctan(1/2)) \pmod{\pi/2}$, and the discrete convex lattice refutation on the 81-point set $Q_4' \cap \mathbb{Z}^2$.
2. **Universal Two-Parameter Infinite Family and Zigzag Rigidity:** Generalizes the construction to $4(a+b)$-point switching configurations $(X_{a,b}^+(s), X_{a,b}^-(s))$ for all $(a,b) \in \mathbb{Z}_{\ge 1}^2$ and $s > 0$, refuting additivity and measurable X-ray uniqueness for every four-direction set whose projective cross-ratio orbit contains $-N$ ($N \ge 1$, with Gardner-McMullen convex-body uniqueness for $N \ge 4$), and proves a rigidity theorem showing that centrally symmetric $(K, L)$-step parallelogram zigzags close if and only if the cross-ratio is a negative integer $-KL$.
3. **All-Dimensions $d \ge 2$ Lifting:** Lifts both polytopal and smooth real-analytic $\ell_{2p}$-ball obstructions to every Euclidean dimension $d \ge 2$ for codimension-1 ridge functions and for 1-dimensional parallel X-rays.
4. **Exact Convex-Ridge Classification for Squares under Arbitrary Finite $V$:** For any finite direction set $V \subset \mathbb{R}^2 \setminus \{0\}$ (rational or irrational) containing no edge normal of a Euclidean square $Q_\phi$, proves that $Q_\phi$ admits a convex $V$-ridge representation if and only if $V$ contains both diagonal directions of $Q_\phi$, yielding a complete angular classification under $V_4$ in the convex-ridge regime, alongside the quadratic ellipsoid complement.

## Repository Structure

- `paper/main.tex`, `paper/main.pdf`: Full LaTeX manuscript and compiled PDF.
- `verify/verify_zero_float.py`: Zero-float exact rational and integer verifier (AST audited to `(0, 0, 0)` float literals, float calls, and floating-point imports).
- `verify/hp_check.py`: 55-digit `mpmath` numerical verification of optimal family ratios, $\ell_q$ thresholds, angular coverage, and regular polygon cross-ratio exclusion.
- `tests/test_verification.py`: Adversarial `pytest -W error` test suite (10 tests including negative controls).
- `lean/DauratGardner.lean`, `lean/AuditAxioms.lean`: `Init`-only Lean 4.36.0 formalization of 23 audited theorems (discrete and algebraic shadows over $\mathbb{Z}$, $\mathbb{Q}$-scaled integers, and `Option Int`) with `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, and axioms strictly contained in `{propext, Quot.sound}`.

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
