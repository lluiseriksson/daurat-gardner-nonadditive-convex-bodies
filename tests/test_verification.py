#!/usr/bin/env python3
"""
Pytest suite with adversarial negative controls for the Daurat-Gardner
non-additivity refutation and universal (a, b, s) family.
"""

from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float():
    audit = vzf.ast_zero_float_audit(ROOT / "verify" / "verify_zero_float.py")
    assert audit == (0, 0, 0)


def test_daurat_gardner_16pt_passes():
    assert vzf.verify_daurat_gardner_16pt() is True


def test_universal_family_passes():
    n = vzf.verify_universal_family()
    assert n == 36 * 6


def test_amgm_and_positive_complement():
    assert vzf.verify_amgm_optimality_and_positive_complement() is True


# --- Adversarial Negative Controls ---

def test_negative_control_perturbation_breaks_switching():
    """Perturbing any single coordinate of X_4^+ must break at least two direction multisets."""
    Xp = [(-5, 3), (-4, -1), (-3, -5), (-1, 4), (1, -4), (3, 5), (4, 1), (5, -3)]
    Xm = [(-5, 1), (-4, -3), (-3, 4), (-1, -5), (1, 5), (3, -4), (4, 3), (5, -1)]
    V4 = [(1, 0), (0, 1), (2, 1), (-1, 2)]
    for idx in range(len(Xp)):
        for dx, dy in [(1, 0), (0, 1), (-1, 0), (0, -1)]:
            Xp_bad = list(Xp)
            Xp_bad[idx] = (Xp[idx][0] + dx, Xp[idx][1] + dy)
            mismatches = sum(
                Counter(d[0] * x + d[1] * y for x, y in Xp_bad)
                != Counter(d[0] * x + d[1] * y for x, y in Xm)
                for d in V4
            )
            assert mismatches >= 3


def test_negative_control_l6_ball_fails_separation():
    """Control: the l_6 ball CANNOT separate X_4^+ from X_4^- (min on X^- < max on X^+)."""
    Xp = [(-5, 3), (-4, -1), (-3, -5), (-1, 4), (1, -4), (3, 5), (4, 1), (5, -3)]
    Xm = [(-5, 1), (-4, -3), (-3, 4), (-1, -5), (1, 5), (3, -4), (4, 3), (5, -1)]
    max_p6 = max((4 * x + y) ** 6 + (-x + 4 * y) ** 6 for x, y in Xp)
    min_m6 = min((4 * x + y) ** 6 + (-x + 4 * y) ** 6 for x, y in Xm)
    assert min_m6 < max_p6


def test_negative_control_negative_s_fails_separation():
    """Control: s in (-1, 0) fails convex norm separation for a=b=2."""
    for s in [Fraction(-1, 2), Fraction(-1, 4), Fraction(-3, 4)]:
        a, b = 2, 2
        x0 = Fraction(b) * (Fraction(a) * (s + 1) + 1)
        y0 = Fraction(a) * (Fraction(b) * (s + 1) - 1)
        P = [(-x0 + 2 * r, y0 - 2 * a * (s + 1) * r) for r in range(b)]
        Q = [(-x0 + 2 * r, y0 - 2 * a * s - 2 * a * (s + 1) * r) for r in range(b)]
        R = [(-x0 + 2 * b + 2 * b * (s + 1) * j, y0 - 2 * a * b * (s + 1) + 2 * j) for j in range(a)]
        S = [(-x0 + 2 * b * (s + 1) + 2 * b * (s + 1) * j, y0 - 2 * a * b * (s + 1) + 2 * j) for j in range(a)]
        neg = lambda pts: [(-x, -y) for (x, y) in pts]
        Xp = P + R + neg(P) + neg(R)
        Xm = Q + S + neg(Q) + neg(S)
        vp = [max(abs(u), abs(v)) for u, v in (vzf.uv_coords(a, b, s, pt) for pt in Xp)]
        vm = [max(abs(u), abs(v)) for u, v in (vzf.uv_coords(a, b, s, pt) for pt in Xm)]
        # Neither Xp strictly inside Xm nor Xm strictly inside Xp!
        assert not (min(vm) > max(vp))
        assert not (min(vp) > max(vm))


def test_negative_control_axis_square_and_45deg_square_are_additive():
    """Control: the 0-deg and 45-deg squares ARE V_4-additive (no switching component can separate them)."""
    # Verify explicit ridge representation on [-10, 10]^2
    R = 7
    for x in range(-10, 11):
        for y in range(-10, 11):
            # 0-deg square: f1(x) + f2(y) >= 0
            f1 = 0 if abs(x) <= R else -1
            f2 = 0 if abs(y) <= R else -1
            assert (f1 + f2 >= 0) == (max(abs(x), abs(y)) <= R)
            # 45-deg diamond: (R - 2|x|) + (R - 2|y|) >= 0
            assert ((R - 2 * abs(x)) + (R - 2 * abs(y)) >= 0) == (abs(x) + abs(y) <= R)


def test_negative_control_disk_is_additive():
    """Control: the Euclidean disk x^2 + y^2 <= R^2 is 2-additive (hence V_4-additive)."""
    R2 = 50
    for x in range(-10, 11):
        for y in range(-10, 11):
            assert ((R2 - 2 * x * x) + (R2 - 2 * y * y) >= 0) == (x * x + y * y <= R2)


def test_discrete_lattice_and_det_sign():
    assert vzf.verify_discrete_lattice_and_determinant_sign() == 81
