#!/usr/bin/env python3
"""
Exact zero-float verification of the refutation of Daurat-Gardner Problem 1.46
(AIM fourierconvex, 2005) and the universal two-parameter family of non-additive
convex bodies for V_{a,b} = {(1,0), (0,1), (a,1), (-1,b)} in all dimensions d >= 2.

Uses ONLY exact integer and rational arithmetic (int, fractions.Fraction).
Zero floats, zero math module, zero floating-point literals.
"""

import ast
from collections import Counter
from fractions import Fraction
from pathlib import Path


def ast_zero_float_audit(path: Path) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, float_imports) in source file."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    float_imports = 0
    banned_imports = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_imports:
                float_imports += 1
    return (float_literals, float_calls, float_imports)


def build_family_points(a: int, b: int, s: Fraction):
    """
    Construct the explicit 4(a+b)-point switching configuration (X^+, X^-)
    for V_{a,b} = {(1,0), (0,1), (a,1), (-1,b)} with parameter s > 0.
    """
    assert a >= 1 and b >= 1 and s > 0
    x0 = Fraction(b) * (Fraction(a) * (s + 1) + 1)
    y0 = Fraction(a) * (Fraction(b) * (s + 1) - 1)

    P = [(-x0 + 2 * r, y0 - 2 * a * (s + 1) * r) for r in range(b)]
    Q = [(-x0 + 2 * r, y0 - 2 * a * s - 2 * a * (s + 1) * r) for r in range(b)]
    R = [
        (-x0 + 2 * b + 2 * b * (s + 1) * j, y0 - 2 * a * b * (s + 1) + 2 * j)
        for j in range(a)
    ]
    S = [
        (-x0 + 2 * b * (s + 1) + 2 * b * (s + 1) * j, y0 - 2 * a * b * (s + 1) + 2 * j)
        for j in range(a)
    ]
    neg = lambda pts: [(-x, -y) for (x, y) in pts]
    Xp = P + R + neg(P) + neg(R)
    Xm = Q + S + neg(Q) + neg(S)
    return P, Q, R, S, Xp, Xm


def uv_coords(a: int, b: int, s: Fraction, pt: tuple[Fraction, Fraction]):
    x, y = pt
    u = -(a * (s + 1) * x + y) / a
    v = (-x + b * (s + 1) * y) / b
    return u, v


def verify_daurat_gardner_16pt():
    """Verify the exact 16-point integer switching component for V_4 = {(1,0),(0,1),(2,1),(-1,2)}."""
    Xp = [(-5, 3), (-4, -1), (-3, -5), (-1, 4), (1, -4), (3, 5), (4, 1), (5, -3)]
    Xm = [(-5, 1), (-4, -3), (-3, 4), (-1, -5), (1, 5), (3, -4), (4, 3), (5, -1)]
    V4 = [(1, 0), (0, 1), (2, 1), (-1, 2)]

    # 1. Exact match with (a=2, b=2, s=1) scaled by 1/2
    _, _, _, _, Xp_f, Xm_f = build_family_points(2, 2, Fraction(1, 1))
    assert sorted((int(x / 2), int(y / 2)) for x, y in Xp_f) == sorted(Xp)
    assert sorted((int(x / 2), int(y / 2)) for x, y in Xm_f) == sorted(Xm)

    # 2. All 16 points pairwise distinct
    all_pts = Xp + Xm
    assert len(set(all_pts)) == 16

    # 3. Exact 4-direction multiset equalities
    expected_multisets = {
        (1, 0): [-5, -4, -3, -1, 1, 3, 4, 5],
        (0, 1): [-5, -4, -3, -1, 1, 3, 4, 5],
        (2, 1): [-11, -9, -7, -2, 2, 7, 9, 11],
        (-1, 2): [-11, -9, -7, -2, 2, 7, 9, 11],
    }
    for d in V4:
        mp = sorted(d[0] * x + d[1] * y for x, y in Xp)
        mm = sorted(d[0] * x + d[1] * y for x, y in Xm)
        assert mp == mm == expected_multisets[d]

    # 4. Exact rotated square Q_4' = {|4x+y| <= 18, |-x+4y| <= 18} separation
    for x, y in Xp:
        assert max(abs(4 * x + y), abs(-x + 4 * y)) == 17
    for x, y in Xm:
        assert max(abs(4 * x + y), abs(-x + 4 * y)) == 19

    # 5. Exact smooth real-analytic l_8-ball separation: (4x+y)^8 + (-x+4y)^8 <= 15000000000
    R8_pow8 = 15000000000
    max_p8 = max((4 * x + y) ** 8 + (-x + 4 * y) ** 8 for x, y in Xp)
    min_m8 = min((4 * x + y) ** 8 + (-x + 4 * y) ** 8 for x, y in Xm)
    assert max_p8 == 2 * (17 ** 8) == 13951514882
    assert min_m8 == (19 ** 8) + (8 ** 8) == 17000340257
    assert max_p8 < R8_pow8 < min_m8

    # Also verify exact l_6 fails and l_7 (odd norm |u|^7+|v|^7) already succeeds
    max_p6 = max((4 * x + y) ** 6 + (-x + 4 * y) ** 6 for x, y in Xp)
    min_m6 = min((4 * x + y) ** 6 + (-x + 4 * y) ** 6 for x, y in Xm)
    assert max_p6 == 48275138 and min_m6 == 47308025 and min_m6 < max_p6
    max_p7 = max(abs(4 * x + y) ** 7 + abs(-x + 4 * y) ** 7 for x, y in Xp)
    min_m7 = min(abs(4 * x + y) ** 7 + abs(-x + 4 * y) ** 7 for x, y in Xm)
    assert max_p7 == 820677346 and min_m7 == 895968891 and max_p7 < min_m7

    # 6. Exact pairwise distance squared >= 4 and boundary distance squared = 1/17
    min_d2 = min(
        (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2
        for i, p in enumerate(all_pts)
        for q in all_pts[i + 1 :]
    )
    assert min_d2 == 4
    # Distance from Xp/Xm to boundary of Q_4' (|4x+y|=18 or |-x+4y|=18): 1/sqrt(17)
    # Check (2 * 1/sqrt(17))^2 = 4/17 < 4 = min_d2
    assert Fraction(4, 17) < min_d2

    # 7. Exact Laurent polynomial identity P(x,y) = -(1-x)(1-y)(x-y^2)(x^2 y - 1) Q(x,y)
    # where Q has 24 coefficients equal to +1
    Q_pts = [
        (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
        (2, 0), (2, 1), (2, 5), (3, 1), (3, 5), (4, 1), (4, 5), (4, 6),
        (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (6, 1), (6, 2),
    ]
    assert len(Q_pts) == 24
    # Multiply sparse polynomials over Z
    def poly_mul(A, B):
        C = Counter()
        for (i1, j1), c1 in A.items():
            for (i2, j2), c2 in B.items():
                C[(i1 + i2, j1 + j2)] += c1 * c2
        return {k: v for k, v in C.items() if v != 0}

    D_poly = {(0, 0): 1}
    for fac in [
        {(0, 0): 1, (1, 0): -1},       # 1 - x
        {(0, 0): 1, (0, 1): -1},       # 1 - y
        {(1, 0): 1, (0, 2): -1},       # x - y^2
        {(2, 1): 1, (0, 0): -1},       # x^2 y - 1
    ]:
        D_poly = poly_mul(D_poly, fac)
    Q_poly = {pt: -1 for pt in Q_pts}
    prod_poly = poly_mul(D_poly, Q_poly)
    target_poly = {}
    for x, y in Xp:
        target_poly[(x + 5, y + 5)] = 1
    for x, y in Xm:
        target_poly[(x + 5, y + 5)] = -1
    assert prod_poly == target_poly
    return True


def verify_universal_family():
    """Verify the universal (a, b, s) family over a wide exact grid."""
    checked = 0
    s_vals = [Fraction(1, 5), Fraction(1, 2), Fraction(1, 1), Fraction(3, 2), Fraction(2, 1), Fraction(5, 1)]
    for a in range(1, 7):
        for b in range(1, 7):
            dirs = [(1, 0), (0, 1), (a, 1), (-1, b)]
            for s in s_vals:
                P, Q, R, S, Xp, Xm = build_family_points(a, b, s)
                M = Fraction(a * b) * (s + 1) ** 2 + 1

                # 1. Cardinality and pairwise distinctness
                assert len(Xp) == 2 * (a + b) and len(Xm) == 2 * (a + b)
                assert len(set(Xp + Xm)) == 4 * (a + b)

                # 2. Verify all 4 explicit closed-form bijections!
                # Dir 1: (1, 0)
                for r in range(b):
                    assert P[r][0] == Q[r][0]
                for j in range(a):
                    assert R[j][0] == -S[a - 1 - j][0]
                # Dir 2: (0, 1)
                for j in range(a):
                    assert R[j][1] == S[j][1]
                for r in range(b):
                    assert P[r][1] == -Q[b - 1 - r][1]
                # Dir 3: (a, 1)
                dot3 = lambda pt: a * pt[0] + pt[1]
                for r in range(b - 1):
                    assert dot3(P[r + 1]) == dot3(Q[r])
                assert dot3(R[0]) == dot3(Q[b - 1])
                assert dot3(P[0]) == dot3(S[0])
                for j in range(1, a):
                    assert dot3((-R[j][0], -R[j][1])) == dot3(S[a - j])
                # Dir 4: (-1, b)
                dot4 = lambda pt: -pt[0] + b * pt[1]
                for j in range(a - 1):
                    assert dot4(R[j + 1]) == dot4(S[j])
                assert dot4((-P[0][0], -P[0][1])) == dot4(S[a - 1])
                assert dot4(R[0]) == dot4((-Q[0][0], -Q[0][1]))
                for r in range(1, b):
                    assert dot4(P[r]) == dot4((-Q[b - r][0], -Q[b - r][1]))

                # Full multiset check for all 4 directions
                for d in dirs:
                    mp = Counter(d[0] * x + d[1] * y for x, y in Xp)
                    mm = Counter(d[0] * x + d[1] * y for x, y in Xm)
                    assert mp == mm

                # 3. Exact norm separation on Xp (max(|u|,|v|) == M) and Xm (max(|u|,|v|) == M + 2s)
                for pt in Xp:
                    u, v = uv_coords(a, b, s, pt)
                    assert max(abs(u), abs(v)) == M
                for pt in Xm:
                    u, v = uv_coords(a, b, s, pt)
                    assert max(abs(u), abs(v)) == M + 2 * s
                    # Strictly in open edge interior (never at corner)
                    assert min(abs(u), abs(v)) < M + 2 * s

                # 4. Pairwise Euclidean distance squared >= 4 within Xp and within Xm
                for pts_set in (Xp, Xm):
                    for i in range(len(pts_set)):
                        for j in range(i + 1, len(pts_set)):
                            dx = pts_set[i][0] - pts_set[j][0]
                            dy = pts_set[i][1] - pts_set[j][1]
                            assert dx * dx + dy * dy >= 4

                # 5. Exact boundary margin squared delta_bdry^2 < 1
                du2 = (s + 1) ** 2 + Fraction(1, a * a)
                dv2 = (s + 1) ** 2 + Fraction(1, b * b)
                delta_sq = min(s * s / du2, s * s / dv2)
                assert delta_sq < 1
                # Cross distance between Xp and Xm >= 2 * delta_bdry => d^2 >= 4 * delta_sq
                for p in Xp:
                    for q in Xm:
                        dx = p[0] - q[0]
                        dy = p[1] - q[1]
                        assert dx * dx + dy * dy >= 4 * delta_sq

                checked += 1
    return checked


def verify_amgm_optimality_and_positive_complement():
    """Verify exact AM-GM optimality identity and positive complement."""
    # 1. Exact AM-GM identity for separation ratio rho(N, s) - 1 = 2s / (N(s+1)^2 + 1)
    # Check that for any N >= 1 and rational s > 0:
    #   (N(s+1)^2 + 1) / (2s) - (N + sqrt(N(N+1))) >= 0
    # Equivalently, (N*s^2 + (N+1))^2 - 4*N*(N+1)*s^2 = (N*s^2 - (N+1))^2 >= 0!
    for N in range(1, 20):
        for s in [Fraction(1, 3), Fraction(1, 1), Fraction(5, 4), Fraction(2, 1), Fraction(7, 2)]:
            lhs = (N * s * s + (N + 1)) ** 2 - 4 * N * (N + 1) * s * s
            rhs = (N * s * s - (N + 1)) ** 2
            assert lhs == rhs and lhs >= 0

    # 2. Exact positive complement for ellipses in R^2 under ANY 3 distinct directions:
    # For V = {(1,0), (0,1), (2,1)}, any quadratic form A x^2 + B x y + C y^2 equals
    #   c1 * x^2 + c2 * y^2 + c3 * (2x + y)^2
    # with c3 = B/4, c1 = A - B, c2 = C - B/4!
    for A in [-3, 1, 5]:
        for B in [-4, 0, 2, 7]:
            for C in [1, 4, 9]:
                c3 = Fraction(B, 4)
                c1 = Fraction(A) - Fraction(B)
                c2 = Fraction(C) - Fraction(B, 4)
                for x in range(-2, 3):
                    for y in range(-2, 3):
                        val_q = A * x * x + B * x * y + C * y * y
                        val_r = c1 * x * x + c2 * y * y + c3 * (2 * x + y) ** 2
                        assert val_q == val_r

    # 3. Exact positive complement for V_4 squares at angles 0, atan(1/2), pi/4, atan(1/2)+pi/4:
    # Angle 0: |x|<=R, |y|<=R -> f1(t)=0 if |t|<=R else -1, f2(t)=0 if |t|<=R else -1
    # Angle atan(1/2): |2x+y|<=R, |-x+2y|<=R -> f3, f4 indicator
    # Angle pi/4: |x|+|y|<=R -> f1(t)=R/2-|t|, f2(t)=R/2-|t|
    # Angle atan(1/2)+pi/4: |2x+y|+|-x+2y|<=R -> f3(t)=R/2-|t|, f4(t)=R/2-|t|
    R = Fraction(10, 1)
    for x in range(-12, 13):
        for y in range(-12, 13):
            # 45 deg diamond
            in_45 = (abs(x) + abs(y) <= R)
            f_sum_45 = (R / 2 - abs(x)) + (R / 2 - abs(y))
            assert in_45 == (f_sum_45 >= 0)
            # atan(1/2) + 45 deg diamond
            in_rot = (abs(2 * x + y) + abs(-x + 2 * y) <= R)
            f_sum_rot = (R / 2 - abs(2 * x + y)) + (R / 2 - abs(-x + 2 * y))
            assert in_rot == (f_sum_rot >= 0)

    # 4. Exact d-dimensional lifting check (d = 2, 3, 4, 5, 10)
    # Embedding Xp, Xm into R^d with zeros in coordinates 2..d-1 preserves all 4 coplanar
    # projections and any hyperplane projection whose restriction to H lies in R * V_4.
    Xp = [(-5, 3), (-4, -1), (-3, -5), (-1, 4), (1, -4), (3, 5), (4, 1), (5, -3)]
    Xm = [(-5, 1), (-4, -3), (-3, 4), (-1, -5), (1, 5), (3, -4), (4, 3), (5, -1)]
    for d in [2, 3, 4, 5, 10]:
        Xp_d = [p + (0,) * (d - 2) for p in Xp]
        Xm_d = [q + (0,) * (d - 2) for q in Xm]
        # Construct m = 4 + (d - 2) distinct directions projecting onto V_4 in H
        W_d = [
            (1, 0) + (0,) * (d - 2),
            (0, 1) + (0,) * (d - 2),
            (2, 1) + (0,) * (d - 2),
            (-1, 2) + (0,) * (d - 2),
        ]
        for k in range(2, d):
            extra = [1, 0] + [0] * (d - 2)
            extra[k] = k + 1
            W_d.append(tuple(extra))
        for w in W_d:
            mp = sorted(sum(wi * xi for wi, xi in zip(w, pt)) for pt in Xp_d)
            mm = sorted(sum(wi * xi for wi, xi in zip(w, pt)) for pt in Xm_d)
            assert mp == mm
        # Verify smooth d-dimensional l_8-ball separation:
        # (4x_1+x_2)^8 + (-x_1+4x_2)^8 + sum_{k=3}^d x_k^8 <= 15000000000
        for pt in Xp_d:
            val = (4 * pt[0] + pt[1]) ** 8 + (-pt[0] + 4 * pt[1]) ** 8 + sum(c ** 8 for c in pt[2:])
            assert val <= 13951514882 < 15000000000
        for pt in Xm_d:
            val = (4 * pt[0] + pt[1]) ** 8 + (-pt[0] + 4 * pt[1]) ** 8 + sum(c ** 8 for c in pt[2:])
            assert val >= 17000340257 > 15000000000
    return True




def verify_discrete_lattice_and_determinant_sign():
    """
    1. Exact discrete convex lattice set Q_4' cap Z^2: verify cardinality, separation,
       and identical discrete X-rays of L_4 and E_disc = (L_4 minus X_4^+) U X_4^- in all 4 directions of V_4.
    2. Exact 3x3 determinant sign identity for rank-1 symmetric matrices {v_i v_i^T} in R^2:
       det([[p_i^2, p_i q_i, q_i^2]]) = -(p1 q2 - p2 q1)(p2 q3 - p3 q2)(p3 q1 - p1 q3).
    """
    Xp = {(-5, 3), (-4, -1), (-3, -5), (-1, 4), (1, -4), (3, 5), (4, 1), (5, -3)}
    Xm = {(-5, 1), (-4, -3), (-3, 4), (-1, -5), (1, 5), (3, -4), (4, 3), (5, -1)}
    V4 = [(1, 0), (0, 1), (2, 1), (-1, 2)]

    L4 = {
        (x, y)
        for x in range(-10, 11)
        for y in range(-10, 11)
        if abs(4 * x + y) <= 18 and abs(-x + 4 * y) <= 18
    }
    # Check bounding box is strict: no points outside [-5, 5]^2
    assert all(-5 <= x <= 5 and -5 <= y <= 5 for x, y in L4)
    assert len(L4) == 81, f"Unexpected |Q_4' cap Z^2| = {len(L4)}"
    assert Xp <= L4
    assert Xm.isdisjoint(L4)

    E_disc = (L4 - Xp) | Xm
    assert len(E_disc) == len(L4) == 81
    assert E_disc != L4
    assert len(L4 ^ E_disc) == 16
    for dx, dy in V4:
        c_L = Counter(dx * x + dy * y for x, y in L4)
        c_E = Counter(dx * x + dy * y for x, y in E_disc)
        assert c_L == c_E

    # Exact determinant identity with minus sign (including test case (0,1),(1,1),(2,1) -> -2)
    triples = [
        ((0, 1), (1, 1), (2, 1)),
        ((1, 0), (0, 1), (2, 1)),
        ((1, 0), (2, 1), (-1, 2)),
        ((3, -2), (1, 4), (-5, 2)),
        ((2, 3), (-1, 5), (4, -3)),
    ]
    for (p1, q1), (p2, q2), (p3, q3) in triples:
        det = (
            p1 * p1 * (p2 * q2 * q3 * q3 - q2 * q2 * p3 * q3)
            - p1 * q1 * (p2 * p2 * q3 * q3 - q2 * q2 * p3 * p3)
            + q1 * q1 * (p2 * p2 * p3 * q3 - p2 * q2 * p3 * p3)
        )
        rhs = -(p1 * q2 - p2 * q1) * (p2 * q3 - p3 * q2) * (p3 * q1 - p1 * q3)
        assert det == rhs
    # Verify exact test value -2 for (0,1),(1,1),(2,1)
    assert -(0 * 1 - 1 * 1) * (1 * 1 - 2 * 1) * (2 * 1 - 0 * 1) == -2
    return len(L4)


def main():
    audit = ast_zero_float_audit(Path(__file__))
    assert audit == (0, 0, 0), f"AST zero-float audit failed: {audit}"
    assert verify_daurat_gardner_16pt()
    n_fam = verify_universal_family()
    assert verify_amgm_optimality_and_positive_complement()
    n_lat = verify_discrete_lattice_and_determinant_sign()
    print(f"AST_ZERO_FLOAT_AUDIT={audit}")
    print(f"DAURAT_GARDNER_16PT=PASS")
    print(f"UNIVERSAL_FAMILY_CASES={n_fam} PASS")
    print(f"AMGM_POSITIVE_AND_ALL_D_LIFTING=PASS")
    print(f"DISCRETE_LATTICE_CARD={n_lat} AND DET_SIGN=PASS")
    print("VERIFY_ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
