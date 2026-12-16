#!/usr/bin/env python3
"""
50-digit mpmath high-precision verification for the Daurat-Gardner refutation
and universal (a, b, s) family.
"""

import mpmath as mp

mp.mp.dps = 55


def main():
    # 1. Daurat-Gardner V_4 constants to 50 digits
    phi_max = mp.atan(mp.mpf(1) / 2)
    phi_s1 = mp.atan(mp.mpf(1) / 4)
    delta_dg = 1 / mp.sqrt(17)
    l1_bound_dg = mp.pi / 17
    q_thresh_dg = mp.log(2) / mp.log(mp.mpf(19) / 17)

    assert mp.mpf("0.4636476090") < phi_max < mp.mpf("0.4636476091")
    assert mp.mpf("0.2449786631") < phi_s1 < mp.mpf("0.2449786632")
    assert mp.mpf("0.2425356250") < delta_dg < mp.mpf("0.2425356251")
    assert mp.mpf("0.1847995678") < l1_bound_dg < mp.mpf("0.1847995679")
    assert mp.mpf("6.2319013047") < q_thresh_dg < mp.mpf("6.2319013048")

    # Check exact l_q root for (19^q + 8^q) = 2 * 17^q (lies strictly between 6 and 7)
    f_l8 = lambda q: mp.power(19, q) + mp.power(8, q) - 2 * mp.power(17, q)
    assert f_l8(6) < 0 and f_l8(7) > 0
    q_exact = mp.findroot(f_l8, mp.mpf("6.15"))
    assert mp.mpf("6.15") < q_exact < q_thresh_dg < 7

    # 2. AM-GM optimal parameter s_*(N) = sqrt(1 + 1/N) and rho_max(N) = 1 + 1/(N + sqrt(N(N+1)))
    for N in [1, 2, 3, 4, 5, 6, 9, 12, 20]:
        s_star = mp.sqrt(1 + mp.mpf(1) / N)
        rho_at_star = 1 + 2 * s_star / (N * (s_star + 1) ** 2 + 1)
        rho_formula = 1 + 1 / (N + mp.sqrt(N * (N + 1)))
        assert abs(rho_at_star - rho_formula) < mp.mpf("1e-50")
        # Check strict optimality against perturbed values
        for eps in [mp.mpf("1e-10"), mp.mpf("-1e-10"), mp.mpf("0.1"), mp.mpf("-0.1")]:
            s2 = s_star + eps
            rho2 = 1 + 2 * s2 / (N * (s2 + 1) ** 2 + 1)
            assert rho2 < rho_at_star

    # 3. Verify continuous angular coverage of (0, atan(1/2)) for V_4 (a=b=2):
    # For any phi in (0, atan(1/2)), s = 1/(2*tan(phi)) - 1 > 0 recovers exact rotation angle phi!
    for frac in [mp.mpf("0.01"), mp.mpf("0.1"), mp.mpf("0.25"), mp.mpf("0.5"), mp.mpf("0.75"), mp.mpf("0.99")]:
        phi = frac * phi_max
        s = 1 / (2 * mp.tan(phi)) - 1
        assert s > 0
        phi_rec = mp.atan(1 / (2 * (s + 1)))
        assert abs(phi_rec - phi) < mp.mpf("1e-50")
        # Verify exact boundary margin delta_bdry = 2*s / sqrt(4*(s+1)^2 + 1) < 1
        delta = 2 * s / mp.sqrt(4 * (s + 1) ** 2 + 1)
        assert 0 < delta < 1

    # 4. Verify Gardner-Gritzmann regular n-gon cross-ratio exclusion for n <= 48:
    # No integer N >= 4 appears as sin(d1*pi/n)*sin(d3*pi/n) / (sin(d2*pi/n)*sin((d1+d2+d3)*pi/n))
    for n in range(4, 49):
        sins = [mp.sin(mp.pi * k / n) for k in range(n)]
        for d1 in range(1, n - 2):
            for d2 in range(1, n - d1 - 1):
                for d3 in range(1, n - d1 - d2):
                    val = (sins[d1] * sins[d3]) / (sins[d2] * sins[d1 + d2 + d3])
                    rv = int(mp.nint(val))
                    if rv >= 4:
                        assert abs(val - rv) > mp.mpf("1e-12"), f"Unexpected hit {rv} at n={n}"

    # 5. Verify Niven's theorem check for V_{k,k}: atan(1/k)/pi is irrational for k = 2..12
    # (numerically bounded away from p/q for all q <= 60)
    for k in range(2, 13):
        ratio = mp.atan(mp.mpf(1) / k) / mp.pi
        for q in range(1, 61):
            p = int(mp.nint(ratio * q))
            assert abs(ratio - mp.mpf(p) / q) > mp.mpf("1e-6")

    print(f"phi_max   = {mp.nstr(phi_max, 20)}")
    print(f"phi_s1    = {mp.nstr(phi_s1, 20)}")
    print(f"delta_dg  = {mp.nstr(delta_dg, 20)}")
    print(f"pi/17     = {mp.nstr(l1_bound_dg, 20)}")
    print(f"q_thresh  = {mp.nstr(q_thresh_dg, 20)}")
    print(f"q_exact   = {mp.nstr(q_exact, 20)}")
    print(f"rho_max4  = {mp.nstr(1 + 1/(4 + mp.sqrt(20)), 20)}")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
