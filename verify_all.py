#!/usr/bin/env python3
"""
Independent verification script for the negative resolution of
Problem 3.6 in Bownik & Rzeszotnik (arXiv:1905.08230):
  "Suppose psi is an orthonormal wavelet such that psi belongs to the
   Schwartz class. Is hat(psi) necessarily compactly supported?"

We construct an explicit C^infty 1-periodic QMF low-pass filter m_0
such that the associated MRA orthonormal wavelet psi lies in the
Schwartz class S(R), while supp(hat(psi)) is unbounded.

Uses Python standard library only.
"""

from fractions import Fraction
import math


# ---------------------------------------------------------------------------
# 1. Exact rational geometry and doubling-map orbit verification
# ---------------------------------------------------------------------------

def x_n(n: int) -> Fraction:
    """Center of the n-th bump interval I_n."""
    return Fraction(1, 2) - Fraction(7, 2 ** (n + 5))


def delta_n(n: int) -> Fraction:
    """Half-width of the n-th bump interval I_n."""
    return Fraction(1, 2 ** (n + 6))


def mod1_centered(q: Fraction) -> Fraction:
    """Unique representative in [-1/2, 1/2) congruent to q mod 1."""
    r = q - math.floor(q)
    if r >= Fraction(1, 2):
        r -= 1
    return r


def mod1_unit(q: Fraction) -> Fraction:
    """Unique representative in [0, 1) congruent to q mod 1."""
    return q - math.floor(q)


def verify_exact_geometry(max_n: int = 40) -> None:
    for n in range(1, max_n + 1):
        xn = x_n(n)
        dn = delta_n(n)
        lo = xn - dn
        hi = xn + dn

        # Containment in [49/128, 1/2) subset (1/3, 1/2)
        assert lo >= Fraction(49, 128), f"n={n}: lo={lo}"
        assert Fraction(49, 128) > Fraction(1, 3)
        assert hi < Fraction(1, 2), f"n={n}: hi={hi}"

        # Shifted interval J_n = I_n - 1/2 in [-15/128, 0) subset (-1/6, 0)
        assert lo - Fraction(1, 2) >= Fraction(-15, 128)
        assert Fraction(-15, 128) > Fraction(-1, 6)
        assert hi - Fraction(1, 2) < 0

        # Pairwise disjointness from I_{n+1}
        lo_next = x_n(n + 1) - delta_n(n + 1)
        assert hi < lo_next, f"Overlap at n={n}: {hi} >= {lo_next}"

        # Intermediate orbit: for r = 1..n, 2^r * I_n mod 1 subset (-15/64, 0) subset (-1/4, 0)
        for r in range(1, n + 1):
            a = mod1_centered(2 ** r * lo)
            b = mod1_centered(2 ** r * hi)
            assert Fraction(-1, 4) < Fraction(-15, 64) <= a < b < 0, (
                f"n={n}, r={r}: [{a}, {b}]"
            )

        # Kill-zone landing: 2^{n+1} * I_n mod 1 = (17/32, 19/32) subset (1/2, 2/3)
        kz_lo = mod1_unit(2 ** (n + 1) * lo)
        kz_hi = mod1_unit(2 ** (n + 1) * hi)
        assert kz_lo == Fraction(17, 32), f"n={n}: kz_lo={kz_lo}"
        assert kz_hi == Fraction(19, 32), f"n={n}: kz_hi={kz_hi}"
        assert Fraction(1, 2) < kz_lo < kz_hi < Fraction(2, 3)

        # Unbounded support witness xi_n = 2^{n+1} * x_n = 2^n - 7/16
        xi_n = 2 ** (n + 1) * xn
        assert xi_n == Fraction(2 ** n) - Fraction(7, 16)
        assert mod1_unit(xi_n + Fraction(1, 2)) == Fraction(1, 16)
        assert Fraction(0) <= Fraction(1, 16) <= Fraction(1, 6)

        # Check all dyadic factors 2^{-j} * xi_n for j = 1..n+5
        for j in range(1, n + 1):
            val = mod1_centered(xi_n / (2 ** j))
            assert Fraction(-1, 4) < Fraction(-7, 32) <= val < 0
        assert xi_n / (2 ** (n + 1)) == xn
        half_x = xi_n / (2 ** (n + 2))
        assert Fraction(1, 6) < half_x < Fraction(1, 4)
        for j in range(n + 3, n + 6):
            tail_val = xi_n / (2 ** j)
            assert 0 < tail_val < Fraction(1, 8) < Fraction(1, 6)

    print(f"[PASS] Exact rational geometry & doubling orbits verified for n = 1..{max_n}.")


# ---------------------------------------------------------------------------
# 2. Explicit smooth C^infty filter m_0 and numerical wavelet verification
# ---------------------------------------------------------------------------

def bump_eta(t: float) -> float:
    """Standard C^infty bump supported on [-1/2, 1/2] with eta(0) = 1."""
    if abs(t) >= 0.5:
        return 0.0
    return math.exp(1.0 - 1.0 / (1.0 - 4.0 * t * t))


def smooth_step_nu(t: float) -> float:
    """Smooth transition function nu in C^infty(R) with nu(t)+nu(1-t)=1."""
    if t <= 0.0:
        return 0.0
    if t >= 1.0:
        return 1.0
    a = math.exp(-1.0 / t)
    b = math.exp(-1.0 / (1.0 - t))
    return a / (a + b)


def m_meyer(xi: float) -> float:
    """Standard 1-periodic Meyer low-pass filter."""
    r = xi - math.floor(xi)
    if r >= 0.5:
        r -= 1.0
    a = abs(r)
    if a <= 1.0 / 6.0:
        return 1.0
    if a >= 1.0 / 3.0:
        return 0.0
    return math.cos(0.5 * math.pi * smooth_step_nu(6.0 * a - 1.0))


def eps_n(n: int) -> float:
    """Super-exponentially decaying bump amplitude."""
    return 2.0 ** (-(n * n + 10))


def bump_sum(r: float, max_n: int = 20) -> float:
    """Sum of disjoint bumps b_n(r) on [1/3, 1/2]."""
    if r <= 1.0 / 3.0 or r >= 0.5:
        return 0.0
    for n in range(1, max_n + 1):
        xn = 0.5 - 7.0 * (2.0 ** (-(n + 5)))
        dn = 2.0 ** (-(n + 6))
        if abs(r - xn) < dn:
            return eps_n(n) * bump_eta((r - xn) / dn)
    return 0.0


def m0(xi: float) -> float:
    """1-periodic C^infty QMF low-pass filter m_0."""
    r = xi - math.floor(xi)
    if r >= 0.5:
        r -= 1.0
    if r < -1.0 / 3.0:
        return 0.0
    if r < -1.0 / 6.0:
        return m_meyer(r)
    if r < 0.0:
        b = bump_sum(r + 0.5)
        return math.sqrt(max(0.0, 1.0 - b * b))
    if r <= 1.0 / 6.0:
        return 1.0
    if r <= 1.0 / 3.0:
        return m_meyer(r)
    return bump_sum(r)


def phi_hat(xi: float, max_j: int = 80) -> float:
    """Fourier transform of the scaling function: prod_{j>=1} m_0(2^{-j} xi)."""
    prod = 1.0
    cur = xi
    for _ in range(max_j):
        cur *= 0.5
        val = m0(cur)
        if val == 0.0:
            return 0.0
        prod *= val
        if 0.0 <= cur <= 1.0 / 6.0:
            break
    return prod


def psi_hat_abs(xi: float) -> float:
    """Modulus |hat(psi)(xi)| = m_0(xi/2 + 1/2) * |hat(phi)(xi/2)|."""
    half = 0.5 * xi
    return m0(half + 0.5) * abs(phi_hat(half))


def verify_numerical_properties() -> None:
    # 1. QMF identity m_0(xi)^2 + m_0(xi + 1/2)^2 = 1 on a dense grid + bump centers
    max_qmf_err = 0.0
    test_pts = [i / 2000.0 - 0.5 for i in range(2000)]
    for n in range(1, 15):
        xn = float(x_n(n))
        test_pts.extend([xn, xn - 0.5, xn + 0.25 * float(delta_n(n))])
    for xi in test_pts:
        err = abs(m0(xi) ** 2 + m0(xi + 0.5) ** 2 - 1.0)
        if err > max_qmf_err:
            max_qmf_err = err
    assert max_qmf_err < 1e-14, f"QMF error too large: {max_qmf_err}"

    # 2. Cohen's condition: m_0(xi) >= 1/sqrt(2) on [-1/4, 1/4]
    min_cohen = min(m0(-0.25 + 0.5 * i / 1000.0) for i in range(1001))
    assert min_cohen >= math.sqrt(0.5) - 1e-12, f"Cohen bound failed: {min_cohen}"

    # 3. Orthonormality of integer translates of phi: sum_{k} |hat(phi)(xi + k)|^2 = 1
    max_orth_err = 0.0
    for i in range(1, 200):
        xi = -0.5 + i / 200.0
        s = sum(phi_hat(xi + k) ** 2 for k in range(-200, 201))
        err = abs(s - 1.0)
        if err > max_orth_err:
            max_orth_err = err
    assert max_orth_err < 1e-12, f"Integer-translate orthonormality err: {max_orth_err}"

    # 4. Calderon's condition for psi: sum_{j} |hat(psi)(2^j xi)|^2 = 1
    max_cald_err = 0.0
    for i in range(1, 200):
        for sign in (-1.0, 1.0):
            xi = sign * (0.5 + 0.5 * i / 200.0)
            s = sum(psi_hat_abs(xi * (2.0 ** j)) ** 2 for j in range(-20, 21))
            err = abs(s - 1.0)
            if err > max_cald_err:
                max_cald_err = err
    assert max_cald_err < 1e-12, f"Calderon error: {max_cald_err}"

    # 5. Unbounded support witness: |hat(psi)(2^{n+1} - 7/8)| > 0 for n = 1..10
    for n in range(1, 11):
        freq = (2.0 ** (n + 1)) - 7.0 / 8.0
        val = psi_hat_abs(freq)
        lower_bound = (2.0 ** (-(n + 1) / 2.0)) * eps_n(n)
        assert val >= lower_bound * (1.0 - 1e-12), (
            f"n={n}: |hat(psi)({freq})| = {val} < {lower_bound}"
        )

    # 6. Support cutout: hat(phi)(2^{n+2} * x_n) == 0 for all n = 1..10
    for n in range(1, 11):
        killed = phi_hat(float((2 ** (n + 2)) * x_n(n)))
        assert killed == 0.0, f"n={n}: expected 0 at kill frequency, got {killed}"

    print(
        f"[PASS] Numerical wavelet checks: QMF err={max_qmf_err:.2e}, "
        f"min_cohen={min_cohen:.6f}, orth err={max_orth_err:.2e}, "
        f"Calderon err={max_cald_err:.2e}."
    )
    print(
        f"[PASS] Unbounded support witness verified up to freq = {2**11 - 7/8:.3f} "
        f"(|hat(psi)| = {psi_hat_abs(2**11 - 7/8):.3e} > 0)."
    )


# ---------------------------------------------------------------------------
# 3. Verify the Schwartz decay exponent bound
# ---------------------------------------------------------------------------

def verify_schwartz_exponents() -> None:
    """Check (n+2)^k * 2^{(n+1)N + k(n+6) - (n^2+10)} <= 2^{-n} for large n."""
    for N in range(0, 12):
        for k in range(0, 12):
            n0 = N + 3 * k + 10
            for n in range(n0, n0 + 15):
                # Since n+2 <= 2^n for all n >= 2, (n+2)^k <= 2^{k n}
                assert n + 2 <= 2 ** n
                exp_bound = k * n + (n + 1) * N + k * (n + 6) - (n * n + 10)
                assert exp_bound <= -n, f"Failed at N={N}, k={k}, n={n}: {exp_bound}"
    print("[PASS] Schwartz decay exponent bounds verified.")


if __name__ == "__main__":
    verify_exact_geometry(40)
    verify_numerical_properties()
    verify_schwartz_exponents()
    print("ALL VERIFICATIONS PASSED.")
