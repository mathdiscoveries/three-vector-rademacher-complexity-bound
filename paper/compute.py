"""Numerical checks for three-vector-rademacher-complexity-bound.

Most checks use exact rational numbers, exact numbers of Q(sqrt(2)) or
rational intervals. Some use floating point with a tolerance, also where
the name of a check says "exact": `hybrid_n2_exact`, `hybrid_n4_exact` and
the tightness test of the middle band compare within 1e-14, and
`psi_affine_max_exact` is exact on a finite grid at two rational thresholds
and compares within 1e-15 at 2 - sqrt(2). Needs Python 3.10 or later.
"""

# Standard Library
from fractions import Fraction
import math

# First Party
from ouropen_emit import Emitter

# Rigorous rational bracket for sqrt(2):
# 1414213562^2 < 2 * 10^18 < 1414213563^2
SQRT2_LO = Fraction(1414213562, 1000000000)
SQRT2_HI = Fraction(1414213563, 1000000000)

# Coarser Lean bracket used in the paper's hand-checkable endpoint bounds:
SQRT2_PAPER_LO = Fraction(14142, 10000)
SQRT2_PAPER_HI = Fraction(14143, 10000)


class QSqrt2:
    """Exact element p + q * sqrt(2) of Q(sqrt(2))."""

    def __init__(self, p: Fraction | int, q: Fraction | int = 0) -> None:
        self.p = Fraction(p)
        self.q = Fraction(q)

    def __add__(self, other: 'QSqrt2 | Fraction | int') -> 'QSqrt2':
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return QSqrt2(self.p + other.p, self.q + other.q)

    def __radd__(self, other: 'Fraction | int') -> 'QSqrt2':
        return self.__add__(other)

    def __sub__(self, other: 'QSqrt2 | Fraction | int') -> 'QSqrt2':
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return QSqrt2(self.p - other.p, self.q - other.q)

    def __rsub__(self, other: 'Fraction | int') -> 'QSqrt2':
        return QSqrt2(other) - self

    def __neg__(self) -> 'QSqrt2':
        return QSqrt2(-self.p, -self.q)

    def __mul__(self, other: 'QSqrt2 | Fraction | int') -> 'QSqrt2':
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return QSqrt2(
            self.p * other.p + 2 * self.q * other.q,
            self.p * other.q + self.q * other.p,
        )

    def __rmul__(self, other: 'Fraction | int') -> 'QSqrt2':
        return self.__mul__(other)

    def __truediv__(self, other: 'Fraction | int') -> 'QSqrt2':
        d = Fraction(other)
        return QSqrt2(self.p / d, self.q / d)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QSqrt2):
            return False
        return self.p == other.p and self.q == other.q

    def lower_bound(self, s_lo: Fraction, s_hi: Fraction) -> Fraction:
        return self.p + self.q * (s_lo if self.q >= 0 else s_hi)


class Interval:
    """Rigorous closed rational interval [lo, hi]."""

    def __init__(self, lo: Fraction, hi: Fraction | None = None) -> None:
        self.lo = Fraction(lo)
        self.hi = self.lo if hi is None else Fraction(hi)
        if self.lo > self.hi:
            raise ValueError(f'Inverted interval [{self.lo}, {self.hi}]')

    def __add__(self, other: 'Interval | Fraction | int') -> 'Interval':
        o = other if isinstance(other, Interval) else Interval(other)
        return Interval(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, other: 'Fraction | int') -> 'Interval':
        return self.__add__(other)

    def __sub__(self, other: 'Interval | Fraction | int') -> 'Interval':
        o = other if isinstance(other, Interval) else Interval(other)
        return Interval(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other: 'Fraction | int') -> 'Interval':
        return Interval(other) - self

    def __mul__(self, other: 'Interval | Fraction | int') -> 'Interval':
        o = other if isinstance(other, Interval) else Interval(other)
        prods = (
            self.lo * o.lo,
            self.lo * o.hi,
            self.hi * o.lo,
            self.hi * o.hi,
        )
        return Interval(min(prods), max(prods))

    def __rmul__(self, other: 'Fraction | int') -> 'Interval':
        return self.__mul__(other)

    def __truediv__(self, other: 'Interval | Fraction | int') -> 'Interval':
        o = other if isinstance(other, Interval) else Interval(other)
        if o.lo <= 0 <= o.hi:
            raise ValueError('Division by interval containing zero')
        return self * Interval(Fraction(1) / o.hi, Fraction(1) / o.lo)

    def sqr(self) -> 'Interval':
        if self.lo >= 0:
            return Interval(self.lo * self.lo, self.hi * self.hi)
        if self.hi <= 0:
            return Interval(self.hi * self.hi, self.lo * self.lo)
        return Interval(Fraction(0), max(self.lo * self.lo, self.hi * self.hi))


def sqrt_rat_bracket(x: Fraction, scale: int = 10**9) -> tuple[Fraction, Fraction]:
    """Return exact rational [lo, hi] with lo^2 <= x <= hi^2."""
    if x < 0:
        raise ValueError(f'Negative radicand {x}')
    scaled = (x.numerator * scale * scale) // x.denominator
    root = math.isqrt(scaled)
    lo = Fraction(root, scale)
    while lo * lo > x:
        root -= 1
        lo = Fraction(root, scale)
    hi_root = root
    while Fraction(hi_root, scale) ** 2 < x:
        hi_root += 1
    return lo, Fraction(hi_root, scale)


def rad_max_three(v1: list[float], v2: list[float], v3: list[float]) -> float:
    n = len(v1)
    total = 0.0
    for mask in range(1 << n):
        s1 = s2 = s3 = 0.0
        for i in range(n):
            sgn = 1.0 if (mask >> i) & 1 else -1.0
            s1 += sgn * v1[i]
            s2 += sgn * v2[i]
            s3 += sgn * v3[i]
        total += max(s1, s2, s3)
    return total / (1 << n)


def rad_hinge(v: list[float]) -> float:
    n = len(v)
    t_star = 2.0 - math.sqrt(2.0)
    total = 0.0
    for mask in range(1 << n):
        s = sum((1.0 if (mask >> i) & 1 else -1.0) * v[i] for i in range(n))
        total += max(s - t_star, 0.0)
    return total / (1 << n)


def check_psi_affine_max() -> bool:
    """Verify psi_a(y) equals the max of its six affine pieces on a finite grid."""
    t_candidates = [
        Fraction(2) - SQRT2_PAPER_HI,
        Fraction(2) - SQRT2_PAPER_LO,
    ]
    for t in t_candidates:
        for ai in range(0, 21):
            a = Fraction(ai, 20)
            for yi in range(-60, 61):
                y = Fraction(yi, 20)
                psi = (
                    max(a + y - t, Fraction(0))
                    + max(a - y - t, Fraction(0))
                    + max(-a + y - t, Fraction(0))
                    + max(-a - y - t, Fraction(0))
                ) / 4
                pieces = max(
                    Fraction(0),
                    (a - t) / 2,
                    (a + y - t) / 4,
                    (a - y - t) / 4,
                    (y - t) / 2,
                    (-y - t) / 2,
                )
                if psi != pieces:
                    return False
    # Also check in floating point at t* = 2 - sqrt(2):
    t_f = 2.0 - math.sqrt(2.0)
    for ai in range(0, 21):
        a_f = ai / 20.0
        for yi in range(-60, 61):
            y_f = yi / 20.0
            psi_f = 0.25 * (
                max(a_f + y_f - t_f, 0.0)
                + max(a_f - y_f - t_f, 0.0)
                + max(-a_f + y_f - t_f, 0.0)
                + max(-a_f - y_f - t_f, 0.0)
            )
            pieces_f = max(
                0.0,
                0.5 * (a_f - t_f),
                0.25 * (a_f + y_f - t_f),
                0.25 * (a_f - y_f - t_f),
                0.5 * (y_f - t_f),
                0.5 * (-y_f - t_f),
            )
            if abs(psi_f - pieces_f) > 1e-15:
                return False
    return True


def check_low_band() -> tuple[bool, bool, bool]:
    """Verify low-band exact Q(sqrt 2) quadratics, paper endpoints, and interval cover."""
    s = QSqrt2(0, 1)
    t = QSqrt2(2, -1)
    c = QSqrt2(Fraction(-1, 2), Fraction(1, 2))

    # 1. Exact Q(sqrt 2) identities for branchOK_of_scaled(a, m, 3) at 5 points
    #    (degree 2 polynomials -> 3 distinct points already suffice for identity)
    identities_ok = True
    for a in (
        Fraction(3, 10),
        Fraction(2, 5),
        Fraction(1, 2),
        Fraction(3, 5),
        Fraction(31, 50),
    ):
        a_q = QSqrt2(a)
        m = 16 * (a_q + t)
        beta = Fraction(3)
        mA = m * c + beta * (a * a - 1)

        q1 = 3 * (a * a) + 8 * (s - 1) * a + (24 * s - 35)
        q2 = -5 * (a * a) + 8 * (s - 1) * a + (13 - 8 * s)
        q3 = -7 * (a * a) + 8 * (4 * s - 5) * a + (40 * s - 57)

        h0 = mA
        h1 = mA - m * (a_q - t) / 2
        h2 = 64 * beta * mA - 16 * beta * m * (a_q - t) - m * m
        h3 = 16 * beta * mA + 8 * beta * m * t - m * m
        if not (h0 == q1 and h1 == q2 and h2 == 64 * q3 and h3 == 16 * q3):
            identities_ok = False

    # 2. Exact endpoint expressions and rational lower bounds printed in paper
    a0, a1 = Fraction(3, 10), Fraction(31, 50)
    q1_a0 = 3 * (a0 * a0) + 8 * (s - 1) * a0 + (24 * s - 35)
    q2_a0 = -5 * (a0 * a0) + 8 * (s - 1) * a0 + (13 - 8 * s)
    q2_a1 = -5 * (a1 * a1) + 8 * (s - 1) * a1 + (13 - 8 * s)
    q3_a0 = -7 * (a0 * a0) + 8 * (4 * s - 5) * a0 + (40 * s - 57)
    q3_a1 = -7 * (a1 * a1) + 8 * (4 * s - 5) * a1 + (40 * s - 57)

    endpoints_ok = (
        q1_a0 == QSqrt2(Fraction(-3713, 100), Fraction(132, 5))
        and q1_a0.lower_bound(SQRT2_PAPER_LO, SQRT2_PAPER_HI) == Fraction(2561, 12500)
        and q2_a0 == QSqrt2(Fraction(203, 20), Fraction(-28, 5))
        and q2_a0.lower_bound(SQRT2_PAPER_LO, SQRT2_PAPER_HI) == Fraction(13937, 6250)
        and q2_a1 == QSqrt2(Fraction(3059, 500), Fraction(-76, 25))
        and q2_a1.lower_bound(SQRT2_PAPER_LO, SQRT2_PAPER_HI) == Fraction(56829, 31250)
        and q3_a0 == QSqrt2(Fraction(-6963, 100), Fraction(248, 5))
        and q3_a0.lower_bound(SQRT2_PAPER_LO, SQRT2_PAPER_HI) == Fraction(6429, 12500)
        and q3_a1 == QSqrt2(Fraction(-211227, 2500), Fraction(1496, 25))
        and q3_a1.lower_bound(SQRT2_PAPER_LO, SQRT2_PAPER_HI) == Fraction(8433, 62500)
    )

    # 3. Rigorous rational interval cover of original (5)-(8) on [3/10, 31/50]
    s_iv = Interval(SQRT2_LO, SQRT2_HI)
    t_iv = Interval(Fraction(2)) - s_iv
    c_iv = (s_iv - Interval(Fraction(1))) / Fraction(2)
    n_cells = 200
    interval_ok = True
    for i in range(n_cells):
        lo = a0 + (a1 - a0) * i / n_cells
        hi = a0 + (a1 - a0) * (i + 1) / n_cells
        a_iv = Interval(lo, hi)
        b_iv = Interval(Fraction(3)) / (Interval(Fraction(16)) * (a_iv + t_iv))
        A_iv = c_iv + b_iv * (a_iv.sqr() - Interval(Fraction(1)))
        cond5 = A_iv
        cond6 = A_iv - (a_iv - t_iv) / Fraction(2)
        cond7 = Interval(Fraction(64)) * b_iv * (A_iv - (a_iv - t_iv) / Fraction(4)) - Interval(Fraction(1))
        cond8 = Interval(Fraction(16)) * b_iv * (A_iv + t_iv / Fraction(2)) - Interval(Fraction(1))
        if min(cond5.lo, cond6.lo, cond7.lo, cond8.lo) <= 0:
            interval_ok = False
            break
    return identities_ok, endpoints_ok, interval_ok


def check_mid_band() -> tuple[bool, bool]:
    """Verify middle-band [61/100, 21/25] inequalities, and tightness at 1/sqrt(2) in floating point."""
    s_iv = Interval(SQRT2_LO, SQRT2_HI)
    a0, a1 = Fraction(61, 100), Fraction(21, 25)
    n_cells = 200
    interval_ok = True
    for i in range(n_cells):
        lo = a0 + (a1 - a0) * i / n_cells
        hi = a0 + (a1 - a0) * (i + 1) / n_cells
        # r = sqrt(1 - a^2) is decreasing in a on [0, 1]
        r_lo, _ = sqrt_rat_bracket(Fraction(1) - hi * hi)
        _, r_hi = sqrt_rat_bracket(Fraction(1) - lo * lo)
        r_iv = Interval(r_lo, r_hi)
        a_iv = Interval(lo, hi)
        # Verify the three strictly positive reduced forms, q0, q1 and q3 in the
        # theorem branchOK_mid of Basic.lean (the fourth, q2: sqrt(2) - a - r >= 0,
        # is proved algebraically by (a+r)^2 <= 2)
        f0 = Interval(Fraction(4)) * s_iv - Interval(Fraction(4)) - r_iv
        f1 = Interval(Fraction(4)) - r_iv - Interval(Fraction(4)) * a_iv
        f3 = Interval(Fraction(4)) - Interval(Fraction(5)) * r_iv
        if min(f0.lo, f1.lo, f3.lo) <= 0:
            interval_ok = False
            break
    # Tightness within 1e-14 at a = 1/sqrt(2), r = 1/sqrt(2), B = sqrt(2)/8, A = (7*sqrt(2) - 8)/16:
    a_t = 1.0 / math.sqrt(2.0)
    r_t = math.sqrt(1.0 - a_t * a_t)
    t_f = 2.0 - math.sqrt(2.0)
    c_f = (math.sqrt(2.0) - 1.0) / 2.0
    b_t = 1.0 / (8.0 * r_t)
    A_t = c_f - r_t / 8.0
    tight_ok = (
        abs(64.0 * b_t * (A_t - (a_t - t_f) / 4.0) - 1.0) < 1e-14
        and A_t > 0.0
        and A_t > (a_t - t_f) / 2.0
        and 16.0 * b_t * (A_t + t_f / 2.0) > 1.0
    )
    return interval_ok, tight_ok


def check_high_band() -> tuple[bool, bool]:
    """Verify high-band [41/50, 1] factorization identity and interval cover."""
    s = QSqrt2(0, 1)
    t = QSqrt2(2, -1)
    c = QSqrt2(Fraction(-1, 2), Fraction(1, 2))

    # Exact Q(sqrt 2) factorization for (6) and (7) on [41/50, 1]
    factor_ok = True
    for a in (Fraction(41, 50), Fraction(9, 10), Fraction(1)):
        a_q = QSqrt2(a)
        m = 16 * (a_q - t)
        mA = m * c + (a * a - 1)
        h1 = mA - m * (a_q - t) / 2
        h2 = 64 * mA - 16 * m * (a_q - t) - m * m
        factored = (1 - a_q) * (7 * a_q - 17 + 8 * s)
        if not (h1 == factored and h2 == 64 * factored):
            factor_ok = False
    # Second factor at a = 41/50 > 0 using paper lower bracket
    sec_lo = (7 * QSqrt2(Fraction(41, 50)) - 17 + 8 * s).lower_bound(
        SQRT2_PAPER_LO, SQRT2_PAPER_HI
    )
    if sec_lo <= 0:
        factor_ok = False

    # Rigorous interval cover of (5) and (8) across all of [41/50, 1]
    s_iv = Interval(SQRT2_LO, SQRT2_HI)
    t_iv = Interval(Fraction(2)) - s_iv
    c_iv = (s_iv - Interval(Fraction(1))) / Fraction(2)
    a0, a1 = Fraction(41, 50), Fraction(1)
    n_cells = 200
    interval_ok = True
    for i in range(n_cells):
        lo = a0 + (a1 - a0) * i / n_cells
        hi = a0 + (a1 - a0) * (i + 1) / n_cells
        a_iv = Interval(lo, hi)
        b_iv = Interval(Fraction(1)) / (Interval(Fraction(16)) * (a_iv - t_iv))
        A_iv = c_iv + b_iv * (a_iv.sqr() - Interval(Fraction(1)))
        cond5 = A_iv
        cond8 = Interval(Fraction(16)) * b_iv * (A_iv + t_iv / Fraction(2)) - Interval(Fraction(1))
        if min(cond5.lo, cond8.lo) <= 0:
            interval_ok = False
            break
    return factor_ok, interval_ok


def main() -> None:
    e = Emitter()
    c_main = (1.0 + math.sqrt(2.0)) / 2.0
    t_star = 2.0 - math.sqrt(2.0)
    c_star = (math.sqrt(2.0) - 1.0) / 2.0
    inv_sqrt2 = 1.0 / math.sqrt(2.0)

    # Confirm rational sqrt(2) brackets are valid
    e.check(
        "sqrt2_brackets_valid",
        SQRT2_LO**2 < 2 < SQRT2_HI**2
        and SQRT2_PAPER_LO**2 < 2 < SQRT2_PAPER_HI**2,
    )

    # Check exact threshold identity t* + 3 c* = (1 + sqrt(2))/2
    e.check("threshold_identity", abs((t_star + 3.0 * c_star) - c_main) < 1e-15)

    # Check hybrid sharpness triple in R^2 and R^4
    val_n2 = rad_max_three(
        [inv_sqrt2, inv_sqrt2], [inv_sqrt2, -inv_sqrt2], [-1.0, 0.0]
    )
    val_n4 = rad_max_three(
        [inv_sqrt2, inv_sqrt2, 0.0, 0.0],
        [inv_sqrt2, -inv_sqrt2, 0.0, 0.0],
        [-1.0, 0.0, 0.0, 0.0],
    )
    e.check("hybrid_n2_exact", abs(val_n2 - c_main) < 1e-14)
    e.check("hybrid_n4_exact", abs(val_n4 - c_main) < 1e-14)

    # Check simultaneous tightness of radHinge at e_1 and (e_1 + e_2)/sqrt(2)
    h_e1 = rad_hinge([1.0])
    h_diag = rad_hinge([inv_sqrt2, inv_sqrt2])
    e.check("hinge_tight_e1", abs(h_e1 - c_star) < 1e-14)
    e.check("hinge_tight_diag", abs(h_diag - c_star) < 1e-14)

    # Check exact rational spread upper bound at u = 1, q = 9/100, m6 = 15
    spread_bound = (
        Fraction(11903, 50000)
        - Fraction(331, 20000) * (Fraction(3) - 2 * Fraction(9, 100))
        + Fraction(113, 200000) * Fraction(15)
    )
    e.check(
        "spread_bound_strictly_below_c_star",
        spread_bound == Fraction(24983, 125000)
        and spread_bound < Fraction(207, 1000)
        and Fraction(207, 1000) <= (SQRT2_LO - 1) / 2,
    )

    # Check 6-state symmetric non-Rademacher obstruction sqrt(3/2) > (1 + sqrt(2))/2
    s_obs = math.sqrt(1.5)
    e.check("obstruction_exceeds_main", s_obs > c_main)

    # Check 3-state asymmetric mean-zero unit-variance triple attaining sqrt(2)
    asym_rows = (
        (Fraction(2), Fraction(-1), Fraction(-1)),
        (Fraction(-1), Fraction(2), Fraction(-1)),
        (Fraction(-1), Fraction(-1), Fraction(2)),
    )
    asym_means = [sum(row[j] for row in asym_rows) / 3 for j in range(3)]
    asym_vars = [sum(row[j] ** 2 for row in asym_rows) / 6 for j in range(3)]
    # the three rows of maximum 2, divided by sqrt(2), give the mean 2/sqrt(2)
    asym_max = Fraction(sum(max(row) for row in asym_rows), 3)
    asym_obs = math.sqrt(2.0)
    e.check(
        "asym_three_state_exact",
        all(m == 0 for m in asym_means)
        and all(v == 1 for v in asym_vars)
        and asym_max == 2
        and asym_obs > s_obs,
    )

    # Check L2 triangle-perimeter bound 3*sqrt(3)/4
    tri_const = 3.0 * math.sqrt(3.0) / 4.0
    e.check("triangle_exceeds_obstruction", tri_const > s_obs)

    # Verify spread sextic SOS identity at 41 rational test points
    for num in range(-20, 21):
        x = Fraction(num, 5)
        lhs = (
            Fraction(11903, 50000) * x**2
            - Fraction(331, 20000) * x**4
            + Fraction(113, 200000) * x**6
            - (x - Fraction(5857, 10000)) / 2
        )
        rhs = (
            Fraction(113, 200000)
            * (x**3 - Fraction(1900, 113) * x + Fraction(2320, 113)) ** 2
            + Fraction(49, 20000)
            * (x**2 - Fraction(232, 49) * x + Fraction(228, 49)) ** 2
            + Fraction(166951, 276850000)
            * (x - Fraction(271380, 166951)) ** 2
            + Fraction(175031, 3339020000)
        )
        e.check(f"sos_id_{num}", lhs == rhs and lhs > 0)

    # Verify peaked-regime affine maximum representation and all three bands
    e.check("psi_affine_max_exact", check_psi_affine_max())
    low_id_ok, low_ep_ok, low_iv_ok = check_low_band()
    e.check("low_band_quadratic_identities", low_id_ok)
    e.check("low_band_endpoint_bounds", low_ep_ok)
    e.check("low_band_interval_cover", low_iv_ok)
    mid_iv_ok, mid_tight_ok = check_mid_band()
    e.check("mid_band_interval_cover", mid_iv_ok)
    e.check("mid_band_tight_at_inv_sqrt2", mid_tight_ok)
    high_fac_ok, high_iv_ok = check_high_band()
    e.check("high_band_factorization_exact", high_fac_ok)
    e.check("high_band_interval_cover", high_iv_ok)

    e.emit(
        "main_const_6dp",
        f"{c_main:.6f}",
        note="Sharp three-vector Rademacher bound (1 + sqrt(2))/2",
    )
    e.emit(
        "t_star_6dp",
        f"{t_star:.6f}",
        note="Optimal decoupling threshold t* = 2 - sqrt(2)",
    )
    e.emit(
        "hinge_const_6dp",
        f"{c_star:.6f}",
        note="Sharp single-vector shifted-hinge bound (sqrt(2) - 1)/2",
    )
    e.emit(
        "spread_bound_6dp",
        f"{float(spread_bound):.6f}",
        note="Relaxed spread cubic upper bound at u=1, q=9/100",
    )
    e.emit(
        "obstruction_6dp",
        f"{s_obs:.6f}",
        note="6-state symmetric non-Rademacher unit-variance maximum sqrt(3/2)",
    )
    e.emit(
        "asym_obs_6dp",
        f"{asym_obs:.6f}",
        note="3-state asymmetric mean-zero unit-variance maximum sqrt(2)",
    )
    e.emit(
        "triangle_const_4dp",
        f"{tri_const:.4f}",
        note="Pairwise L2 triangle-perimeter bound 3*sqrt(3)/4",
    )
    e.emit(
        "massart_const_4dp",
        f"{math.sqrt(2.0 * math.log(3.0)):.4f}",
        note="Classical Massart finite-class constant sqrt(2 ln 3)",
    )
    e.save()


if __name__ == "__main__":
    main()
