"""Finite checks independent of the Lean potential and asymptotic arguments.

Run with Python 3.10+ and no third-party packages. The optimizers use integer
arithmetic. Real-valued bounds and the tabulated curves use floating point.
"""
from fractions import Fraction
from functools import cache
from math import comb, cosh, exp, isclose, log, log2, sqrt


def assignments(q, state):
    """One representative up to permutations of symbols and identical labels."""
    row = []

    def visit(i, seen):
        if i == len(state):
            yield tuple(row)
            return
        first = row[-1] if i and state[i] == state[i - 1] else 0
        for symbol in range(first, min(seen + 1, q)):
            row.append(symbol)
            yield from visit(i + 1, max(seen, symbol + 1))
            row.pop()

    return visit(0, 0)


def qary_max(q, size, n, radius):
    """The state records the remaining number of substitutions for each label."""
    @cache
    def win(t, state):
        if len(state) <= size:
            return True
        if t == 0 or len(state) > size * q**t:
            return False
        if sum(v >= t for v in state) > size:
            return False
        if state[0] == 0:
            return True  # All labels need exact matches and fit in the q^t leaves.
        if t == 1:
            # A positive allowance survives every output. Zero allowances use
            # one of the q remaining bins.
            live = len(state) - state.count(0)
            return state.count(0) <= q * (size - live)
        if t == 2:
            # Let d, u, z be counts with >=2, 1 and 0 substitutions left.
            # For each first symbol b, x_b labels of the u and y_b of the z
            # match. One final round can cover the child iff
            # q*(d+x_b) + (u-x_b)+y_b <= q*size.
            # Place all size-(q-1) items, then fill free slots with unit items.
            z = state.count(0)
            u = state.count(1)
            d = len(state) - z - u
            slots = q * (size - d) - u
            return u <= q * (slots // (q - 1)) and u * (q - 1) + z <= q * slots
        for row in assignments(q, state):
            for b in range(q):
                child = tuple(sorted((v - (a != b) for v, a in zip(state, row)
                                      if v > 0 or a == b), reverse=True))
                if not win(t - 1, child):
                    break
            else:
                return True
        return False

    low, high = size, size + 1
    while win(n, (radius,) * high):
        low, high = high, 2 * high
    while high > low + 1:
        mid = (high + low) // 2
        if win(n, (radius,) * mid):
            low = mid
        else:
            high = mid
    return low


def qary_bound(q, size, n, radius):
    """Minimum of all applicable finite prefix upper bounds."""
    cap = size * q**n
    for j in range(n + 1):
        a = radius - ((n - j) - (n - j) // (size + 1))
        if a >= 0:
            volume = sum(comb(j, k) * (q - 1)**k for k in range(min(a, j) + 1))
            cap = min(cap, size * q**j // volume)
    return cap


def bsc_best(size, m, n, p):
    """Integer likelihood numerators, uniform prior, optimal list at each leaf."""
    bad = p.numerator
    good = p.denominator - bad

    @cache
    def cost(t, weights):
        if t == 0:
            return sum(weights[size:])
        ans = None
        for row in assignments(2, weights):
            total = 0
            for b in range(2):
                child = tuple(sorted((w * (good if a == b else bad)
                                      for w, a in zip(weights, row)), reverse=True))
                total += cost(t - 1, child)
            ans = total if ans is None else min(ans, total)
        return ans

    return Fraction(cost(n, (1,) * m), m * p.denominator**n)


def bsc_bound(size, m, n, p):
    w = 2**(size + 1) - 1
    kappa = log((1 - p) / p) / 2
    zero = log2(cosh(kappa) / cosh(kappa / w))
    best = 0.0
    for j in range(n + 1):
        h = n - j
        pref = exp(-2 * kappa * (sqrt(w * h) + 1)) * 2**(-h * zero) / w
        for k in range(j + 1):
            scale = max(0.0, comb(j, k) - (w - 1) * 2**j / m)
            best = max(best, pref * p**k * (1 - p)**(j - k) * scale)
    return best


def binary_entropy(t):
    return -t * log2(t) - (1 - t) * log2(1 - t)


def qary_values(q, size):
    k = size + 1
    lo, hi = 1.0, float(q)
    for _ in range(100):
        y = (lo + hi) / 2
        if sum(y**i for i in range(k)) < q:
            lo = y
        else:
            hi = y
    y = (lo + hi) / 2
    junction = (q - 1) / (q - 1 + y**k)
    slope = k * log(y) / log(q)

    def hamming(t):
        return 1 - (binary_entropy(t) * log(2) + t * log(q - 1)) / log(q)

    rho = 1 - 1 / k
    assert isclose(hamming(junction), slope * (rho - junction), abs_tol=1e-12)
    point = 0.2
    value = hamming(point) if point <= junction else max(0, slope * (rho - point))
    return y, junction, value


def bsc_values(size, p):
    w = 2**(size + 1) - 1
    kappa = log((1 - p) / p) / 2
    zero = log2(cosh(kappa) / cosh(kappa / w))

    def b(a):
        return log2(cosh(kappa)) - a * log2(cosh(kappa / a))

    lo, hi = float(w), float(w * 2)
    while b(hi) < zero:
        hi *= 2
    for _ in range(90):
        a = (lo + hi) / 2
        if b(a) < zero:
            lo = a
        else:
            hi = a
    a = (lo + hi) / 2
    z = 1 / (1 + exp(2 * kappa / a))
    rate = 1 - binary_entropy(z)
    sphere = z * log2(z / p) + (1 - z) * log2((1 - z) / (1 - p))
    assert a > w and isclose(sphere, zero - (a - 1) * rate, abs_tol=1e-11)
    return zero, a, rate


def main():
    count = 0
    print("QARY   q L n r  maximum  prefix-upper")
    for q, size, nmax in [(3, 1, 4), (4, 1, 3), (5, 2, 3), (7, 3, 2), (3, 2, 3)]:
        for n in range(1, nmax + 1):
            for r in range(n + 1):
                m = qary_max(q, size, n, r)
                upper = qary_bound(q, size, n, r)
                assert m <= upper
                if r == 0:
                    assert m == size * q**n
                if r == n:
                    assert m == size
                if 0 < r < n:
                    print("       ", q, size, n, r, f"{m:7d}   {upper:7d}")
                count += 1
    print("QARY finite checks", count)
    print("BSCL   p L m n  average-miss  prefix-lower")
    count = 0
    for p in (Fraction(1, 9), Fraction(1, 4)):
        for size, m in [(1, 3), (1, 4), (2, 3), (2, 5), (2, 7), (3, 5)]:
            for n in range(4):
                prob = bsc_best(size, m, n, p)
                lower = bsc_bound(size, m, n, float(p))
                assert float(prob) + 1e-13 >= lower
                if n == 0:
                    assert prob == Fraction(m - size, m)
                if (p, size, m, n) == (Fraction(1, 9), 1, 3, 2):
                    assert prob == Fraction(43, 243)
                if n == 2:
                    print("    ", p, size, m, n, f"{str(prob):>10s}    {lower:.8g}")
                count += 1
    print("BSCL finite checks", count)
    print("QARY   q L  y  junction  C(0.2)")
    for q, size in [(3, 1), (4, 1), (5, 2), (7, 3)]:
        print("      ", q, size, *(f"{f:.12f}" for f in qary_values(q, size)))
    print("BSCL   p L  E0  a*  R*")
    for size in (1, 2, 3):
        print("    1/9", size, *(f"{f:.12f}" for f in bsc_values(size, 1 / 9)))
    print("PASS")


if __name__ == "__main__":
    main()
