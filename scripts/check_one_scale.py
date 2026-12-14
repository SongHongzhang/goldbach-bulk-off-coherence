"""Check the rational one-step rule against all subsets on finite examples.

Run with python -B scripts/check_one_scale.py. No floating-point operations.
The cutoffs are test inputs, independent of any real zero or conductor.
"""

from fractions import Fraction
from math import prod

ODD = (3, 5, 7, 11, 13, 17, 19, 23, 29)
SIZE = 1 << len(ODD)
C = Fraction(1, 1152)


def subsets(mask):
    current = mask
    while True:
        yield current
        if current == 0:
            return
        current = (current - 1) & mask


def evaluate(mask, cutoff, extra):
    """Return the exact objective and the cost of every available insertion."""
    support = [2, *extra]
    missing = []
    for i, p in enumerate(ODD):
        (support if mask & (1 << i) else missing).append(p)
    b = prod((1 - Fraction(1, (p - 1) ** 2) for p in missing), start=Fraction(1))
    w = prod(Fraction(p, p - 1) for p in support)
    divisors = [(1, Fraction(1))]
    for p in support:
        divisors += [(d * p, mass / (p - 1)) for d, mass in divisors]
    tail = sum((mass for d, mass in divisors if d > cutoff), Fraction(0))
    value = C / (b * w) + tail / w
    costs = {}
    for p in missing:
        strip = sum((mass for d, mass in divisors if d <= cutoff < p * d), Fraction(0))
        costs[p] = Fraction(p - 1, p) * b * strip
    return value, costs, b * w


def check(cutoff, extra):
    entries = [evaluate(mask, cutoff, extra) for mask in range(SIZE)]
    families = comparisons = interior = ties = 0
    for must in range(SIZE):
        for optional in subsets((SIZE - 1) ^ must):
            families += 1
            current = chosen = must
            prior = Fraction(0)
            for i, p in enumerate(ODD):
                bit = 1 << i
                if not optional & bit:
                    continue
                value, costs, series = entries[current]
                z = costs[p]
                assert prior <= z
                prior = z
                following = current | bit
                assert entries[following][0] - value == (z - C) / ((p - 1) * series)
                if z <= C:
                    chosen = following
                current = following
            best = entries[chosen][0]
            if must != chosen != current:
                interior += 1
            for selection in subsets(optional):
                comparisons += 1
                other = must | selection
                assert best <= entries[other][0]
                if other != chosen and best == entries[other][0]:
                    ties += 1
    assert families == 3 ** len(ODD)
    assert comparisons == 4 ** len(ODD)
    print(cutoff, extra, families, comparisons, interior, ties)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so assertions are active.")
    print("cutoff extra mandatory-optional-families subsets interior ties")
    for x, base in ((1, ()), (6, ()), (30, ()), (210, (101,)),
                    (232 ** 2, ()), (239 ** 2, (101,))):
        check(x, base)
