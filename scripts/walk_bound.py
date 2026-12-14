"""Exact arithmetic for the four-step estimate in note 089. Python 3.10+."""

from array import array
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, prod

N = 2**23
SCALE = 10**14


def group(q):
    x, seen = 1 % q, set()
    while x not in seen:
        seen.update([x, -x % q])
        x = 2*x % q
    return sorted(seen)


@lru_cache(None)
def direct(q):
    """q times the probability of a four-step return."""
    g = group(q)
    c = Counter((a+b) % q for a in g for b in g)
    return F(q*sum(t*t for t in c.values()), len(g)**4)


def orbit_moment(d, p):
    """Same answer as direct(d*p), grouping 1+g by multiplicative orbit."""
    lifts = {}
    v = 1
    while v % p not in lifts:
        lifts[v % p] = v % d
        lifts[-v % p] = -v % d
        v = 2*v % (p*d)

    # Bring a nonzero p-coordinate to the least representative in its coset.
    normal = {}
    for b in range(1, p):
        if b not in normal:
            for m, k in lifts.items():
                normal[b*m % p] = b, pow(k, -1, d)

    g = group(d*p)
    kernel = {a % d for a in g if a % p == 1}
    groups = [group(d), kernel]
    labels = [{}, {}]
    counts = Counter()
    for a in g:
        i = (a+1) % p
        b, m = normal[i] if i else (0, 1)
        z = (a+1)*m % d
        j = int(i != 0)
        if z not in labels[j]:
            orbit = {z*y % d for y in groups[j]}
            label = (z, len(orbit)*(len(lifts) if i else 1))
            for r in orbit:
                labels[j][r] = label
        counts[b, labels[j][z]] += 1
    return F(p*d, len(g)**2)*sum(F(t*t, sz) for (_, (_, sz)), t in counts.items())


def extend(table, p, fast):
    """For each divisor store its totient and primitive fourth moment."""
    result = table.copy()
    for d, (phi, _) in table.items():
        q = d*p
        total = orbit_moment(d, p) if fast else direct(q)
        primitive = total - sum(x for m, (_, x) in result.items() if q % m == 0)
        assert primitive >= 0
        result[q] = (phi*(p-1), primitive)
    return result


def mass(table):
    return sum(x/phi for d, (phi, x) in table.items() if d > 1)


def small_primes():
    for d in [1, 3, 5, 15, 105, 1155]:
        for p in [13, 17, 23, 31]:
            assert orbit_moment(d, p) == direct(d*p)
    primes = [p for p in range(3, 501, 2) if all(p % j for j in range(2, isqrt(p)+1))]
    assert 2*prod(1-F(1, (p-1)**2) for p in primes)*(1-F(1,500)) > F(131,100)
    table = {1: (1, F(1))}
    for p in primes[:7]:
        table = extend(table, p, False)
    q0 = prod(primes[:7])
    base = F(table[q0][0], q0)*(1-mass(table))
    hits = {}
    for p in primes[7:]:
        best = direct(p)/p
        for q in [15, 105, 1155, 15015, 255255, 4849845]:
            if (p >= 151 and q > 105) or (p > 73 and q > 15015):
                break
            b = {d: v for d, v in table.items() if q % d == 0}
            e = mass(b)
            extra = mass(extend(b, p, True)) - e
            best = min(best, F(b[q][0], q*p)*(1+e+(p-1)*extra))
        hits[p] = best
    lower = base - sum(v for p, v in hits.items() if p <= 37)
    upper = sum(v/(p-1) for p, v in hits.items() if p > 37)
    assert lower > F(22263, 100000) and upper < F(2803, 10**6)
    print("avoidance > 0.22263, weighted hits through 500 < 0.002803")


def size(p, factors):
    n = m = p-1
    while m > 1:
        d = factors[m] or m
        while m % d == 0:
            m //= d
        while n % d == 0 and pow(2, n//d, p) == 1:
            n //= d
    return n if n % 2 == 0 else 2*n


def tail():
    a = array('H', [0]) * (N+1)
    for p in range(2, isqrt(N)+1):
        if not a[p]:
            a[p*p::p] = array('H', [p])*((N-p*p)//p+1)
    total = 0
    for p in range(501, N, 2):
        if a[p]:
            continue
        s = size(p, a)
        if p < 5000:
            assert s == len(group(p))
        # Round each bound upwards to a multiple of 1/SCALE.
        x = (SCALE-1)//(s*(p-1))+1
        y = (SCALE*(s**3+(p-s)**2)-1)//(p*s**3*(p-1))+1
        total += min(x, y)
    assert F(total, SCALE) < F(464, 10**6)
    r = 2**15
    assert F(r, 2*23*(N-1)) + F(2*10+15*7, 20*r) < F(276, 10**6)
    print("medium primes < 0.000464, remaining tail < 0.000276")


if __name__ == "__main__":
    small_primes()
    tail()
