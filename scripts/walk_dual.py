"""Two exact certificates for the moment problem in note 093. Python 3.10+."""

from fractions import Fraction as F
from math import comb, isqrt, lcm, prod

C = F(1, 1152)
K = F(39, 40)
E = F(47053711, 10**11)

# P(x) = sum A[j] x^j / 10^12.
A = {
    0: 999530269502, 1: 999180626665, 2: 1037057706097,
    3: 1042835539864, 4: 566241288489, 5: 581293207346,
    6: 2478716689421, 7: 2294031283194, 15: 2900869523139,
    16: 12219098691477, 41: 13212070297914, 42: 27469866383410,
    112: 113873733479701,
}

# Positions in units of 1/200000. Weights have an extra common scale below.
ATOMS = [
    (-100000, -48400727061),
    (-84564, 127376914976),
    (-46735, -245738075042),
    (923, 560185465901),
    (49673, -1399425065565),
    (92788, 3690157067596),
    (126824, -9810134562061),
    (151650, 25593941502046),
    (168765, -65094884774691),
    (180096, 160781148251408),
    (187352, -380823440121384),
    (191806, 842122526011104),
    (194229, -1583815002276435),
    (195000, 1025887639184468),
]


def bernstein(coeff):
    """Scaled Bernstein coefficients on [-20/40, 39/40]."""
    n = len(coeff)-1
    row = [coeff[-1]]
    for m in range(1, n+1):
        # Homogeneous Horner step with x=(-20+39*t)/(40*(1+t)).
        c = coeff[n-m]*40**m
        row = [39*b - 20*a + c*comb(m, j)
               for j, (a, b) in enumerate(zip(row+[0], [0]+row))]
    choose = [comb(n, j) for j in range(n+1)]
    scale = lcm(*choose)
    return [v*(scale//k) for v, k in zip(row, choose)], scale*40**n


def certify(row, bound, depth=0):
    """Integer de Casteljau subdivision at the midpoint."""
    if max(map(abs, row)) <= bound:
        return 1, depth
    assert depth < 24 and abs(row[0]) <= bound and abs(row[-1]) <= bound
    n = len(row)-1
    left, right = [], []
    for j in range(n+1):
        left.append(row[0] << (n-j))
        right.append(row[-1] << (n-j))
        row = [a+b for a, b in zip(row, row[1:])]
    l1, d1 = certify(left, bound << n, depth+1)
    l2, d2 = certify(right[::-1], bound << n, depth+1)
    return l1+l2, max(d1, d2)


def upper():
    assert min(A) >= 0 and min(A.values()) >= 0
    den = 10**12
    coeff = [den] + [0]*(max(A)+1)
    for j, a in A.items():
        coeff[j] -= a
        coeff[j+1] += a
    row, scale = bernstein(coeff)
    bound = E * den * scale
    assert bound.denominator == 1
    leaves, depth = certify(row, int(bound))
    cost = 2 + F(sum(A.values()), den)
    assert cost < 182
    assert cost*C + 41*E < F(176995603, 10**9)
    print("upper < 0.176995603, leaves", leaves, "depth", depth)


def lower():
    weight = F(10**10-1, 10**24)
    assert all(-100000 <= x <= 195000 for x, _ in ATOMS)
    assert weight*sum(abs(z) for _, z in ATOMS) <= 41
    for j in range(280):
        num = sum(z*(200000-x)*x**j for x, z in ATOMS)
        assert weight*F(num, 200000**(j+1)) <= C
    assert 41*(1-K)*K**280 < C
    assert 41*F(3, 2)*F(1, 2)**280 < C
    assert 2*C + weight*sum(z for _, z in ATOMS) > F(176995599, 10**9)
    print("lower > 0.176995599")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    upper()
    lower()
    primes = [p for p in range(3, 4001, 2)
              if all(p % j for j in range(2, isqrt(p)+1))]
    base = 2*prod(1-F(1, (p-1)**2) for p in primes)
    assert base*(1-F(1, 3999)) > F(132, 100)
    assert F(176995603, 10**9) + F(182, 10**8) < F(177, 1000)
    print("singular series base > 1.32, local cost < 0.177")
