"""Exact rational certificates for note 099. Python 3.10 or later."""

from fractions import Fraction as F
from math import comb, factorial, lcm
from walk_dual import certify

A = {
    0: 999921462, 1: 1000816177, 2: 1008130231, 3: 981699169,
    4: 871158011, 5: 1066751070, 6: 1652682133, 7: 1231760584,
    12: 4922967986, 13: 5012310221, 29: 25829839125,
}


def exponential():
    s, lam, k = F(6, 5), F(3439, 1000), F(177, 200)
    lo = sum(s**i / factorial(i) for i in range(13))
    hi = lo + s**13 / factorial(13) / (1-s/14)
    assert hi < F(33202, 10000) and 1/lo < F(3012, 10000)
    p = [1, F(457, 1000), F(4, 100), F(14, 10000)]
    assert sum(p[1:]) < F(1, 2)
    first = [sum(2*p[j]*s**(2*i-j)/factorial(2*i-j)
                 for j in range(min(2*i+1, 4))) for i in range(3)]
    total = F(33202, 10000)*sum(p) + F(3012, 10000)*sum(
        (-1)**i*c for i, c in enumerate(p))
    major = first + [total-sum(first)]
    assert major == [2, F(26168, 10000), F(496992, 10**6), F(363736, 10**7)]
    gap = [lam*sum(p[j]*comb(j, i)*2**i*(-1)**(j-i)
                   for j in range(i, 4))-major[i] for i in range(4)]
    assert gap[0] > 0 and gap[1] > -gap[2] > 0 and gap[3] > 0
    assert lam**4/2 < F(69936, 1000) < sum(
        (4*s*k)**i/factorial(i) for i in range(14))
    print("transfer gap coefficients", gap)


def remainder():
    assert min(A) >= 0 and min(A.values()) > 0
    den = 10**9
    n = max(A)+1
    coeff = [den]+[0]*n
    for j, a in A.items():
        coeff[j] -= a
        coeff[j+1] += a
    # 200^n (1+t)^n F((-100+177 t)/(200(1+t))).
    row = [coeff[-1]]
    for m in range(1, n+1):
        row = [177*b-100*a+coeff[n-m]*200**m*comb(m, j)
               for j, (a, b) in enumerate(zip(row+[0], [0]+row))]
    choose = [comb(n, j) for j in range(n+1)]
    scale = lcm(*choose)
    row = [v*(scale//k) for v, k in zip(row, choose)]
    error = F(10245, 10**8)
    bound = error*scale*den*200**n
    assert bound.denominator == 1
    leaves, depth = certify(row, int(bound))
    cost = 2 + F(sum(A.values()), den)
    assert cost < F(4658, 100)
    assert cost*(F(1, 1152)+F(1, 10**8)) + 41*error < F(447, 10000)
    assert F(132, 100)-F(447, 10000) > F(1275, 1000)
    print("leaves", leaves, "depth", depth, "cost", cost, "deficit < 0.0447")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    exponential()
    remainder()
