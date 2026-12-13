"""Lower Darboux sums for the two regions in note 013. No floating point."""

from fractions import Fraction

M = 4000
SCALE = 10**15
ALPHA = Fraction(2499, 10000)
KAPPA = Fraction(2, 5)


def certify():
    assert M % 10 == 0 and 0 < KAPPA < 1 and 0 < ALPHA < Fraction(1, 4)
    d = ALPHA.numerator * M
    k, l = KAPPA.numerator, KAPPA.denominator
    den = l * d**2
    g = []
    for i in range(M + 1):
        j = i * ALPHA.denominator
        g.append(max(d - j, 0) * (l * d - k * j))

    two = three = cells = 0
    for i in range(M // 10, M // 2):
        x = den - g[i]
        assert 0 <= x <= den
        two += SCALE * M * x**2 // (den**2 * (i + 1) * (M - i))
        for j in range(i + 1, (M - i - 1) // 2):
            assert i + 1 + 2 * (j + 1) <= M
            y = x - g[j] + g[i + j]
            assert 0 <= y <= den
            three += SCALE * M * y**2 // (den**2 * (i + 1) * (j + 1) * (M - i - j))
            cells += 1
    a = (1 + KAPPA**2 / 3) / ALPHA
    margin = a * (Fraction(2 * two + three, SCALE) - a)
    print("mesh", M, "triple cells", cells)
    print("lower numerators", two, three, "denominator", SCALE)
    print("a", a, "margin lower bound", margin)
    assert two * 1000 >= 1723 * SCALE
    assert three * 1000 >= 832 * SCALE
    assert margin > Fraction(1, 4)


if __name__ == "__main__":
    certify()
