"""Rational upper certificate for the finite sum in note 001. Python 3.9+."""
from fractions import Fraction
from math import isqrt

B = 2**16
R = 8**3
unseen = [p for p in range(5, B, 2)
          if all(p % k for k in range(3, isqrt(p) + 1, 2))]
product = Fraction(1)
bound = Fraction(0)
for r in range(1, R + 1):
    # Add each prime once, at the first exponent giving residue 1.
    new = {p for p in unseen if (2**r - 1) % p == 0}
    for p in new:
        product *= Fraction(p - 1, p - 2)
    unseen = [p for p in unseen if p not in new]
    large_count = r * (r + 1) // 32
    assert large_count < B - 1
    large_product = Fraction(B - 1, B - 1 - large_count)
    bound += product * large_product / (r * (r + 1))

assert bound < Fraction(31, 24)
assert bound + Fraction(3, 8) < Fraction(5, 3)
print("Finite upper bound < 31/24. With tail < 5/3.")
print("Finite upper bound rounded for display:", format(float(bound), ".10f"))
