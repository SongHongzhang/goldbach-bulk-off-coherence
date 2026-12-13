"""Integer illustration of note 002. No floating-point convolution."""
from math import isqrt, log
from random import Random

SCALE = 10**6


def prime_weights(n):
    flags = bytearray([1]) * (n + 1)
    flags[0:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            for k in range(p*p, n+1, p):
                flags[k] = 0
    return [round(SCALE * log(k)) if prime and k**3 > n else 0
            for k, prime in enumerate(flags)]


def square(a):
    # Choose the radix above the largest possible coefficient.
    width = ((len(a)*max(a)**2).bit_length() + 7) // 8
    data = b"".join(x.to_bytes(width, "little") for x in a)
    b = (int.from_bytes(data, "little")**2).to_bytes(width*(2*len(a)-1), "little")
    return [int.from_bytes(b[i:i+width], "little") for i in range(0, len(b), width)]


def demo(n):
    assert n % 6 == 0 and n >= 12
    rng = Random(n)
    w = prime_weights(n)
    a = [n*x for x in w]
    b = a.copy()
    for p in range(1, n//2):
        q = n-p
        if w[p] and w[q]:
            if rng.randrange(w[p]+w[q]) >= w[p]:
                p, q = q, p
            b[p] += (n-1)*w[q]
            b[q] = w[q]
    assert sum(a) == sum(b) and all(bool(x) == bool(y) for x, y in zip(a, b))
    orig, model = square(a), square(b)
    for x, conv in [(a, orig), (b, model)]:
        for m in (range(2*n+1) if n <= 600 else (n-2, n, n+2)):
            assert conv[m] == sum(x[i]*x[m-i] for i in range(max(0,m-n), min(m,n)+1))
    unit = (n*SCALE)**2*n
    diff = max(abs(orig[m]-model[m]) for m in range(2*n+1) if m != n)
    print(n, *(f"{x/unit:.8f}" for x in (orig[n], model[n], diff)))


if __name__ == "__main__":
    print("n original/n model/n max_other_change/n")
    for size in (600, 6000, 60000):
        demo(size)
