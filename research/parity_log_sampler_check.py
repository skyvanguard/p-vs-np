"""Finite checks for the field and small-bias construction in note 48."""

from parity_log_sampler import modulus, multiply, parameters, sample, small_bias


def remainder(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, remainder(a, b)
    return a


def check_field(m):
    f = modulus(m)
    x = 2
    for i in range(1, m + 1):
        x = multiply(x, x, m, f)
        if i <= m // 2:
            assert gcd(x ^ 2, f) == 1
    assert x == 2


if __name__ == "__main__":
    for m in (2, 6, 18):
        check_field(m)
    n, m = 4, 2
    outputs = [small_bias(n, m, a, b) for a in range(1 << m)
               for b in range(1 << m)]
    for mask in range(1, 1 << n):
        signed_sum = sum((-1) ** ((value & mask).bit_count() % 2)
                         for value in outputs)
        assert abs(signed_sum) <= (n - 1) * (1 << m)
    d, m = parameters(10)
    assert sample(10, 0) == 0
    assert 0 <= sample(10, (1 << (2 * d * m)) - 1) < 1 << 10
    print("Fields 2, 6, 18 and all linear masks for n=4 passed.")
