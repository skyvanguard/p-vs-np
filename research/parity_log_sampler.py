"""Explicit XOR-of-small-bias sampler for low-degree F2 polynomials."""


def parameters(n):
    if n < 2:
        raise ValueError("n must be at least 2")
    u = n.bit_length() - 1
    d = max(1, u - 2 * u.bit_length())
    # Sign error in Viola's theorem is at most 16 alpha^(1/2^(d-1)).
    lower = (n - 2).bit_length() + 6 * (1 << (d - 1))
    m = 2
    while m < lower:
        m *= 3
    return d, m


def modulus(m):
    power = m // 2
    value = power
    while value > 1 and value % 3 == 0:
        value //= 3
    if m < 2 or m % 2 or value != 1:
        raise ValueError("degree must be 2 * 3^j")
    return (1 << m) | (1 << power) | 1


def multiply(a, b, m, polynomial):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & (1 << m):
            a ^= polynomial
    return result


def small_bias(n, m, a, b):
    polynomial = modulus(m)
    if not (0 <= a < 1 << m and 0 <= b < 1 << m):
        raise ValueError("field element out of range")
    value = a
    output = 0
    for i in range(n):
        output |= (value & 1) << i
        value = multiply(value, b, m, polynomial)
    return output


def sample(n, seed):
    d, m = parameters(n)
    return sample_with_parameters(n, seed, d, m)


def sample_with_parameters(n, seed, d, m):
    if not 0 <= seed < 1 << (2 * d * m):
        raise ValueError("seed out of range")
    mask = (1 << m) - 1
    output = 0
    for _ in range(d):
        a, b = seed & mask, (seed >> m) & mask
        output ^= small_bias(n, m, a, b)
        seed >>= 2 * m
    return output
