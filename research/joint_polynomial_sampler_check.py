"""Check the finite Fourier identity and joint sampler parameters."""

from joint_polynomial_sampler import joint_parameters, sample_joint


def walsh(values):
    return [sum(value * (-1) ** ((i & mask).bit_count() % 2)
                for i, value in enumerate(values)) for mask in range(len(values))]


if __name__ == "__main__":
    for truth_table in range(256):
        signs = [(-1) ** ((truth_table >> i) & 1) for i in range(8)]
        assert walsh(walsh(signs)) == [8 * x for x in signs]
    for n in (2, 16, 1024, 1000000):
        degree, outputs, m = joint_parameters(n, 2)
        lower = (n - 2).bit_length() + (6 + outputs) * (1 << (degree - 1))
        assert m >= lower
        assert m == 2 or m // 3 < lower
    degree, _, m = joint_parameters(16)
    assert sample_joint(16, 0) == 0
    assert 0 <= sample_joint(16, (1 << (2 * degree * m)) - 1) < 1 << 16
    print("Walsh identities and joint sampler parameters passed.")
