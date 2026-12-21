"""Sample bits jointly fooling O(log n) low-degree F2 polynomials."""

from parity_log_sampler import sample_with_parameters


def joint_parameters(n, c=1):
    if n < 2 or c < 1:
        raise ValueError("n must be at least 2 and c must be positive")
    u = n.bit_length() - 1
    degree = max(1, u - 3 * u.bit_length())
    outputs = c * u
    return degree, outputs, joint_field_degree(n, degree, outputs)


def joint_field_degree(n, degree, outputs):
    if n < 2 or degree < 1 or outputs < 1:
        raise ValueError("positive degree and outputs and n >= 2 required")
    lower = (n - 2).bit_length() + (6 + outputs) * (1 << (degree - 1))
    m = 2
    while m < lower:
        m *= 3
    return m


def sample_joint(n, seed, c=1):
    degree, _, m = joint_parameters(n, c)
    return sample_with_parameters(n, seed, degree, m)
