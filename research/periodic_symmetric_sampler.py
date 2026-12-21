"""Sampler for periodic symmetric functions of low-width conjunctions."""

from parity_log_sampler import parameters, sample_with_parameters


def periodic_parameters(n, r):
    if r < 1:
        raise ValueError("r must be positive")
    degree, _ = parameters(n)
    width = degree // (1 << (r - 1))
    # Reserve enough sign accuracy for all Fourier characters on r bits.
    lower = (n - 2).bit_length() + (6 + r) * (1 << (degree - 1))
    m = 2
    while m < lower:
        m *= 3
    return width, degree, m


def sample_periodic(n, r, seed):
    _, degree, m = periodic_parameters(n, r)
    return sample_with_parameters(n, seed, degree, m)
