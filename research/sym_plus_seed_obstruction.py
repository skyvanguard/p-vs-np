"""Finite prefix obstruction for an oblivious sampler's range."""


def forbidden_prefixes(generator, n, seed_length):
    width = seed_length + 2
    if seed_length < 0 or width > n:
        raise ValueError("require 0 <= seed length and seed length + 2 <= n")
    mask = (1 << width) - 1
    return width, frozenset(generator(seed) & mask
                            for seed in range(1 << seed_length))


def accepts(value, width, prefixes):
    return (value & ((1 << width) - 1)) not in prefixes
