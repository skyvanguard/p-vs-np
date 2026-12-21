"""Check the prefix distinguisher on small generators."""

from sym_plus_seed_obstruction import accepts, forbidden_prefixes


if __name__ == "__main__":
    for n, s, generator in ((8, 3, lambda z: 37 * z),
                            (6, 2, lambda z: 0),
                            (7, 4, lambda z: z ^ (z << 2))):
        width, prefixes = forbidden_prefixes(generator, n, s)
        assert all(not accepts(generator(z), width, prefixes) for z in range(1 << s))
        accepted = sum(accepts(x, width, prefixes) for x in range(1 << n))
        assert 4 * accepted >= 3 * (1 << n)
    print("Prefix obstruction passed for all finite examples.")
