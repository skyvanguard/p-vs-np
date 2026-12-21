"""Counterexample to learning a witness circuit by memorizing counterexamples."""


def run(n):
    # V(x,w) means w=x. The circuit initially outputs zero.
    memorized = {}
    corrections = 0
    while True:
        failure = next((x for x in range(1 << n)
                        if memorized.get(x, 0) != x), None)
        if failure is None:
            return corrections
        # A valid counterexample includes the witness w=x.
        memorized[failure] = failure
        corrections += 1


if __name__ == "__main__":
    for n in range(1, 9):
        count = run(n)
        assert count == (1 << n) - 1
        print(f"n={n}: {count} corrections")
