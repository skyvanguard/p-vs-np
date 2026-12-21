"""Check rational exponent inequalities in note 46 (not circuit hardness)."""

from fractions import Fraction


def check_budget(eta, delta, sigma):
    assert 0 < eta < sigma * delta
    assert 0 < 2 * delta < 1
    # B/tau is chosen without assuming a numerical value for tau.
    b_over_tau = delta**2 / 4
    assert 0 < b_over_tau < delta**2 / 2
    return b_over_tau


if __name__ == "__main__":
    sigma = Fraction(249, 1000)
    for eta, delta in ((Fraction(1, 10), Fraction(9, 20)),
                       (Fraction(12, 100), Fraction(49, 100))):
        ratio = check_budget(eta, delta, sigma)
        print(f"eta={eta}, delta={delta}, B/tau={ratio}")
    for family, sigma, eta, delta in (
        ("SYM", Fraction(99, 100), Fraction(49, 100), Fraction(499, 1000)),
        ("THR", Fraction(49, 100), Fraction(24, 100), Fraction(499, 1000)),
    ):
        ratio = check_budget(eta, delta, sigma)
        print(f"{family}: eta={eta}, delta={delta}, B/tau={ratio}")
