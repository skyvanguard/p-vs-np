"""Expand weighted conjunctions as multilinear polynomials modulo m."""


def conjunction(positive, negative, modulus):
    if modulus < 2:
        raise ValueError("modulus must be at least 2")
    positive, negative = frozenset(positive), frozenset(negative)
    if positive & negative:
        return {}
    polynomial = {positive: 1}
    for variable in negative:
        updated = dict(polynomial)
        for monomial, coefficient in polynomial.items():
            term = monomial | {variable}
            updated[term] = (updated.get(term, 0) - coefficient) % modulus
        polynomial = {term: c for term, c in updated.items() if c}
    return polynomial


def weighted_sum(terms, modulus):
    """Each term is (weight, positive indices, negative indices)."""
    if modulus < 2:
        raise ValueError("modulus must be at least 2")
    result = {}
    for weight, positive, negative in terms:
        for monomial, coefficient in conjunction(positive, negative, modulus).items():
            result[monomial] = (result.get(monomial, 0) + weight * coefficient) % modulus
    return {term: c for term, c in result.items() if c}


def evaluate(polynomial, bits, modulus):
    return sum(c for term, c in polynomial.items()
               if all(bits[i] for i in term)) % modulus
