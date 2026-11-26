"""Check the encoding and transfer lemmas directly on permutations and tail pairs."""
import argparse
import json
from itertools import combinations, permutations


def profile(first, second, d, m):
    """Count first+d minus second cumulatively after setting aside min(second)."""
    shifted = {v + d for v in first}
    active = second - {min(second)}
    balance = 0
    values = []
    for t in range(1, m + d + 1):
        balance += (t in shifted) - (t in active)
        if t >= d:
            values.append(balance)
    return values


def transfer(a, b, d, m):
    values = profile(a, b, d, m)
    last = len(values) - 1 - values[::-1].index(max(values))
    e = d + last + 1
    return a | {e - d}, b - {e}


def inverse(c, other, d, m):
    values = profile(c, other, d, m)
    e = d + values.index(max(values))
    return c - {e - d}, other | {e}


def permutation(sigma, tail):
    prefix_values = [x for x in range(1, len(sigma) + len(tail) + 1) if x not in tail]
    return tuple(prefix_values[r - 1] for r in sigma) + tuple(sorted(tail))


def inv(pi):
    return sum(pi[i] > pi[j] for j in range(len(pi)) for i in range(j))


def descents(pi):
    return {i for i in range(1, len(pi)) if pi[i - 1] > pi[i]}


def verify(m):
    ground = tuple(range(1, m + 1))
    groups = [[frozenset(t) for t in combinations(ground, k)] for k in range(m + 1)]
    # Every tail is admissible for the identity prefix. Count inversions
    # on the reconstructed permutations when checking each transfer.
    weights = {tail: inv(permutation(ground, tail)) for group in groups[1:] for tail in group}
    encodings = admissible = 0
    if m <= 6:
        for sigma in permutations(ground):
            prefix_descents = descents(sigma)
            prefix_inv = inv(sigma)
            for tail, identity_weight in weights.items():
                pi = permutation(sigma, tail)
                expected_descents = prefix_descents | ({m} if min(tail) <= sigma[-1] else set())
                k = len(tail)
                formula = k * m + k * (k + 1) // 2 - sum(tail)
                if descents(pi) != expected_descents or inv(pi) != prefix_inv + formula or formula != identity_weight:
                    raise ArithmeticError(f"Encoding mismatch: {m=}, {sigma=}, {tail=}")
                encodings += 1
                admissible += m in expected_descents

    strict = diagonal = 0
    for i in range(2, m):
        for j in range(i, m):
            seen = set()
            d = j - i + 1
            for a in groups[i - 1]:
                for b in groups[j + 1]:
                    c, other = transfer(a, b, d, m)
                    if (c not in weights or other not in weights or len(c) != i or len(other) != j
                            or not a < c or min(b) != min(other)
                            or sum(c) + sum(other) != sum(a) + sum(b) - d
                            or weights[c] + weights[other] != weights[a] + weights[b]):
                        raise ArithmeticError(f"Invalid transfer: {m=}, {i=}, {j=}, {a=}, {b=}")
                    if (c, other) in seen or inverse(c, other, d, m) != (a, b):
                        raise ArithmeticError(f"Collision or inverse mismatch: {m=}, {i=}, {j=}, {a=}, {b=}")
                    seen.add((c, other))
            if i < j:
                strict += len(seen)
            else:
                diagonal += len(seen)
    return dict(encodings=encodings, admissible_encodings=admissible,
                strict_pairs=strict, diagonal_pairs=diagonal)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    args = parser.parse_args()
    if args.m < 1:
        parser.error("m must be positive")
    print(json.dumps(dict(m=args.m, **verify(args.m))))
