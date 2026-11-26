"""Exact integer checks for the Gaetz–Gao conjecture using the standard library."""
import argparse
import hashlib
import json
import math
from functools import cache, lru_cache
from itertools import combinations, permutations, zip_longest
from pathlib import Path
from tempfile import NamedTemporaryFile


# Coefficients are stored in ascending degree. The empty tuple represents zero.
def add(p, r):
    if not p or not r:
        return p or r
    return tuple(a + b for a, b in zip_longest(p, r, fillvalue=0))


def shift(p, degree):
    return (0,) * degree + p if p else ()


def school_product(p, r):
    if not p or not r:
        return ()
    result = [0] * (len(p) + len(r) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(r):
                result[i + j] += a * b
    return tuple(result)


@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return ()
    if k == 0 or k == n:
        return (1,)
    return add(gaussian(n - 1, k), shift(gaussian(n - 1, k - 1), n - k))


def pack(p, width):
    """Evaluate a nonnegative coefficient vector at Q = 256**width."""
    return int.from_bytes(b"".join(c.to_bytes(width, "little") for c in p), "little")


def unpack(value, width):
    digits = (value.bit_length() + 8 * width - 1) // (8 * width)
    data = value.to_bytes(width * digits, "little")
    return tuple(int.from_bytes(data[k:k + width], "little")
                 for k in range(0, len(data), width))


@lru_cache(maxsize=4096)
def packed_gaussian(n, k, width):
    return pack(gaussian(n, k), width)


def last_value_counts(m, mask):
    """Theorem 6. Row n imposes the prescribed descents at positions below n."""
    row = [(), (1,)]  # dummy index 0, one permutation of length 1
    for n in range(2, m + 2):
        new = [()] * (n + 1)
        total = ()
        if mask & (1 << (n - 2)):
            for t in range(n - 1, 0, -1):
                total = add(total, row[t])
                new[t] = shift(total, n - t)
        else:
            for t in range(2, n + 1):
                total = add(total, row[t - 1])
                new[t] = shift(total, n - t)
        row = new
    return row[1:m + 1]


def coefficients(m, mask):
    """Apply the change of basis following Conjecture 7 and include both boundary zeros."""
    b = last_value_counts(m, mask)
    # Each Gaussian coefficient has coefficient sum at most 2**(m-1).
    bound = sum(map(sum, b)) * (1 << (m - 1))
    width = max(1, (bound.bit_length() + 7) // 8)
    b_values = [pack(p, width) for p in b]
    a = [()]
    for k in range(1, m + 1):
        total = sum(b_values[t - 1] * packed_gaussian(m - t, k - 1, width)
                    for t in range(1, m - k + 2))
        a.append(shift(unpack(total, width), k * (k - 1)))
    return a + [()]


def descent_mask(pi):
    return sum(1 << r for r in range(len(pi) - 1) if pi[r] > pi[r + 1])


def inversions(pi):
    return sum(x > y for i, x in enumerate(pi) for y in pi[i + 1:])


def mask_values(mask):
    return [r + 1 for r in range(mask.bit_length()) if mask & (1 << r)]


def possible_permutations(m, k):
    values = range(1, m + k + 1)
    if m <= 4:
        # Enumerate every permutation and check the positions of the large values.
        for pi in permutations(values):
            if max(pi[m:]) <= m:
                yield pi
    else:
        # The suffix is increasing when the last descent is at m. For each allowed
        # set of suffix values, enumerate the m! orders of the remaining values.
        for tail in combinations(range(1, m + 1), k):
            rest = [v for v in values if v not in tail]
            for prefix in permutations(rest):
                yield prefix + tail


def direct_table(m):
    first = 1 << (m - 1)
    table = {mask: [()] for mask in range(first, 2 * first)}
    accepted = 0
    for k in range(1, m + 1):
        hist = {mask: [] for mask in table}
        for pi in possible_permutations(m, k):
            mask = descent_mask(pi)
            if mask not in hist:
                continue
            d = inversions(pi)
            row = hist[mask]
            if len(row) <= d:
                row.extend([0] * (d + 1 - len(row)))
            row[d] += 1
            accepted += 1
        for mask, row in hist.items():
            table[mask].append(tuple(row))
    for row in table.values():
        row.append(())
    return table, accepted


class Violation(Exception):
    def __init__(self, **details):
        self.details = details
        super().__init__(str(details))


def check_products(a, mask, slow=False):
    m = len(a) - 2
    if any(a[0]) or any(a[-1]) or any(not any(p) or min(p) < 0 for p in a[1:-1]):
        raise Violation(S=mask_values(mask), reason="invalid support or coefficients",
                        support=[k for k, p in enumerate(a) if any(p)])
    # Each product coefficient is at most mass**2. A guard bit in each
    # digit of 8*width bits records the sign of the coefficient difference.
    mass = max(map(sum, a))
    width = ((mass * mass).bit_length() + 1 + 7) // 8
    bits = 8 * width
    base = 1 << bits
    digits = 2 * max(map(len, a)) - 1
    guards = ((base ** digits - 1) // (base - 1)) * (base // 2)
    encoded = [pack(p, width) for p in a]
    strict = diagonal = strict_inner = diagonal_inner = 0
    for i in range(1, m + 1):
        for j in range(i, m + 1):
            left = encoded[i] * encoded[j]
            right = encoded[i - 1] * encoded[j + 1]
            negative = guards & ~(guards + left - right)
            if slow:
                p = school_product(a[i], a[j])
                r = school_product(a[i - 1], a[j + 1])
                if unpack(left, width) != p or unpack(right, width) != r:
                    raise ArithmeticError(f"Convolutions disagree: mask={mask}, {i=}, {j=}")
                explicit_signs = sum(1 << (bits * (h + 1) - 1)
                                     for h, (x, y) in enumerate(zip_longest(p, r, fillvalue=0))
                                     if x < y)
                if negative != explicit_signs:
                    raise ArithmeticError(f"Signs disagree: mask={mask}, {i=}, {j=}")
            if negative:
                degree = ((negative & -negative).bit_length() - 1) // bits
                digit_mask = base - 1
                c1 = (left >> (bits * degree)) & digit_mask
                c2 = (right >> (bits * degree)) & digit_mask
                raise Violation(S=mask_values(mask), i=i, j=j, degree=degree,
                                coefficient=c1 - c2, inner_product=c1, outer_product=c2)
            if i < j:
                strict += 1
                strict_inner += i > 1 and j < m
            else:
                diagonal += 1
                diagonal_inner += i > 1 and j < m
    return dict(strict=strict, diagonal=diagonal, strict_interior=strict_inner,
                diagonal_interior=diagonal_inner)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def targeted_masks(m):
    high = 1 << (m - 1)
    masks = {high, (1 << m) - 1}
    masks.update(high | (1 << r) for r in range(m - 1))
    for first in (0, 1):
        masks.add(high | sum(1 << r for r in range(first, m - 1, 2)))
    return sorted(masks)


# Targeted blocks use offsets into the sorted list of masks.
# Each record includes the masks in that block.
SUITES = {
    "direct": (1, 7, 256, "all masks, cross-checked by permutation enumeration"),
    "exhaustive": (1, 13, 256, "all masks"),
    "targeted": (14, 32, 8, "singletons, pairs, two alternating interior patterns, full set"),
    "injection": (1, 9, 1, "all interior tail pairs for each m"),
}


def plan(suite):
    start, stop, size, _ = SUITES[suite]
    blocks = []
    for m in range(start, stop + 1):
        if suite == "injection":
            blocks.append((m, 0, ()))
            continue
        masks = targeted_masks(m) if suite == "targeted" else range(1 << (m - 1), 1 << m)
        for offset in range(0, len(masks), size):
            blocks.append((m, offset, masks[offset:offset + size]))
    return blocks


def block_position(block):
    m, offset, masks = block
    pos = dict(m=m, start_index=offset, stop_index=offset + len(masks))
    if masks:
        pos.update(first_mask=masks[0], last_mask=masks[-1])
    return pos


def compute_block(suite, block):
    m, _, masks = block
    result = block_position(block)
    if suite == "injection":
        from verify_injection import verify
        return dict(m=m, **verify(m))
    if suite == "direct":
        direct, accepted = direct_table(m)
        result["admissible_permutations"] = accepted
        result["coefficients_by_mask"] = {}
    if suite == "targeted":
        result["masks"] = list(masks)
    digest = hashlib.sha256()
    result.update(sets=len(masks), full_support=0, negative=0,
                  strict=0, diagonal=0, strict_interior=0, diagonal_interior=0)
    for mask in masks:
        a = coefficients(m, mask)
        if suite == "direct":
            if a != direct[mask]:
                raise ArithmeticError(f"Disagreement with the definition for S={mask_values(mask)}")
            result["coefficients_by_mask"][str(mask)] = a[1:-1]
        if mask == 1 << (m - 1):
            for k in range(1, m + 1):
                if a[k] != shift(gaussian(m, k), k * k):
                    raise ArithmeticError(f"Single-descent formula failed for {m=}, {k=}")
        for key, count in check_products(a, mask, slow=(suite == "direct")).items():
            result[key] += count
        result["full_support"] += 1
        digest.update(canonical([mask, a[1:-1]]) + b"\n")
    result["vectors_sha256"] = digest.hexdigest()
    return result


def atomic_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(mode="w", dir=path.parent, delete=False, encoding="utf8") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
        f.write("\n")
        temp = Path(f.name)
    temp.replace(path)


def run(suite, out, audit):
    blocks = plan(suite)
    low, high, block_size, kind = SUITES[suite]
    order = ("increasing m, i and j, then A and B in lexicographic order"
             if suite == "injection" else "increasing m, then increasing mask")
    params = dict(schema=2, suite=suite, min_m=low, max_m=high, block_size=block_size,
                  selection=kind, order=order, seed=None)
    path = out / (suite + ".json")

    def next_position(n):
        if n == len(blocks):
            return None
        return {"m": blocks[n][0]} if suite == "injection" else block_position(blocks[n])

    def save(completed):
        doc = dict(parameters=params, blocks=completed, next_block=next_position(len(completed)))
        doc["record_sha256"] = hashlib.sha256(canonical(doc)).hexdigest()
        atomic_json(path, doc)

    completed = []
    if path.exists():
        doc = json.loads(path.read_text(encoding="utf8"))
        checksum = doc.pop("record_sha256")
        if hashlib.sha256(canonical(doc)).hexdigest() != checksum or doc["parameters"] != params:
            raise ValueError(f"Record checksum or parameters disagree: {path}")
        completed = doc["blocks"]
        if len(completed) > len(blocks) or doc["next_block"] != next_position(len(completed)):
            raise ValueError(f"Invalid resume position: {path}")
        for k, record in enumerate(completed):
            if any(record.get(key) != val for key, val in next_position(k).items()):
                raise ValueError(f"Out-of-order block in {path}, index {k}")
    elif audit:
        raise FileNotFoundError(path)
    else:
        save(completed)

    # On resume, recompute the last saved block. With --audit, recompute
    # every saved block. Canonical JSON compares tuples and lists identically.
    start = 0 if audit else max(0, len(completed) - 1)
    for k in range(start, len(completed)):
        if canonical(compute_block(suite, blocks[k])) != canonical(completed[k]):
            raise ArithmeticError(f"Could not reproduce block {k}: {path}")
    if audit:
        print(f"{suite}: reproduced {len(completed)}/{len(blocks)} blocks, next block {next_position(len(completed))}")
        return
    for k in range(len(completed), len(blocks)):
        try:
            record = compute_block(suite, blocks[k])
        except Violation as exc:
            atomic_json(out / "violation.json", dict(suite=suite, block=k, **exc.details))
            raise
        completed.append(record)
        save(completed)
        print(f"{suite}: block {k + 1}/{len(blocks)}, m={record['m']}", flush=True)
    print(f"{suite}: complete ({path})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    scan = commands.add_parser("scan")
    scan.add_argument("suite", choices=SUITES)
    scan.add_argument("--out", type=Path, default=Path(__file__).resolve().parent / "results")
    scan.add_argument("--audit", action="store_true", help="recompute all saved blocks")
    case = commands.add_parser("case", help="print a_1,...,a_m and optionally a product difference")
    case.add_argument("S", nargs="+", type=int)
    case.add_argument("--pair", nargs=2, type=int, metavar=("I", "J"))
    args = parser.parse_args()
    if args.command == "scan":
        run(args.suite, args.out, args.audit)
        return
    if min(args.S) < 1:
        parser.error("Descent positions must be positive")
    m = max(args.S)
    mask = sum(1 << (r - 1) for r in set(args.S))
    a = coefficients(m, mask)
    obj = dict(S=mask_values(mask), a=a[1:-1], checks=check_products(a, mask))
    if args.pair:
        i, j = args.pair
        if not 1 <= i <= j <= m:
            parser.error("Required indices: 1 <= i <= j <= m")
        left = school_product(a[i], a[j])
        right = school_product(a[i - 1], a[j + 1])
        obj["pair"] = [i, j]
        obj["difference"] = [x - y for x, y in zip_longest(left, right, fillvalue=0)]
    print(json.dumps(obj, ensure_ascii=False))


if __name__ == "__main__":
    main()
