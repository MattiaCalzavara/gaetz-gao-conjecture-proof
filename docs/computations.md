# Computational checks

The experiments use two descriptions of the polynomials in Gaetz and Gao's Theorem 5. One enumerates the permutations in the defining sum. The other computes the last-value enumerators from Theorem 6 and applies the authors' change of basis. A separate program tests the injection and its inverse directly on finite sets. The universal result is proved in the paper and in Lean. [Gaetz and Gao](https://arxiv.org/pdf/1912.04933) · [Paper](../paper/note.pdf) · [Lean theorem](../GaetzGao.lean)

## Coverage

| Scan | Maximum descent $m$ | Sets $S$ | Products with $i<j$ | Diagonals | Blocks |
|---|---:|---:|---:|---:|---:|
| Direct enumeration | 1–7 | 127 | 2,046 | 769 | 7 |
| Exhaustive recurrence | 1–13 | 8,191 | 548,862 | 98,305 | 39 |
| Targeted recurrence | 14–32 | 494 | 145,217 | 11,932 | 71 |
| Total over distinct sets | 1–32 | 8,685 | 694,079 | 110,237 | |

The direct scan is contained in the exhaustive scan. It counts 595,630 admissible permutations and matches all 769 polynomials coefficient by coefficient. Across the distinct sets, 499,659 strict pairs and 92,868 diagonals have both indices in the interior. Every set has full support on $[m]$, and every tested product difference has nonnegative coefficients.

For each $14\le m\le32$, the targeted scan tests $\{m\}$, all $\{r,m\}$ with $r<m$, the two patterns obtained by choosing the even or the odd positions below $m$ and adjoining $m$, and $[m]$. This gives $m+3$ distinct sets for each maximum. Masks encode $S$ as $\sum_{r\in S}2^{r-1}$. The scans visit maxima in increasing order and then masks in increasing order. The targeted record lists each actual mask. [Direct scan](../results/direct.json) · [Exhaustive scan](../results/exhaustive.json) · [Targeted scan](../results/targeted.json)

For $1\le m\le6$, the injection verifier reconstructs every permutation specified by a prefix pattern and a nonempty tail subset. It checks the inversion formula and the descent at the junction on all 49,489 codes, of which 41,950 are admissible. For $1\le m\le9$, it checks all 81,417 ordered tail pairs in the interior, including 39,053 strict pairs and 42,364 diagonal pairs. It tests the image sizes, the protected minimum, the tail-value sum, preservation of total inversions for identity prefixes, absence of collisions, and recovery by the inverse. [Verifier](../verify_injection.py) · [Injection scan](../results/injection.json)

## Exact arithmetic

For $m\le4$ the direct scan visits every permutation of $[m+k]$ and tests the suffix bound and descent set. For $5\le m\le7$, it chooses the increasing suffix from $[m]$ and tests all $m!$ orders of the remaining values. In both cases, it counts inversions on the actual permutation.

Let $B_t^{(n)}$ count permutations of $[n]$ ending in $t$ with descent set $S\cap[n-1]$, weighted by inversions. Initialize $B_1^{(1)}=1$. Appending $t$ to a standardized prefix contributes $n-t$ inversions. If $n-1\notin S$, sum over last prefix ranks $s<t$. If $n-1\in S$, sum over $s\ge t$. In either case $1\le s\le n-1$. With $b_t=B_t^{(m+1)}$, the change of basis gives

$$
a_k=q^{k(k-1)}\sum_{t=1}^{m-k+1}{m-t\brack k-1}_q\,b_t .
$$

The Gaussian recurrence is $G(n,k)=G(n-1,k)+q^{n-k}G(n-1,k-1)$ with boundary values $1$ and out-of-range values $0$. [Gaetz–Gao, Theorem 6 and the remark following Conjecture 7](https://arxiv.org/pdf/1912.04933#page=7)

The implementation packs coefficient vectors in a base $Q$ that is a power of 256. For the change of basis, $Q>2^{m-1}\sum_t b_t(1)$ bounds every coefficient before shifting. For the product differences it chooses $Q/2>\max_k a_k(1)^2$. If $x,y$ are the two product coefficients in the same degree, the digit $Q/2+x-y$ lies strictly between $0$ and $Q$. Its top bit records whether $x\ge y$. The direct scan also compares the products and sign masks with ordinary coefficientwise arithmetic. [Implementation](../computations.py)

## Reproduction

From the repository root with Python 3.9 or later, run the following commands to recompute the distributed records.

```sh
python3 -B computations.py scan direct --audit
python3 -B computations.py scan exhaustive --audit
python3 -B computations.py scan targeted --audit
python3 -B computations.py scan injection --audit
```

To start in an empty directory or resume a partial run, use `--out`.

```sh
for suite in direct exhaustive targeted injection
do
    python3 -B computations.py scan "$suite" --out replica || exit 1
done
```

Each JSON file records parameters, completed blocks, the next block (`null` on completion), and a SHA-256 checksum. The program writes each checkpoint atomically. On resuming, it checks the checksum, verifies the recorded position, and recomputes the most recent block. The `--audit` option recomputes every saved block. The English records use schema 2. In the three polynomial scans, each `vectors_sha256` hashes the compact JSON rows `[mask,[a_1,...,a_m]]` with one newline per row. Each polynomial is stored in ascending order of degree.

The original runs used CPython 3.14.6 on arm64, one process per suite, and no random seed. Recorded times were 1.33 s for the direct scan, 28.68 s for the exhaustive scan, 127.68 s for the targeted scan, and 0.43 s for the injection check. A second targeted run took 127.47 s and used 38.0 MiB peak resident memory.

## Two checks on the output

For $S=\{2,4\}$ the coefficients of $a_2a_3-a_1a_4$ in degrees 15 through 27 are $(1,6,18,38,62,82,90,81,61,37,17,6,1)$. All other coefficients vanish. With both prefix patterns equal to $1423$, the transfer sends $(\{3\},\{1,2,3,4\})$ to $(\{1,3\},\{1,2,4\})$. The inversion counts change from $(4,18)$ to $(9,13)$.

```sh
python3 -B computations.py case 2 4 --pair 2 3
python3 -B verify_injection.py 9
```

As a negative control, Example 3 of Gaetz and Gao gives a synthetic sequence with a negative product coefficient. With the first index shifted to 1, the expected witness $(i,j,h,c)$ is $(2,3,2,-1)$. [Gaetz–Gao, Example 3](https://arxiv.org/pdf/1912.04933#page=3)

```sh
python3 -B - <<'PY'
from computations import Violation, check_products
x, y = (0, 2), (1, 1, 1)
try:
    check_products([(), x, y, y, x, ()], 0, slow=True)
except Violation as exc:
    witness = tuple(exc.details[k] for k in ("i", "j", "degree", "coefficient"))
    assert witness == (2, 3, 2, -1)
    print(witness)
else:
    raise RuntimeError("Expected a negative coefficient")
PY
```
