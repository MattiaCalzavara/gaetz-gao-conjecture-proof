# A Combinatorial Proof of the Gaetz–Gao Conjecture on Strong $q$-Log-Concavity

**Mattia Calzavara** · **MSC 2020** 05A05, 05A15, 05A30

[Project website](https://mattiacalzavara.github.io/gaetz-gao-conjecture-proof/) · [Read the paper (PDF)](paper/note.pdf) · [LaTeX source](paper/note.tex) · [Formal theorem](GaetzGao.lean)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24584345.svg)](https://doi.org/10.5281/zenodo.24584345)

For a finite nonempty descent set $S$ with maximum $m$, let $a_k(S;q)$ be the inversion generating polynomial of the permutations of $[m+k]$ with descent set $S$ and all $k$ largest values among the first $m$ entries. The paper proves that these polynomials have support $1\le k\le m$ and that, for every $1\le i\le j$,

$$
a_i a_j-a_{i-1}a_{j+1}\in\mathbb Z_{\ge0}[q].
$$

The proof encodes a permutation by its standardized prefix and its increasing tail. Holding the smallest value of the longer tail fixed makes it possible to transfer a value between tails while preserving both descent sets and the total inversion number. This proves Conjecture 7 and includes the diagonal inequalities. [Original conjecture and coefficient definition](https://arxiv.org/abs/1912.04933v2)

## Verify the theorem

Run these commands at the repository root with Lean's toolchain manager (Elan) and Lake available. The project pins Lean 4.36.0 and uses its standard library.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v GaetzGao
lake env leanchecker --fresh -v GaetzGao
```

The audit prints the statement of `GaetzGao.conjecture7` and the axioms used by it and its principal lemmas. The main theorem depends on `propext`, `Classical.choice`, and `Quot.sound`. The transcript includes the source hashes and the output of a clean build. [Audit source](Audit.lean) · [Verification transcript](results/lean-verification.txt)

## Build the manuscript

With a standard TeX Live distribution, run the following at the repository root. The references are included in the LaTeX source.

```sh
latexmk -cd -pdf -interaction=nonstopmode -halt-on-error paper/note.tex
```

## Reproduce the computations

The Python scripts require Python 3.9 or later and use only the standard library. For example, the first command prints the polynomials for $S=\{2,4\}$ and the difference $a_2a_3-a_1a_4$. The second recomputes the recorded tail-transfer checks.

```sh
python3 -B computations.py case 2 4 --pair 2 3
python3 -B computations.py scan injection --audit
```

All descent sets through $m=13$ and selected families for $14\le m\le32$ were checked coefficient by coefficient. The computational notes record coverage, algorithms, and commands for all four data files. [Computational notes](docs/computations.md) · [Data](results)

## Authorship and license

The paper discloses the use of OpenAI's Codex in developing the proof, implementing the experiments and the Lean formalization, and drafting the text. The repository carries the MIT license. [License](LICENSE)
