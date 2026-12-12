# A Query Lower Bound for Computing One Vector of Approximate XOS Median Prices

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25121768.svg)](https://doi.org/10.5281/zenodo.25121768)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.1-4B5563)](lean/lean-toolchain)

**Research note.** Even with unlimited independent samples, a pricing algorithm may need $2^{\Omega(\sqrt m)}$ valuation queries to find **one** approximate median price vector for $m$ goods. Two independent buyers suffice: the first has additive values and the second has a monotone XOS valuation, a maximum of additive valuations. Both distributions are generic.

[Paper PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof in English](paper/proof.md) · [中文概要](paper/proof.zh-CN.md) · [Formal proof guide](AUDIT.md)

## The result

Fix $\varepsilon = 10^{-6}$. A nonnegative price vector $p$ passes if, on a fresh draw of the two buyers in order, every item sells with probability at most $1/2+\varepsilon$ and every positively priced item sells with probability at least $1/2-\varepsilon$.

For every sufficiently large $d$ there is a family with $m=4{,}000{,}000d(d+1)$ goods. A randomized algorithm that passes with probability at least $2/3$ on **each** instance needs a worst-case query cap of at least $2^{\lfloor\sqrt m/C\rfloor}$ for some absolute $C>0$.

The algorithm may reuse any sampled valuation through an opaque handle. Each query returns either a bundle value together with a supporting additive clause or an optimal demand bundle. Drawing samples and computation between queries are free. The bound counts queries across all handles, not the number of samples. It does not apply to algorithms given an explicit valuation table or distribution formula at no charge.

## Why a fixed vector matters

The construction hides a Lipschitz map of a cube in the second buyer's values. Each query requires at most $d+1$ evaluations of the map. Conversely, the prices of just one copy per group in the first block decode an approximate fixed point with sup-norm error at most $0.003388<1/88$.

This addresses the **single-vector interpretation** of the computational question in [Dütting et al., FOCS 2024, §§II, IV.E](https://doi.org/10.1109/FOCS61266.2024.00081) ([full version](https://arxiv.org/abs/2409.11091)). It does not rule out prices whose sale probabilities are calibrated only after averaging over a distribution of price vectors, as in [Rubinstein and Singla, §2.2](https://arxiv.org/pdf/2610.17517#page=6). It is not a welfare or one-sample impossibility result.

## What was checked

- [Main theorem](lean/Summary.lean): `Median.Adaptive.fixed_vector_lower` proves the reduction conditional on [`PaperAFP`](lean/Actual.lean). The point-query lower bound is a published external result, [Babichenko, Corollary 1](https://arxiv.org/pdf/1306.6686#page=15), not a new Lean axiom or a theorem reproved here.
- [Verification](verification/kernel.json): 31 modules compiled from source; [229 axiom reports](verification/kernel.log) use only `propext`, `Classical.choice` and `Quot.sound`.
- [Independent exact checks](verification/stress.py): 557,056 supporting-clause comparisons, 91,648 demand queries, 259,384 shift vectors and 180 sale identities. These [finite checks](verification/stress.log) do not prove the asymptotic bound.

## Reproduce

Use Bash, Git, Python 3.10 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the repository root:

```bash
(cd lean && lake exe cache get)
bash verification/verify.sh
```

With an existing Mathlib checkout at the [pinned revision](lean/lake-manifest.json), run `bash verification/verify.sh /absolute/path/to/prebuilt/mathlib4` instead. The script uses a fresh build directory, compares both logs with the archived results and saves new logs under `verification/rerun/`. For the paper, run `(cd paper && pdflatex main.tex && pdflatex main.tex)`. Check the original distribution with `sha256sum -c SHA256SUMS` before regenerating files.

[Machine-readable result](RESULT.json) · [File checksums](SHA256SUMS) · [Citation](CITATION.cff) · [License](LICENSE)

The mathematical exploration, proof drafting and formalization were AI-assisted. This note has not been peer reviewed and makes no claim of priority.
