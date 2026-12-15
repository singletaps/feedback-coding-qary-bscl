# Fixed-Length Feedback Coding: $q$-ary List-Decoding Capacity ($q \ge 2L+1$) and BSC Fixed-List Reliability Function

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25229881.svg)](https://doi.org/10.5281/zenodo.25229881)
[![Verify Lean 4 Formalization & Small-Case Checks](https://github.com/singletaps/feedback-coding-qary-bscl/actions/workflows/ci.yml/badge.svg)](https://github.com/singletaps/feedback-coding-qary-bscl/actions/workflows/ci.yml)

Two self-contained Lean 4 developments on fixed-length channel coding with strict causal noiseless output feedback, extending our earlier binary formalizations ([`bsc-feedback-reliability`](https://github.com/singletaps/bsc-feedback-reliability) · [DOI: 10.5281/zenodo.25222511](https://doi.org/10.5281/zenodo.25222511) and [`feedback-list-decoding`](https://github.com/singletaps/feedback-list-decoding) · [DOI: 10.5281/zenodo.25222518](https://doi.org/10.5281/zenodo.25222518)). See the [Chinese mathematical report (`研究说明.md`)](研究说明.md) for full derivations, proof outlines, parameter restrictions, and literature comparison.

## Main Results

### 1. `G5.Qary` — Exact $q$-ary Adversarial Feedback List-Decoding Capacity ($q \ge 2L+1$)

Let $K = L + 1$ be the first forbidden list size, $\rho = 1 - 1/K$, and let $M_{q,L}(n, e)$ denote the maximum message count of a deterministic fixed-length causal-feedback code over a $q$-ary alphabet guaranteeing that every received word lists all messages with at most $\lfloor en \rfloor$ substitutions inside a list of size at most $L$. For every fixed $L \ge 1$ and $q \ge 2L + 1$, let $y > 1$ be the unique root of $\sum_{i=0}^{K-1} y^i = q$, $e_* = \frac{q-1}{q-1+y^K}$, and $\lambda_* = K \ln y$. Then:

$$
C_{q,L}(e)
= \lim_{n \to \infty} \frac{\ln M_{q,L}(n, e)}{n \ln q}
= \begin{cases}
1 - H_q(e), & 0 \le e \le e_*, \\
(\rho - e)\lambda_* / \ln q, & e_* < e < \rho, \\
0, & e \ge \rho.
\end{cases}
$$

In particular, setting **$L = 1$** ($y = q - 1$, $e_* = 1/q$) proves the complete **non-binary unique-decoding feedback capacity curve** for every $q \ge 3$ (`G5.Qary.exact_unique_decoding`):

$$
C_q(e)
= \begin{cases}
1 - H_q(e), & 0 \le e \le 1/q, \\
(1 - 2e)\log_q(q - 1), & 1/q < e < 1/2, \\
0, & e \ge 1/2,
\end{cases}
$$

closing the low-error-fraction gap for non-binary full-feedback channels noted in [Ruzomberka et al. (2023, p. 7)](https://arxiv.org/pdf/2305.14541#page=7) and [Ruzomberka et al. (2025/2026, p. 2)](https://arxiv.org/pdf/2511.04088#page=2). The regime $q < 2L + 1$ for general list size $L \ge 2$ remains outside the scope of this theorem.

### 2. `G5.BSCL` — Exact BSC Fixed-List Feedback Reliability Function (Average = Maximal)

For $\mathrm{BSC}(p)$ with $0 < p < 1/2$, fixed list size $L \ge 1$, $W = 2^{L+1} - 1$, $m_n = \lceil 2^{nR} \rceil$, and any positive rate $0 < R < C(p) = 1 - h_2(p)$, the average miss-probability exponent (`G5.BSCL.exact_bscl_reliability`) and the worst-case (maximal) miss-probability exponent (`G5.BSCL.exact_bscl_maximal`) coincide and equal the straight-line / sphere-packing lower envelope:

$$
\begin{aligned}
E_{\mathrm{av}, L}(R, p)
= E_{\max, L}(R, p)
&= \inf_{R / C(p) \le t \le 1} \bigl[(1 - t)\, E_{0,L}(p) + t\, S_p(R / t)\bigr] \\
&= \sup_{a \ge 1} \bigl[\min\{E_{0,L}(p), B_p(a)\} - (a - 1)R\bigr],
\end{aligned}
$$

with a single unique transition parameter $a_* > W$ (`G5.BSCL.exact_bscl_piecewise`) and a sharpened $1/W$ finite-blocklength converse prefactor (`G5.BSCL.finite_converse`).

## Entry Points

| Library | Model | Key Files & Theorems |
|---|---|---|
| `G5.Qary` (13 files, 1,820 lines) | Deterministic full feedback against arbitrary substitutions, fixed $L \ge 1$, $q \ge 2L+1$ | [`G5/Qary/Main.lean`](G5/Qary/Main.lean) (`exact_qary_capacity`, `exact_qary_piecewise`, `exact_unique_decoding`), [`G5/Qary/Variational.lean`](G5/Qary/Variational.lean), [`G5/Qary/Code.lean`](G5/Qary/Code.lean), [`G5/Qary/Volume.lean`](G5/Qary/Volume.lean) |
| `G5.BSCL` (10 files, 2,158 lines) | Independent $\mathrm{BSC}(p)$, $0 < p < 1/2$, fixed $L \ge 1$, $0 < R < C(p)$ | [`G5/BSCL/Main.lean`](G5/BSCL/Main.lean) (`exact_bscl_reliability`, `exact_bscl_piecewise`, `curve_one`), [`G5/BSCL/Maximal.lean`](G5/BSCL/Maximal.lean) (`maximal_sandwich`, `exact_bscl_maximal`), [`G5/BSCL/Curve.lean`](G5/BSCL/Curve.lean), [`G5/BSCL/Prefix.lean`](G5/BSCL/Prefix.lean) |

Both libraries prove ordinary limits (`Filter.Tendsto`) along all natural block lengths $n \in \mathbb{N}$:

```lean
import G5

#check G5.Qary.admissible_iff_exists_decoder
#check G5.Qary.full_ball_converse
#check G5.Qary.exact_qary_piecewise
#check G5.Qary.exact_unique_decoding
#check G5.BSCL.exact_bscl_reliability
#check G5.BSCL.exact_bscl_piecewise
#check G5.BSCL.exact_bscl_maximal
```

Note on scope: the proofs establish mathematical existence without polynomial-time encoding/decoding complexity guarantees, leave $q < 2L + 1$ open for general list decoding, and make no academic priority claim independent of external peer review.

## Reproduce

Requires [elan](https://leanprover-community.github.io/get_started.html) (Lean `v4.36.0` and Mathlib `v4.36.0` are pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json)).

```bash
lake exe cache get G5
bash verify.sh --staged
python3 check_small.py
sha256sum -c SHA256SUMS
```

The `--staged` mode builds smaller dependency targets sequentially to reduce peak memory (recommended on 16 GB CI runners); plain `bash verify.sh` runs the same final `--wfail` build, axiom audit, and kernel replay.

## Recorded Verification Evidence

| Evidence | Scope |
|---|---|
| [`BUILD.txt`](BUILD.txt) | Clean staged build from empty `.lake/build` with cached Mathlib; all 47 local library modules built with `--wfail` (4,682 jobs, 0 errors, 0 warnings). |
| [`AXIOM-AUDIT.txt`](AXIOM-AUDIT.txt) | [`Audit.lean`](Audit.lean) verifies all 41 explicit `G5` `theorem` declarations and checks 1,079 imported declarations across all three local libraries against `[propext, Classical.choice, Quot.sound]`. |
| [`REPLAY.txt`](REPLAY.txt) | [`Replay.lean`](Replay.lean) replays all 47 local modules (1,967 declarations, 1,629 theorem entries) directly in Lean's kernel over a dependency closure of 31,124 declarations. |
| [`SMALL-CASES.txt`](SMALL-CASES.txt) | [`check_small.py`](check_small.py) independently solves 46 finite $q$-ary substitution instances and 48 finite BSC list-decoding instances via exact integer/rational DP. |

## Sources, License, and Attribution

- The bundled `BscFeedbackReliability` and `FeedbackListDecoding` directories contain the 23 unmodified Lean source modules from our earlier verified repositories ([`singletaps/bsc-feedback-reliability`](https://github.com/singletaps/bsc-feedback-reliability), [`singletaps/feedback-list-decoding`](https://github.com/singletaps/feedback-list-decoding); see [`SOURCE-CHECK.txt`](SOURCE-CHECK.txt)).
- Human supervision, problem selection, verification, and publication by `singletaps`; mathematical proof discovery, Lean 4 formalization, and independent cross-audit were conducted collaboratively with AI reasoning assistants (GPT/Codex and Gemini).
- Released under the [MIT License](LICENSE) (retaining [`LICENSE-G3.txt`](LICENSE-G3.txt) for inherited G3 modules). Machine-readable citation and archival metadata are provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json).
