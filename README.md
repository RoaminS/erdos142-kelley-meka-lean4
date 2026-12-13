# Kelley–Meka / Bloom–Sisask Quasi-Polynomial Bound ($\gamma = 1/9$) and $r_3(N) = o(N / \log N)$ for Erdős Problem #142 in Lean 4

Self-contained Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`, **48 `module` files · 4,198 lines**) formalization establishing **unconditionally** the $k = 3$ branch of `Erdos142.erdos_142.variants.lower` from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/142.lean`), directly on the verbatim definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Set.IsAPOfLengthFree.maxCard`, and `Erdos142.r`:

$$r_3(N) \;=\; o\!\left(\frac{N}{\log N}\right) \qquad (\texttt{Erdos142.erdos\_142.variants.lower\_three}),$$

together with the explicit quasi-polynomial quantitative bound (exponent $\gamma = 1/9$) for every integer $N \ge 2$ with $r_3(N) > 0$:

$$\log N \;\le\; 10^{40}\left(1 + \log\frac{2N+1}{r_3(N)}\right)^9 \qquad (\texttt{Erdos142.logBoundThree}),$$

equivalently $r_3(N) \le (2N + 1)\exp\bigl(1 - (\log N / 10^{40})^{1/9}\bigr)$.

> **Honest Scope & Priority Statement:** This repository formalizes in Lean 4.36.0 a complete density-increment proof in the style of **Kelley–Meka (2023)** and **Bloom–Sisask (2023)** (combining signed Gram-moment sifting, Croot–Sisask almost-periodicity on cyclic Bohr windows, and relative Chang dissociation via Riesz products). It makes **no claim of informal mathematical priority** over Kelley–Meka or Bloom–Sisask, does **not** prove `erdos_142.variants.lower` for $k \ge 4$, and does **not** solve the general asymptotic formula `erdos_142` for $r_k(N)$ (which remains open).

## Certified Declarations (`2/2` Flagship Comparator Targets)

Both flagship declarations in [`Challenge.lean`](Challenge.lean) / [`comparator.json`](comparator.json) are proved across [`Erdos142/`](Erdos142/) (45 modules, re-exported by [`Erdos142.lean`](Erdos142.lean) and [`Solution.lean`](Solution.lean)) with **0 `sorry`**, **0 compiler warnings in all 47 proof modules**, **100 % `module` / `public import` / `@[expose] public section` compliance**, and exclusively `[propext, Classical.choice, Quot.sound]`:

| # | Declaration (`Erdos142.*`) | Statement |
|---:|---|---|
| 1 | **`erdos_142.variants.lower_three`** | `(fun N : ℕ => (r 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N)` |
| 2 | **`logBoundThree`** | `∀ N ≥ 2, 0 < r 3 N → Real.log N ≤ 10^40 * (1 + Real.log ((2*N+1 : ℝ) / r 3 N))^9` |

## Proof Architecture (48 `module` Files · 4,198 Lines)

1. **Verbatim Definitions & Regular Cyclic Bohr Geometry** (`VerbatimDefs`, `Bohr`, `Packing`, `Regular`, `Window`, `Basis`): embeds $\{1, \dots, N\} \hookrightarrow \mathbb{Z}/(2N+1)\mathbb{Z}$ preserving 3-AP-freeness (`embed`), proves Bohr volume lower bounds $|B(R)| \ge M(R/2)^d$, doubling $|B(2R)| \le 5^d |B(R)|$, existence of radially regular radii $w \in [R/2, R]$ (`regularRadius`), and shift-boundary control (`reg_shift`).
2. **Deficit, Common Centre & Signed Gram Sifting** (`Centre`, `Deficit`, `Gram`, `Moments`, `Shift`, `Sift`, `Fibre`, `Transfer`, `Numeric`, `RadiusBudget`, `DBLift`, `DBGeometry`, `DBKernel`, `DBMoment`, `DBTransfer`, `DBExtract`, `DeficitBridge`): selects three nested regular Bohr scales $B_1, B_2, B_3$, extracts a common high-density translate via `commonCentre`, lifts frequencies injectively under doubling in the odd group $\mathbb{Z}/(2N+1)\mathbb{Z}$, bounds the $2p$-th moment of centered correlations ($p = 2\lceil 100 U\rceil$), and runs deterministic signed Gram sifting (`gramToFibre`) to extract a dense subset $X \subseteq W$ with $< 1\%$ weak pairs.
3. **Croot–Sisask Almost-Periodicity on Cyclic Windows** (`Sample`, `Glue`, `CSWindow`, `CSNumeric`, `CSConcentration`, `CSWalk`, `AlmostPeriodsGroup`, `CSHandoff`): applies deterministic exponential word concentration (`sampleTail`), Markov averaging over $n$-letter words, pigeonhole fibre extraction (`wordPeriods`), and $k$-step telescoping (`chainProfiles`, $k = \lceil 10 U \rceil$) to extract a dense set of almost-periods $T \subseteq P$ ($\rho \ge \exp(-10^{19} U^6)$) maintaining mean correlation $> 1.18 m$ on $k(T - T)$.
4. **Relative Chang Dissociation, Riesz Product & Fourier Smoothing** (`CFCharacters`, `CFGeometry`, `CFRelative`, `CFNu`, `CFParseval`, `CFBudget`, `ChangFourier`, `Handoff`): constructs additive characters on $\mathbb{Z}/(2N+1)\mathbb{Z}$, dominates the large spectrum of $T$ relative to $Q$ via a maximal dissociated family $\Lambda$ bounded in size by $D_0 = \lceil 10^{22} U^6 \rceil$ using the factor-$1/8$ Riesz product Jensen bound (`rieszMean`), chooses a regular Bohr set $B_4$ on $\Gamma' \cup \Lambda$, and applies Parseval plus `smoothBudget` to obtain a translate of $B_4$ of density $> 1.16 \beta \ge 1.01 \alpha$.
5. **Regular Density-Increment Descent & Closure** (`Gain`, `Iterate`, `Reduction`, `Decay`, `Local`, `LowerThreeClose`): proves `localGain` and `regularGrowth` (rank loss $\le 10^{23} U^6$, log-radius loss $\le 960 U < 1000 U$, height drop $\ge 1/200$), discharges the hypothesis of `fromRegularGrowth` and `regularCriterion`, transfers from arbitrary 3-AP-free sets to `r 3 N` via `Nat.sSup_mem`, and concludes both `logBoundThree` and `erdos_142.variants.lower_three`.

## Reproducibility & Independent Verification

```bash
# Build Lean 4.36.0 project and run Palomar comparator (requires leanprover/lean4:v4.36.0)
lake exe cache get && lake build
lake comparator --config comparator.json

# Run all 8 standalone Python finite/numerical test suites (stdlib only, outside Lean)
python3 -I -B deliverable/verify_all.py
```

The standalone scripts in [`deliverable/`](deliverable/) (outside Lean verification) independently test 320+ cyclic embeddings, Bohr packing/regularity/window identities, Gram orientations, Croot–Sisask walks, relative Chang insertions, spectral smoothing, and 384 finite descent/budget instances.

## Provenance & Related Literature

- Verbatim definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Set.IsAPOfLengthFree.maxCard`, and `Erdos142.r` are reproduced character-for-character from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/142.lean` and `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`, Apache-2.0).
- Mathematical foundations: Kelley & Meka (2023, `arXiv:2302.05537`), Bloom & Sisask (2023, `arXiv:2309.02353`), Croot & Sisask (2010), Chang (2002), Roth (1953), and Erdős & Turán (1936).
- Companion repository: [`RoaminS/erdos142-rk-bounds-lean4`](https://github.com/RoaminS/erdos142-rk-bounds-lean4) independently formalizes 46 structural, lower-bound (two-level Behrend shell, $C=4$, Rankin $k \ge 3$), Varnavides, and finite-value theorems on the same verbatim `Erdos142.r` predicate.
- Mathlib4 independently includes a qualitative proof of Roth's theorem ($r_3(N) = o(N)$ via triangle removal); this repository does not import Mathlib's triangle-removal/Roth proof and establishes the much stronger quasi-polynomial bound $r_3(N) \le (2N+1)\exp(1 - (\log N / 10^{40})^{1/9}) = o(N / \log N)$ from scratch.
- `Challenge.lean` intentionally contains 2 `sorry` stubs as the Palomar comparator audit surface; all 47 proof modules (`Solution.lean`, `Erdos142.lean`, `Erdos142/*.lean`) contain `0` `sorry` and compile with `0` warnings.

## Accompanying Note & License

- Accompanying mathematical note: [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) ([LaTeX source](paper/PAPER_NOTE.tex))
- Author & Maintainer: **Romain Kocupyr** (`RoaminS`)
- License: **Apache-2.0** (see [`LICENSE`](LICENSE))
