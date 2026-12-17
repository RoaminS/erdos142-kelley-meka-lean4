# Iterative Re-Sifting Quasi-Polynomial Bound ($\gamma = 1/7$) and $r_3(N) = o(N / \log N)$ for Erdős Problem #142 in Lean 4

Self-contained Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`, **58 `module` files · 5,310 lines**) formalization establishing **unconditionally** the $k = 3$ branch of `Erdos142.erdos_142.variants.lower` from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/142.lean`), directly on the verbatim definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Set.IsAPOfLengthFree.maxCard`, and `Erdos142.r`:

$$r_3(N) \;=\; o\!\left(\frac{N}{\log N}\right) \qquad (\texttt{Erdos142.erdos\_142.variants.lower\_three}),$$

together with the quasi-polynomial quantitative bound at **exponent $\gamma = 1/7$** (strictly improving upon the formalized $\gamma = 1/9$ Bloom–Sisask baseline `Erdos142.logBoundThree` with explicit constant $10^{40}$):

$$\exists C > 0,\;\forall N \ge 2,\; r_3(N) > 0 \implies \log N \;\le\; C\left(1 + \log\frac{2N+1}{r_3(N)}\right)^7 \qquad (\texttt{Erdos142.logBoundThreeBreakSeven}),$$

whose concrete Lean proof instantiates $C = 10^{40}$ (via the internal lemma `Erdos142.Seven.explicitSeven`, equivalently $r_3(N) \le (2N + 1)\exp\bigl(1 - (\log N / 10^{40})^{1/7}\bigr)$), alongside `Erdos142.logBoundThreeBreakEight` (existential $C > 0$ at exponent $1/8$, also witnessed internally by $C = 10^{40}$) and `Erdos142.logBoundThree` (explicit constant $10^{40}$ at exponent $1/9$).

> **Honest Scope & Priority Statement:** This repository formalizes in Lean 4.36.0 a complete regular Bohr-set density-increment proof combining **Kelley–Meka (2023)**, **Bloom–Sisask (2023)**, and iterative correlation re-sifting inspired by **Raghavan (2026, `arXiv:2603.27045`)**, whose analytic paper proves the asymptotically stronger bound $r_3(N) \le N \exp(-c (\log N)^{1/6}/\log\log N)$. This repository makes **no claim of informal mathematical priority or world-record analytic bound**, does **not** prove `erdos_142.variants.lower` for $k \ge 4$, and does **not** solve the general asymptotic formula `erdos_142` for $r_k(N)$ (which remains open).

## Certified Declarations (`4/4` Flagship Comparator Targets)

All four flagship declarations in [`Challenge.lean`](Challenge.lean) / [`comparator.json`](comparator.json) are proved across [`Erdos142/`](Erdos142/) (55 modules, re-exported by [`Erdos142.lean`](Erdos142.lean) and [`Solution.lean`](Solution.lean)) with **0 `sorry`**, **0 compiler warnings in all 57 proof modules**, **100 % `module` / `public import` / `@[expose] public section` compliance**, and exclusively `[propext, Classical.choice, Quot.sound]`:

| # | Declaration (`Erdos142.*`) | Statement |
|---:|---|---|
| 1 | **`erdos_142.variants.lower_three`** | `(fun N : ℕ => (r 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N)` |
| 2 | **`logBoundThree`** | `∀ N ≥ 2, 0 < r 3 N → Real.log N ≤ 10^40 * (1 + Real.log ((2*N+1 : ℝ) / r 3 N))^9` ($\gamma = 1/9$) |
| 3 | **`logBoundThreeBreakEight`** | `∃ C > 0, ∀ N ≥ 2, 0 < r 3 N → Real.log N ≤ C * (1 + Real.log ((2*N+1 : ℝ) / r 3 N))^8` ($\gamma = 1/8$, witness $C = 10^{40}$) |
| 4 | **`logBoundThreeBreakSeven`** | `∃ C > 0, ∀ N ≥ 2, 0 < r 3 N → Real.log N ≤ C * (1 + Real.log ((2*N+1 : ℝ) / r 3 N))^7` ($\gamma = 1/7$, witness $C = 10^{40}$ via `Erdos142.Seven.explicitSeven`) |

## Proof Architecture (58 `module` Files · 5,310 Lines)

1. **Verbatim Definitions & Regular Cyclic Bohr Geometry** (`VerbatimDefs`, `Bohr`, `Packing`, `Regular`, `Window`, `Basis`): embeds $\{1, \dots, N\} \hookrightarrow \mathbb{Z}/(2N+1)\mathbb{Z}$ preserving 3-AP-freeness (`embed`), proves Bohr volume lower bounds $|B(R)| \ge M(R/2)^d$, doubling $|B(2R)| \le 5^d |B(R)|$, existence of radially regular radii $w \in [R/2, R]$ (`regularRadius`), and shift-boundary control (`reg_shift`).
2. **Deficit, Common Centre & Signed Gram Sifting** (`Centre`, `Deficit`, `Gram`, `Moments`, `Shift`, `Sift`, `Fibre`, `Transfer`, `Numeric`, `RadiusBudget`, `DBLift`, `DBGeometry`, `DBKernel`, `DBMoment`, `DBTransfer`, `DBExtract`, `DeficitBridge`): selects three nested regular Bohr scales, extracts a common high-density translate (`commonCentre`), lifts frequencies injectively under doubling in the odd group $\mathbb{Z}/(2N+1)\mathbb{Z}$, bounds the $2p$-th moment of centered correlations ($p = 2\lceil 100 U\rceil$), and runs deterministic signed Gram sifting (`gramToFibre`) to extract $X_0 \subseteq W$ with $< 1\%$ weak pairs.
3. **Baseline $\gamma = 1/9$ Croot–Sisask, Relative Chang & Descent** (`Sample`, `Glue`, `CSWindow`, `CSNumeric`, `CSConcentration`, `CSWalk`, `AlmostPeriodsGroup`, `CSHandoff`, `CFCharacters`, `CFGeometry`, `CFRelative`, `CFNu`, `CFParseval`, `CFBudget`, `ChangFourier`, `Handoff`, `Gain`, `Iterate`, `Reduction`, `Decay`, `Local`, `LowerThreeClose`): completes the Bloom–Sisask $\gamma = 1/9$ pipeline (`logBoundThree`) and deduces $r_3(N) = o(N/\log N)$ (`erdos_142.variants.lower_three`).
4. **Iterative Re-Sifting & Ten-Step Croot–Sisask Upgrade ($\gamma = 1/9 \to \gamma = 1/7$)** (`ReSift`, `CapExtraction`, `ShortWalk`, `RankBudget`, `RelativeFour`, `CapFourier`, `CapHandoff`, `GainSeven`, `GrowthSeven`, `BreakEight`):
   - **Energy stabilization (`ReSift`, `CapExtraction`):** iteratively doubles the correlation threshold $m_i = 2^i m$ via single-column signed-potential selection (`popularFibre` at power $1$) inside the fixed support window $W$ whenever the mean correlation $E_X = |X|^{-2}\sum_{x,y\in X} c(x-y)$ exceeds $1000\,m_i$. Termination occurs within $J = \lceil 4 U \rceil$ doublings, preserving $|X| \ge e^{-2000 U^2}|W|$ while enforcing the bilateral control $1.2\delta a$ (popularity) and $E_X \le 1000\,\delta a$ (`Cap`).
   - **Constant-length walk (`ShortWalk`, `RankBudget`, `RelativeFour`):** because $E_X$ is capped relative to $\delta a$, the Croot–Sisask walk shrinks from $k = \lceil 10 U \rceil$ steps to a **fixed length $k = 10$**, dropping word sampling from $n \sim U^4$ to $n = \lceil 10^{15} U^2 \rceil$, almost-period density loss from $U^6$ to $U^4$, added rank per step to $D_0 = \lceil 10^{22} U^4 \rceil$, total rank to $O(U^5)$, and total log-volume cost to **$O(U^7)$**.
   - **Real-energy Fourier smoothing & Closure (`CapFourier`, `CapHandoff`, `GainSeven`, `GrowthSeven`, `BreakEight`):** uses the exact spectral energy identity $\sum_\xi |\widehat{1_F}(\xi)|^2 |\widehat{1_X}(\xi)|^2 = M \sum_{x,y \in X} c(x-y)$ so the off-spectrum walk multiplier $2^{-20}$ loses at most $(10^{-5} + 2\cdot 2^{-20}) E_X \le 0.02\,\delta a$, yielding a Bohr translate of density $> 1.16\delta \ge 1.01\alpha$ and closing `explicitSeven` (`logBoundThreeBreakSeven`) and `logBoundThreeBreakEight`.

## Reproducibility & Independent Verification

```bash
# Build Lean 4.36.0 project and run Palomar comparator (requires leanprover/lean4:v4.36.0)
lake exe cache get && lake build
lake comparator --config comparator.json

# Run all 9 standalone Python finite/numerical test suites (stdlib only, outside Lean)
python3 -I -B deliverable/verify_all.py
```

The standalone scripts in [`deliverable/`](deliverable/) (outside Lean verification) independently test cyclic embeddings, Bohr packing/regularity/window identities, Gram orientations, Croot–Sisask walks, relative Chang insertions, spectral smoothing, finite descent budgets, 17,139 exhaustive small-modulus column-selection pairs, subgroup re-sifting depths up to 20 doublings, and exact integer verification of saved AP-free witnesses in [`evolution/`](evolution/).

## Provenance & Related Literature

- Verbatim definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Set.IsAPOfLengthFree.maxCard`, and `Erdos142.r` are reproduced character-for-character from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/142.lean` and `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`, Apache-2.0).
- Mathematical foundations: Kelley & Meka (2023, `arXiv:2302.05537`), Bloom & Sisask (2023, `arXiv:2309.02353`), Raghavan (2026, `arXiv:2603.27045`), Croot & Sisask (2010), Chang (2002), Roth (1953), and Erdős & Turán (1936).
- Related formalizations: [`YaelDillies/apap`](https://github.com/YaelDillies/apap) is an independent community Lean 4 project formalizing Kelley–Meka machinery; [`RoaminS/erdos142-rk-bounds-lean4`](https://github.com/RoaminS/erdos142-rk-bounds-lean4) is a companion repository by the same author formalizing 46 structural, lower-bound (two-level Behrend shell, $C=4$, Rankin $k \ge 3$), Varnavides, and finite-value theorems on the same verbatim `Erdos142.r` predicate. Mathlib4 independently includes a qualitative proof of Roth's theorem ($r_3(N) = o(N)$ via triangle removal); this repository does not import Mathlib's triangle-removal/Roth proof.
- `Challenge.lean` intentionally contains 4 `sorry` stubs as the Palomar comparator audit surface; all 57 proof modules (`Solution.lean`, `Erdos142.lean`, `Erdos142/*.lean`) contain `0` `sorry` and compile with `0` warnings.

## Accompanying Note & License

- Accompanying mathematical note: [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) ([LaTeX source](paper/PAPER_NOTE.tex)) · Hexagon preprint: [`hexagon:2612.02580v1`](https://hexagonmath.org/2612.02580v1) · Zenodo archive: [`10.5281/zenodo.25248679`](https://doi.org/10.5281/zenodo.25248679)
- Author & Maintainer: **Romain Kocupyr** (`RoaminS`)
- License: **Apache-2.0** (see [`LICENSE`](LICENSE))
