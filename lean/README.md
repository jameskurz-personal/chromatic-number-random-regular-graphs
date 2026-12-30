# `ChiGnd`: Companion Lean 4.37.0 Core Formalization

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)), Independent Researcher.

This directory holds a standalone **Lean 4.37.0** + Mathlib library (`ChiGnd`) formally checking the deterministic, finite-probability, linear-programming, switching, and distributional-transfer core supporting *The Chromatic Number of Dense Random Regular Graphs* ([`../paper/paper.pdf`](../paper/paper.pdf)).

## Verification Summary

- **Toolchain:** `leanprover/lean4:v4.37.0` (pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json)).
- **Inventory:** `6` Lean files (`4,550` lines total), every file starting with a `module` header; `149` proved declarations (`87` theorems, `62` lemmas); `78` audited theorems checked by `#check` and `#print axioms` in [`Audit.lean`](Audit.lean).
- **Hygiene and axioms:** `0` warnings, `0` errors, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`. Every audited theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Reproducing the Lean Build

From this directory (requires [elan](https://github.com/leanprover/elan) and Git):

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Or from the repository root:

```sh
./verify_all.sh --lean
```

## Module Map

- [`ChiGnd.lean`](ChiGnd.lean) (`40` lines): root library entry point importing all four modules.
- [`ChiGnd/MasterCoupling.lean`](ChiGnd/MasterCoupling.lean) (`1,512` lines, `31` theorems, `22` lemmas, `26` audited): finite probability spaces (`FinProb`), Cauchy-Schwarz and Minkowski inequalities, standard-deviation stability $|\mathrm{sd}(X) - \mathrm{sd}(Y)| \le \|X - Y\|_2$, conditional variance contraction $\mathrm{Var}(\mathbb{E}[X \mid e]) \le \mathbb{E}[(X - M)^2]$, discrete Kantorovich-Rubinstein duality ($W_1 = \sum |\Delta\mathrm{CDF}|$) and attainment, integer $d_{\mathrm{TV}} \le W_1$, reference-shift coupling stability, sparse-certificate $A_1$ and $A_2$ mixed-difference bounds, $M$-step switching kernel density induction, exact per-pair and product unmasking identities, and the six-pair deletion-before-addition telescope gap $u - v \in \{1, 2, 3\}$.
- [`ChiGnd/FractionalLP.lean`](ChiGnd/FractionalLP.lean) (`1,474` lines, `21` theorems, `23` lemmas, `18` audited): fractional chromatic number $\chi_f$ and $b$-capped exact-cover $\chi_f^{(b)}$, weak LP duality ($\alpha \cdot \chi_f \ge n$ and $\omega \le \chi_f$), edge monotonicity, constructive hereditary exact-cover trimming, basic-solution LP certificate load and mixed-difference stability ($A_2(\varphi \circ \chi_f^{(b)}) \le 5b^3$), and exact kernel-checked values for $C_5$, $K_4$, and $C_4$.
- [`ChiGnd/ProtectedSwitching.lean`](ChiGnd/ProtectedSwitching.lean) (`654` lines, `16` theorems, `4` lemmas, `15` audited): exact involution, degree preservation, edge-count preservation, and simplicity for protected red/blue 2-switches, alternating 6-cycles, and unit degree transfers; protected-switch ratio cancellation and mass contraction; sublinear alternating-odds relative error and two-sided binomial-sandwich algebra $p(1 \pm 3C_0\sqrt{L/d})$; fixed-ratio even-degree parity and rounding identities; exact mask-edge variance algebra; and deterministic ceiling colouring lower bounds.
- [`ChiGnd/Transfers.lean`](ChiGnd/Transfers.lean) (`692` lines, `19` theorems, `13` lemmas, `19` audited): quantitative Kolmogorov-via-$W_1$ smoothing inequality ($2\sqrt{L_\Phi W}$), full standardized CLT transfer from $W_1/\sigma_n \to 0$, interval concentration and anti-concentration transfers, exact exponent margins ($\beta_n \ge 1/4$, $\varpi_n \ge (1 - 2h)/4$, $C > 140$, jammed phase $x < 3/10$), integer total-variation event transfers, and monotone sandwich transfers for $\mathrm{ch}(R) - \chi(R)$, $\chi_{\mathrm{DP}}(R) \le (200 + \varepsilon)\chi(R)$, and sublinear concentration windows.
- [`Audit.lean`](Audit.lean) (`178` lines): `#check` and `#print axioms` verification for all `78` audited theorems.
- [`formalization.yaml`](formalization.yaml): structured metadata and honest partial-formalization scope declaration.

## Explicit Scope Boundary

This Lean 4.37.0 package is a **partial formalization** covering the deterministic, finite-probability, linear-programming, switching, and distributional-transfer core listed above. It **does not** formalize the asymptotic random-graph concentration estimates in the manuscript: trace-moment and spectral concentration bounds (Sections 2, 5, and 7), dense degree-sequence enumeration inputs (Liebenau-Wormald and McKay), cited Erdős-Rényi chromatic limit laws, peeling and hypercontractive fragment sampling in Sections 6.3-6.4 and Appendix A, or asymptotic sublinear colour repair and second-moment calculations in Section 7.2. Those asymptotic arguments rest on the mathematical proofs in [`../paper/paper.pdf`](../paper/paper.pdf).
