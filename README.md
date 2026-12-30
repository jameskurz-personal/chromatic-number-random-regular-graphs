# The Chromatic Number of Dense Random Regular Graphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

Every vertex in a dense random $d$-regular graph has the exact same number of neighbors, removing all random degree variation. Yet its chromatic number keeps the same spread and Gaussian fluctuations as an unconstrained random graph of matching density. We prove an unconditional coupling that transfers coloring distributions and standard deviations directly from binomial random graphs to random regular graphs, give a self-contained regular-space proof of exact coloring identities and Gaussian laws without importing Erdős–Rényi inputs, and locate the chromatic number across every polynomial degree scale.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean 4 core formalization](lean/) · [Python verification suite](scripts/verify_chi_gnd.py)

## Main results

| Result | Summary | Formal Scope |
| :--- | :--- | :--- |
| **Theorem 1** (Certificate coupling) | Any graph parameter certified by sparse optimal structures inherits its full distribution and standard deviation from $G(n, p)$ to $G_{n,d}$. | $W_1(\chi(R), \chi(P)) + \lvert\operatorname{sd}\chi(R) - \operatorname{sd}\chi(P)\rvert = O(L^4/p)$ uniformly for $c/L \le p \le 1 - c'$ (no phase assumption); same against $G(n, m)$, plus $O(L^4)$ for $\chi_f$ and $O(L^5/n)$ TV for $\alpha$. |
| **Corollaries 1.1–1.4** (Model transfers) | Gaussian limit laws, concentration widths, fractional coloring limits, and list/DP-coloring bounds carry over automatically from Erdős–Rényi graphs. | Fixed-density interiors (including $x_c \approx 0.029054$ at $p = 1/2$), endpoint windows ($D \le e$ and $D \to \infty$), sublinear logarithmic densities, $\chi_f$, and $\mathrm{ch}$/$\chi_{\mathrm{DP}}$ bounds. |
| **Theorem 2** (Direct regular-space laws) | Proves exact integer coloring formulas, Gaussian CLTs, and $n^{1/2-\varepsilon}$ non-concentration directly inside $G_{n,d}$ with zero Erdős–Rényi chromatic inputs. | Protected reserve switching in the saturated phase ($A < x < 1$, $\chi = \lceil(n - \nu_a)/b\rceil$) and jammed phase ($A < 1$, $0 < x < x_-$, $\chi = \lceil(n - w^*)/\ell\rceil$), plus Möbius variance $\operatorname{Var}_R \nu_a \sim \mu_a$. |
| **Theorem 3** (Sublinear sandwich) | Brackets $\chi(G_{n,d})$ inside an explicit $O(\sqrt{d\ln n})$ window with a sharp asymptotic center across every polynomial degree. | Alternating-walk sandwich $G(n, p(1 - C\sqrt{L/d})) \subseteq R \subseteq G(n, p(1 + C\sqrt{L/d}))$ for all $n^\xi \le d = o(n)$, $\xi \in (0, 1)$. |

<details>
<summary>Formal hypotheses and full theorem parameters</summary>

Let $R = G_{n,d}$ be a uniformly random simple labelled $d$-regular graph on $n$ vertices ($nd$ even), $p = d/(n - 1)$, $q = 1 - p$, $\lambda = -\ln q$, $L = \ln n$, $P = G(n, p)$, and $M = G(n, nd/2)$.

- **Theorem 1:** For any monotone unit-step parameter admitting optimal certificates of at most $w$ pairs and maximum degree at most $\delta$, $W_1(f(R), f(P)) = O(L^3 w/n + (w\delta/n + w^2/n^2)/p)$. Clipped matching scores are controlled to $O(L^6)$.
- **Corollaries 1.1–1.4:** Transfers cover $p_0 L \ge 4 + \eta$, $p_0 L \ge 4 + C\ln L/L$ ($C > 140$), $2 < c_1 \le 4$, $\theta \in [\delta, 1 - \delta]$ for $\chi_f$, $\chi_{\mathrm{DP}}(R) \le (200 + o(1))\chi(R)$, and $0 \le \mathrm{ch}(R) - \chi(R) \le C_{p_*} n\ln\ln n/(\ln n)^3$ whp at fixed density.
- **Theorem 2:** Non-concentration holds along infinitely many even orders $n$ with exact fixed-ratio degrees $d = 2\lfloor p_* n/2\rfloor = \lfloor p_* n\rfloor$.
- **Theorem 3:** Sharp center $\chi(R) = n\lambda / [2(\ln(n\lambda) - \ln\ln(n\lambda) - \ln 2 + o(1))]$ whp across all $n^\xi \le d = o(n)$.

</details>

## Reproducing the checks

To run the fast deterministic Python 3 standard-library verifier (Python 3.9+, zero third-party packages), YAML validation, Lean static hygiene audit, and temporary-directory LaTeX build (skipping the Lean compiler):

```sh
./verify_all.sh --python-only
```

To build and kernel-check the companion Lean 4.37.0 formalization (`ChiGnd` and `Audit.lean`, requires [elan](https://github.com/leanprover/elan)):

```sh
./verify_all.sh --lean
```

Running `./verify_all.sh` with no flags runs the Python, YAML, Lean static hygiene, and LaTeX checks, and also builds `lean/` if `lake` is installed.

## Layout

- [`paper/`](paper/): Manuscript (`paper.tex` and `paper.pdf`) and CC BY 4.0 notice (`paper/LICENSE.md`).
- [`lean/`](lean/): Companion **Lean 4.37.0** + Mathlib library `ChiGnd` (`6` `module`-headed files, `4,550` lines, `149` proved declarations [`87` theorems, `62` lemmas], `78` checked theorems in `Audit.lean`, `0` warnings, `0` `sorry`/`native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`), with [`lean/README.md`](lean/README.md) and [`lean/formalization.yaml`](lean/formalization.yaml).
- [`scripts/verify_chi_gnd.py`](scripts/verify_chi_gnd.py): Zero-dependency Python 3 verifier executing ten deterministic finite checks (exact regular/slice moments, 6-cycle involutions, two-certificate mixed differences on order 5, exact rational mask derivative, 522-step six-pair telescope, basic-solution rational simplex LP certificates for $\chi_f$, log-score pivot splits and chord inequalities, 100-digit wrap-layer variance table, McKay exact clique-avoidance DP, protected switches on 61,440 coloured 4-regular states, Möbius inversion, and 56 strict exponent margins across 1,386 phase points).
- [`verify_all.sh`](verify_all.sh): One-command local runner matching [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

## Program Context

Dense random $d$-regular graphs $G_{n,d}$ are covered here inside **Program I (Random-Graph Coloring & Independent Sets)** ([`program-random-graph-coloring`](https://github.com/jameskurz-personal?tab=repositories&q=topic:program-random-graph-coloring)), both through certificate-coupling transfers from binomial graphs and through direct regular-space CLTs.

The transfer theorems pull from Paper I ([`chromatic-number-random-graphs`](https://github.com/jameskurz-personal/chromatic-number-random-graphs)), Paper II ([`chromatic-number-dense-random-graphs`](https://github.com/jameskurz-personal/chromatic-number-dense-random-graphs)), [`fractional-chromatic-number-random-graphs`](https://github.com/jameskurz-personal/fractional-chromatic-number-random-graphs), and [`list-chromatic-gap-random-graphs`](https://github.com/jameskurz-personal/list-chromatic-gap-random-graphs), while [`independent-set-fluctuations-sparse-random-graphs`](https://github.com/jameskurz-personal/independent-set-fluctuations-sparse-random-graphs) covers constant average degree. The full list of seven research programs is at [`jameskurz-personal`](https://github.com/jameskurz-personal/jameskurz-personal).

## About

**Scope.** The companion Lean 4.37.0 library in [`lean/`](lean/) is a partial formalization that kernel-checks `78` theorems covering discrete Kantorovich–Rubinstein duality and standard-deviation stability, sparse-certificate $A_1$/$A_2$ mixed-difference bounds, switching kernel induction, unmasking and six-pair telescope identities, basic-solution LP stability for $\chi_f^{(b)}$, protected switching and sublinear binomial-sandwich algebra, and $W_1$/total-variation/sandwich distributional transfers. The Python script in [`scripts/verify_chi_gnd.py`](scripts/verify_chi_gnd.py) tests exact finite identities, small-graph enumerations, rational LP certificates, exponent margins, and high-precision evaluations. The asymptotic random-graph concentration estimates and full proofs of Theorems 1, 2, and 3 and Corollaries 1.1 to 1.4 rest on the mathematical arguments in [`paper/paper.pdf`](paper/paper.pdf); Corollaries 1.1 to 1.4 depend explicitly on the cited Erdős–Rényi limit laws, while Theorem 1 (parts (a), (b), (d)), Theorem 2 (parts (a), (b), (c)), and Theorem 3 are self-contained up to the standard degree-sequence enumeration input of Liebenau and Wormald.

**Authorship and AI disclosure.** I set the mathematical goals and directed the research. AI systems contributed substantially to proof exploration, exposition, Lean 4 formalization, and verification scripts. Every theorem in `lean/` is checked by the Lean 4.37.0 kernel using only standard axioms; I have not checked every line of every written proof in the manuscript by hand, and the manuscript has not yet undergone external human peer review. I take responsibility for the claims and welcome corrections at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Scripts, Lean formalization, and CI files are released under the [MIT License](LICENSE). The manuscript, figures, and documentation are released under [CC BY 4.0](paper/LICENSE.md). Citation metadata is in [CITATION.cff](CITATION.cff). Archival records: [Zenodo Concept DOI 10.5281/zenodo.25776664](https://doi.org/10.5281/zenodo.25776664) and [Hexagon 2612.11923](https://hexagonmath.org/2612.11923).
