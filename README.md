# The Chromatic Number of Dense Random Regular Graphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

Give every node in a dense random network the exact same number of connections, and you strip away all random variation in node degrees. One might expect the minimum number of colors needed to separate neighboring nodes to settle down as well, yet it keeps the same spread and bell-curve behavior as in an unconstrained random network of the same average density. Here we prove an unconditional comparison inequality that carries coloring distributions and standard deviations straight across from unconstrained random graphs to regular ones, pair it with a direct proof inside the regular model, and bracket the chromatic number across every polynomial degree scale.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean 4 core formalization](lean/) · [Python verification suite](scripts/verify_chi_gnd.py)

## Main results

Let $R = G_{n,d}$ be a uniformly random simple labelled $d$-regular graph on $n$ vertices ($nd$ even), $p = d/(n - 1)$, $q = 1 - p$, $\lambda = -\ln q$, $L = \ln n$, $P = G(n, p)$, and $M = G(n, nd/2)$.

- **Master certificate coupling and colouring transfers (Theorem 1).** Uniformly across $c/L \le p \le 1 - c'$, any monotone unit-step graph parameter admitting optimal certificates of at most $w$ pairs and maximum degree at most $\delta$ satisfies $W_1(f(R), f(P)) = O(L^3 w/n + (w\delta/n + w^2/n^2)/p)$. Applied to optimal colourings this gives
  $$W_1(\chi(R), \chi(P)) + |\operatorname{sd}\chi(R) - \operatorname{sd}\chi(P)| = O(L^4/p)$$
  with no chromatic input or phase assumption (and the same against $M$ and any reference $p_0 = p + O(1/n)$). A basic-solution linear programming certificate gives $W_1(\chi_f(R), \chi_f(P)) + |\operatorname{sd}\chi_f(R) - \operatorname{sd}\chi_f(P)| = O(L^4)$ at fixed density, and the same framework yields $d_{\mathrm{TV}}(\alpha(R), \alpha(P)) = O(L^5/n)$ and $O(L^6)$ control of clipped matching scores.
- **Erdős-Rényi transfers (Corollaries 1.1 to 1.4).** Theorem 1 transfers Gaussian central limit theorems and all-order concentration widths for $\chi(R)$ across the fixed-density interior (including the packing transition $x_c \approx 0.029054$ at $p_* = 1/2$), sparse-top endpoints ($D \to d_0 \in [0, e]$ and $D \to \infty$ with $\ln D = o(L)$), and logarithmic-factor sublinear densities ($p_0 L \ge 4 + \eta$, $p_0 L \ge 4 + C\ln L/L$ for $C > 140$, and $2 < c_1 \le 4$), transfers the fractional chromatic CLT on $\theta \in [\delta, 1 - \delta]$, and together with Theorem 3 transfers $\chi_{\mathrm{DP}}(R) \le (200 + o(1))\chi(R)$ and $0 \le \mathrm{ch}(R) - \chi(R) \le C_{p_*} n\ln\ln n/(\ln n)^3$ whp at fixed density.
- **Self-contained regular-space CLTs and packing variance (Theorem 2).** Directly in the regular probability space, without importing Erdős-Rényi chromatic limit laws, protected red/blue reserve switching proves exact integer colouring identities and Gaussian central limit theorems in both the saturated phase ($A < x < 1$, $\chi = \lceil(n - \nu_a)/b\rceil$) and the jammed phase ($A < 1$, $0 < x < x_- < 3/10$, $\chi = \lceil(n - w^*)/\ell\rceil$). A Möbius connected-component expansion yields $\mathbb{E}_R\nu_a = c_a + o(1)$ and $\operatorname{Var}_R\nu_a \sim \mu_a$ unconditionally across $0 < x < 1$, and a bounded-gap order chain proves $n^{1/2 - \varepsilon}$ non-concentration along infinitely many even orders $n$ with exact fixed-ratio degrees $d = 2\lfloor p_* n/2\rfloor = \lfloor p_* n\rfloor$.
- **Quantitative sublinear sandwich, window, and sharp centre (Theorem 3).** For every fixed $\xi \in (0, 1)$ and all $n^\xi \le d = o(n)$, constant-length alternating walks embed $G(n, p(1 - C\sqrt{L/d})) \subseteq R \subseteq G(n, p(1 + C\sqrt{L/d}))$ whp, placing both $\chi(R)$ and $\chi(P)$ whp inside a single deterministic $O(\sqrt{dL})$ interval and establishing $\chi(R) = n\lambda/[2(\ln(n\lambda) - \ln\ln(n\lambda) - \ln 2 + o(1))]$ whp.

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
- [`lean/`](lean/): Companion **Lean 4.37.0** + Mathlib library `ChiGnd` (`6` `module`-headed files, `4,550` lines, `149` proved declarations [`87` theorems, `62` lemmas], `78` audited theorems in `Audit.lean`, `0` warnings, `0` `sorry`/`native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`), with [`lean/README.md`](lean/README.md) and [`lean/formalization.yaml`](lean/formalization.yaml).
- [`scripts/verify_chi_gnd.py`](scripts/verify_chi_gnd.py): Zero-dependency Python 3 verifier executing ten deterministic finite checks (exact regular/slice moments, 6-cycle involutions, two-certificate mixed differences on order 5, exact rational mask derivative, 522-step six-pair telescope, basic-solution rational simplex LP certificates for $\chi_f$, log-score pivot splits and chord inequalities, 100-digit wrap-layer variance table, McKay exact clique-avoidance DP, protected switches on 61,440 coloured 4-regular states, Möbius inversion, and 56 strict exponent margins across 1,386 phase points).
- [`verify_all.sh`](verify_all.sh): One-command local runner matching [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

## About

**Scope.** The companion Lean 4.37.0 library in [`lean/`](lean/) is a partial formalization that kernel-checks `78` audited theorems covering discrete Kantorovich-Rubinstein duality and standard-deviation stability, sparse-certificate $A_1$/$A_2$ mixed-difference bounds, switching kernel induction, unmasking and six-pair telescope identities, basic-solution LP stability for $\chi_f^{(b)}$, protected switching and sublinear binomial-sandwich algebra, and $W_1$/total-variation/sandwich distributional transfers. The Python script in [`scripts/verify_chi_gnd.py`](scripts/verify_chi_gnd.py) tests exact finite identities, small-graph enumerations, rational LP certificates, exponent margins, and high-precision evaluations. The asymptotic random-graph concentration estimates and full proofs of Theorems 1, 2, and 3 and Corollaries 1.1 to 1.4 rest on the mathematical arguments in [`paper/paper.pdf`](paper/paper.pdf); Corollaries 1.1 to 1.4 depend explicitly on the cited Erdős-Rényi limit laws, while Theorem 1 (parts (a), (b), (d)), Theorem 2 (parts (a), (b), (c)), and Theorem 3 are self-contained up to the standard degree-sequence enumeration input of Liebenau and Wormald.

**Authorship and AI disclosure.** I set the mathematical goals and directed the research. AI systems contributed substantially to proof exploration, exposition, Lean 4 formalization, and verification scripts. Every theorem in `lean/` is checked by the Lean 4.37.0 kernel using only standard axioms; I have not checked every line of every written proof in the manuscript by hand, and the manuscript has not yet undergone external human peer review. I take responsibility for the claims and welcome corrections at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Scripts, Lean formalization, and CI files are released under the [MIT License](LICENSE). The manuscript, figures, and documentation are released under [CC BY 4.0](paper/LICENSE.md). Citation metadata is in [CITATION.cff](CITATION.cff).
