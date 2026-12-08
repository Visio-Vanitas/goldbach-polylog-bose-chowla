# GRH-Free ZFC & Low-Exponent Polylogarithmic 100% Binary Goldbach via Finite-Field Bose–Chowla $B_s$-Sets

This repository contains the manuscript, standalone Lean 4 (`v4.36.0`) formalization, and reproducible Python verification suite for:

> **Unconditional 100% Binary Goldbach on an Explicit Polylogarithmic Sequence via Finite-Field Bose–Chowla $B_s$-Sets and Katz Equidistribution**
>
> ([`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex))

*Post-GRH positioning (`grh-lean`, Nov 20, 2026):* With Dirichlet GRH formally proved in Lean 4, polylogarithmic $100\%$-Goldbach already holds unconditionally on clustered short intervals (Kaczorowski–Perelli–Pintz 1993/1995, $(\log X)^{7+\varepsilon}$) and on large-step arithmetic progressions (`goldbach-frontier` `Main8.lean`, Dec 2026, $(\log X)^{2B+2}$). This package establishes (1) a **GRH-free effective ZFC** proof lowering the GRH-free threshold from Brüdern–Perelli's $\exp((\log X)^{2/3+\varepsilon})$ (1998) to $(\log X)^C$, (2) **explicit low polylogarithmic exponents** $(\log X)^{8.2+\varepsilon}$ ($100\%$) on minimal-energy non-linear $B_{s_k}$-sets and $(\log X)^{5+2\varepsilon}$ ($\ge 29.5\%$) on $100\%$-composite Fibonacci product boxes under GRH, and (3) a **Riesz-product minor-arc obstruction** explaining why predetermined mixed-base lacunary targets remain open; see [Origin, Post-GRH Baseline & Comparison Table](#origin-post-grh-baseline--comparison-table).

---

## Main Results

### Theorem 1 (GRH-Free Effective ZFC Polylogarithmic 100%-Goldbach)

Let $\delta > 0$ be an effective absolute Montgomery–Vaughan constant ($6\delta < 2/5$). For each $k \ge k_0(\delta)$ ($X = 2^k$), set:

- $s_k := \lfloor \frac{\delta k \log 2}{3 \log(k \log 2)} \rfloor \ge 2$,
- $r_k := \lfloor \frac{k - 2}{s_k} \rfloor$ and $q_k := 2^{r_k}$ (prime-free characteristic-$2$ construction; alternatively $q_k = p_k$, the largest prime $\le (X/4)^{1/s_k}$), with $Q_k := q_k^{s_k} - 1 < X/4$,
- $\mathbb{F}_{q_k^{s_k}} / \mathbb{F}_{q_k}$ defined by the lexicographically first monic primitive polynomial $f_k(T) \in \mathbb{F}_{q_k}[T]$ of degree $s_k$ (in the prime-free case $q_k = 2^{r_k}$, $\mathbb{F}_{2^{r_k}} := \mathbb{F}_2[u]/(g_0(u))$ is first endowed with the canonical lexicographic order on $\{0,1\}^{r_k}$ via the lexicographically first monic irreducible polynomial $g_0 \in \mathbb{F}_2[u]$ of degree $r_k$), with root $\theta_k = g_k = T \bmod f_k$,
- $d_a \in \{1, \dots, Q_k\}$ the discrete logarithm $g_k^{d_a} = \theta_k + a$ for each $a \in \mathbb{F}_{q_k}$,
- $\mathcal{E}_k := \{ 2^{k-1} + 2 d_a : a \in \mathbb{F}_{q_k} \} \subset (2^{k-1}, 2^k) \cap 2\mathbb{N}$, and $\mathcal{E} := \bigcup_{k \ge k_0} \mathcal{E}_k$.

Then **unconditionally and effectively in ZFC** (without GRH, QRH, or Siegel's ineffective theorem):

1. **Polylogarithmic density (prime-free definition, globally spread across dyadic intervals):**
   $$|\mathcal{E} \cap [1, X]| \asymp_\delta (\log X)^{1 + 3/\delta}.$$
2. **100% (almost all) Strong Goldbach (`1+1`), with both primes $> X^{3\delta}$:**
   $$\frac{\#\{N \in \mathcal{E} \cap [1, X] : N \neq p_1 + p_2\}}{|\mathcal{E} \cap [1, X]|} \ll_\delta \frac{(\log\log X)^4}{(\log X)^2} \longrightarrow 0.$$

This improves exponentially upon the classical GRH-free ZFC sparsity record $\exp((\log X)^{2/3 + \varepsilon})$ of Brüdern–Perelli (1998, *Ann. Inst. Fourier* 48, 353–378). Optimizing Vaughan's exponent $\Delta = \frac{3}{2}\delta - \eta$ sharpens the GRH-free counting exponent from $1 + 3/\delta$ to $1 + \frac{1+\varepsilon}{\delta}$. Even without Katz (1989), elementary $B_s$-pigeonhole already breaks the GRH-free $2/3$ barrier down to $\exp(C\sqrt{\log X \cdot \log\log X})$.

### Theorem 2 (Explicit Polylogarithmic Density and Composite Box — Conditional on Dirichlet GRH, Formally Verified in `grh-lean`)

Conditional on Dirichlet GRH (formally verified in Lean 4 by `grh-lean`, Nov 2026; declared in this standalone package as the single named axiom `GoldbachPolylog.Grh.dirichlet_grh` rather than vendoring the full `grh-lean` proof tree):
- The same Bose–Chowla construction achieves **100%-Goldbach** at explicit polylogarithmic density $(\log X)^{10 + \varepsilon}$ (elementary Vaughan minor arcs, no Siegel-zero exclusion or Katz filter needed) and $(\log X)^{8.2 + \varepsilon}$ (Gallagher + Maynard–Pandey–Radziwiłł).
- The 100%-composite, collision-free Fibonacci bilinear product box $\mathcal{B}_n = \{2(F_n + h)(F_{n+1} + \ell) : 1 \le h, \ell \le H\}$ with $H = \lfloor (\log X)^{5/2 + \varepsilon} \rfloor$ (size $(\log X)^{5 + 2\varepsilon}$, exact minimum gap $\asymp X^{1/2}/H$ via d'Ocagne's identity) satisfies $\sum_{N \in \mathcal{B}_n} R(N) = (1+o(1))\sum_{N \in \mathcal{B}_n} \mathfrak{S}(N) N$, yielding at least $29.5\%$ binary Goldbach representations.

### Theorem 3 (Riesz-Product Obstruction for Mixed-Base Lacunary Sequences)

For any fixed bases $b_1, \dots, b_r \ge 2$ ($B = \max(3, b_1, \dots, b_r)$, $K_i = \lfloor \log_{b_i} X \rfloor$) and any wide major-arc set $\mathfrak{M}_{\mathrm{wide}}(Q, H)$ with $Q^2 H = o(1)$ and $\log(1/H) = o(\log X)$ (including power-saving $Q = X^\delta, H = X^{-2\delta-\eta}$),

$$\sup_{\alpha \in \mathfrak{m}_{\mathrm{gen}}(Q, H)} \left| \prod_{i=1}^r T_{b_i}(\alpha) \right| \ge \left(2^{-r} \prod_{i=1}^r \frac{\log b_i}{2 r \log B} - o(1)\right) \prod_{i=1}^r K_i = \Omega\!\left(\prod_{i=1}^r K_i\right).$$

Thus mixed-base lacunary sequences $2^{a_1} + 3^{a_2} + \cdots + p_r^{a_r}$ obtain zero minor-arc saving in the circle method, motivating the finite-field Bose–Chowla construction of Theorem 1.

---

## Proof Architecture

1. **Finite-field Bose–Chowla $B_s$-sets (`Lemma 2.1–2.2`)**: For any degree-$s$ extension $\mathbb{F}_{q^s}/\mathbb{F}_q$ generated by $\theta$, the discrete logs $\{d_a : a \in \mathbb{F}_q\}$ form an exact $B_s$-set, so every subset $\mathcal{Z} \subset \mathcal{E}_k$ satisfies $\int_0^1 |f_{\mathcal{Z}}(\alpha)|^{2s} d\alpha \le s! \, |\mathcal{Z}|^s$ with $(s!)^{1/(2s)} \le \sqrt{s}$ (avoiding the $\exp(c s d \log d)$ Vinogradov-constant blowup that locks polynomials at $\exp((\log X)^{2/3})$).
2. **Vaughan–Hölder minor-arc collapse (`Lemma 3.1`)**: Hölder with exponents $\frac{2s}{2s-1}$ and $2s$ against Vaughan's minor-arc bound $\sup_{\mathfrak{m}(P_0)} |S| \le X^{1-\delta}$ yields $Z / q_k \le 512 s L^2 \exp(-2\delta L / s)$, collapsing to $O(L^{-3}/\log L)$ at $s_k = \lfloor \frac{\delta L}{3 \log L} \rfloor$.
3. **Landau–Page $P$-switch & single-modulus Siegel filter (`Lemma 4.1`)**: Applying Landau–Page at $P = X^{6\delta}$ splits into two cases: if no exceptional zero exists or $\tilde{r} > X^{3\delta}$, switching to $P_0 = X^{3\delta}$ gives $r(N; \mathfrak{M}(P_0)) \ge \frac{1}{4} X$ pointwise for every even $N \in (X/2, X]$; if $\tilde{r} \le X^{3\delta}$, keeping $P_0 = X^{6\delta}$ makes $T_1 = X^{1+\delta} P^{-1} \gcd(N, \tilde{r}) \le X^{1-2\delta}$ vanish automatically for every $N$ and isolates any Siegel-zero obstruction to divisibility by the single odd squarefree modulus $m = \prod_{p \mid \tilde{r},\, p \ge 5} p \ge \tilde{r}/24 \gg (\log X)^2 / (\log\log X)^4$ (by effective Page's theorem).
4. **Katz discrete-log modular equidistribution (`Lemma 5.1`)**: Expanding $\mathbf{1}_{d \equiv c \pmod m}$ on $\mathbb{Z}/Q_k\mathbb{Z}$ and combining Katz (1989, *JAMS* Thm 1) $|\sum_{a \in \mathbb{F}_q} \chi_h(\theta + a)| \le (s - 1)\sqrt{q}$ with the exact DFT $\ell^1$ bound $3 + \log Q_k$ bounds the fraction of $\mathcal{E}_k$ divisible by $m$ by $1/m + (1+\log m)/Q_k + (3+\log Q_k)(s_k-1)/\sqrt{q_k} \ll (\log\log X)^4 / (\log X)^2$.

---

## Lean 4 Formalization and Explicit Lemma Gaps

- **Toolchain:** `leanprover/lean4:v4.36.0` ([`lean/lean-toolchain`](lean/lean-toolchain))
- **Mathlib pin:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` ([`lean/lakefile.toml`](lean/lakefile.toml), [`lean/lake-manifest.json`](lean/lake-manifest.json))
- **Verification:** **26 theorems + 2 definitions** across `PolylogBoseChowla.lean`, `GrhPolylogBoseChowla.lean`, and `Challenge.lean`, **0 `sorry`**, **0 compiler warnings** ([`lean/scripts/check_axioms.lean`](lean/scripts/check_axioms.lean)):
  - **Classical GRH-free track** (`PolylogBoseChowla.lean` + `Challenge.polylog_block_exception_of_analytic_inputs`, 18 theorems): strictly `[propext, Classical.choice, Quot.sound]`.
  - **Formal-GRH track** (`GrhPolylogBoseChowla.lean` + `Challenge.grh_polylog_block_exception_of_analytic_inputs`, 8 theorems): standard axioms plus the single sanctioned formal-GRH axiom `GoldbachPolylog.Grh.dirichlet_grh` (`DirichletGRH` defined verbatim via Mathlib's `DirichletCharacter.LFunction`).

### Kernel-Verified Theorems (`PolylogBoseChowla.lean` & `GrhPolylogBoseChowla.lean`)

| Theorem | Formalized Content |
| :--- | :--- |
| `bose_chowla_multiset_eq_of_prod_eq` | Exact Bose–Chowla multiset rigidity over any field extension $E/F$ where $\theta \in E$ satisfies no nonzero degree-$<s$ polynomial over $F$ (covering both $\mathbb{F}_{p^s}/\mathbb{F}_p$ and prime-free $\mathbb{F}_{2^{rs}}/\mathbb{F}_{2^r}$). |
| `bose_chowla_dlog_Bs_property` | Discrete-log $B_s$ property modulo $Q$ ($g^Q = 1$, $g^{d(x)} = \theta + x$). |
| `bose_chowla_even_shift_Bs_property`, `bose_chowla_even_shift_image_isBsSet` | Shifted even block $\mathcal{E}_k = \{2^{k-1} + 2 d_a\}$ is an exact $B_s$-set in $\mathbb{N}$. |
| `Bs_set_subset`, `Bs_set_moment_card_le` | Every subset $\mathcal{Z}$ of a $B_s$-set has $2s$-th additive energy $\le s! \, |\mathcal{Z}|^s$. |
| `holder_minor_arc_exceptional_bound` | Hölder minor-arc reduction $Z \le 64 s L^2 X^{(1 - 2\delta)/s}$. |
| `polylog_exceptional_ratio_bound` | $X^{1/s}/q \le 8$ and $Z/q \le 512 s L^2 X^{-2\delta/s}$ whenever $q \ge \frac{1}{2}(X/4)^{1/s}$. |
| `polylog_s_choice_exp_collapse` | $s \le \frac{\delta L}{3 \log L} \implies \exp(-2\delta L/s) \le L^{-6}$ and $s L^2 \exp(-2\delta L/s) \le \frac{\delta}{3} L^{-3}/\log L$. |
| `landau_page_P_switch_zero_free_eq` | Exact $P$-switch identity $1 - \frac{c_0}{\log(X^{6\delta})} = 1 - \frac{c_0/2}{\log(X^{3\delta})}$. |
| `landau_page_T1_auto_cancel` | Automatic $T_1$ cancellation $X^{1+\delta}(X^{6\delta})^{-1} g \le X^{1-2\delta}$ for $g \le \tilde{r} \le X^{3\delta}$. |
| `siegel_single_modulus_major_arc_lower` | Pointwise major-arc lower bound $\ge \frac{1}{4} X$ outside the single odd modulus $m$. |
| `harmonic_sum_le_one_add_log` | Elementary harmonic bound $\sum_{k=1}^n 1/k \le 1 + \log n$ ($n \ge 1$). |
| `discrete_log_equidistribution_bridge` | Equidistribution ratio $cnt / q \le 1/m + (1+\log m)/Q + (3+\log Q)(s-1)/\sqrt{q}$. |
| `polylog_block_exception_assembly`, `Challenge.polylog_block_exception_of_analytic_inputs` | Classical GRH-free dyadic-block exception bound assembled from `DyadicBlockAnalyticInputs`. |
| `Grh.grh_major_arc_cube_saving`, `Grh.grh_vaughan_delta_lt_sixth`, `Grh.grh_polylog_exp_collapse` | GRH major-arc cutoff $Q^3 = X^{1-3\varepsilon}$, $\Delta = \frac{3+\varepsilon/6}{2(9+\varepsilon)} < \frac{1}{6}$, and $(\log X)^{10+\varepsilon}$ exponential collapse. |
| `Grh.grh_polylog_block_exception_assembly`, `Grh.polylog_block_exception_of_dirichlet_grh_axiom`, `Challenge.grh_polylog_block_exception_of_analytic_inputs` | GRH dyadic-block exception bound at explicit density $(\log X)^{10+\varepsilon}$ (conditional on `dirichlet_grh`, standing in for `grh-lean`). |
| `Grh.selberg_weighted_positive_proportion`, `Grh.lichtman_sieve_proportion_lower` | Weighted Selberg positive-proportion theorem ($\ge 29.5\%$ Goldbach `1+1` on the composite Fibonacci box). |

### Explicit Analytic Lemma Gaps (`GoldbachPolylog/Challenge.lean`)

The following classical published analytic estimates are cited in `paper/main.tex` and exposed as explicit typed hypotheses in `GoldbachPolylog/Challenge.lean` (not formalized in Lean 4 in this repository):

| Track / Gap | External Classical Input | Paper Reference |
| :--- | :--- | :--- |
| **Classical Gap 1** | Vaughan (1977) minor-arc bound $\sup_{\mathfrak{m}(P_0)} |S| \le X^{1-\delta}$ + Parseval/Hölder step connecting `Bs_set_moment_card_le` to `(1/4) X Z ≤ 2 L X^{1 + 1/(2s) - δ/s} √s √Z`. | Lemma 3.1 |
| **Classical Gap 2** | Montgomery–Vaughan (1975, §§6–8) / Brüdern–Kawada–Wooley (2000, eqs. (12)–(16)) pointwise major-arc lower bound (no-exceptional case at $P' = X^{3\delta}$ and exceptional-character asymptotic at $P = X^{6\delta}$). | Lemma 4.1 |
| **Classical Gap 3** | Page (1935) effective zero-free lower bound $\tilde{r}^{-1/2}(\log \tilde{r})^{-2} \ll 1 - \tilde{\beta}$ giving $m \gg (\log X)^2 / (\log\log X)^4$. | Eq. (4.1), Lemma 4.1 |
| **Classical Gap 4** | Katz (1989, *JAMS* Thm 1) $|\sum_{a \in \mathbb{F}_q} \chi_h(\theta + a)| \le (s - 1)\sqrt{q}$ + finite DFT $\ell^1$ expansion on $\mathbb{Z}/Q\mathbb{Z}$. | Lemma 5.1 |
| **GRH Gap 1** | GRH major-arc estimate ($Q = X^{1/3-\varepsilon'}$) + Vaughan–Hölder minor-arc bound (`GrhDyadicBlockAnalyticInputs`; no Siegel zero or Katz filter needed). | Theorem 2, Section 6 |

---

## Origin, Post-GRH Baseline & Comparison Table

> **Post-GRH Epistemic Baseline (`grh-lean`, Nov 20, 2026):** Because Dirichlet GRH is now a formally verified theorem in Lean 4 ([`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)), every GRH-conditional theorem in the analytic literature is automatically unconditional. In particular, under proved GRH, **polylogarithmic $100\%$-Goldbach sequences already exist unconditionally** both for *clustered short intervals* via Kaczorowski–Perelli–Pintz (1993 / Corrigendum 1995, size $(\log X)^{7+\varepsilon}$) and for *globally dispersed large-step arithmetic progressions* via moving-window prime variance (`goldbach-frontier`, `Main8.lean`, Dec 2026, size $(\log X)^{2B+2}$).
>
> Consequently, on the post-GRH baseline, the distinct contributions of this repository are:
> 1. **GRH-Free (Classical ZFC) Proof-Theoretic Reduction (Theorem 1):** Eliminates the GRH dependency entirely, lowering the **GRH-free** $100\%$-Goldbach sparsity threshold from Brüdern–Perelli's 28-year record $\exp((\log X)^{2/3+\varepsilon})$ (1998) down to polylogarithmic $(\log X)^{1+3/\delta}$ (sharpened to $(\log X)^{1+(1+\varepsilon)/\delta}$).
> 2. **Explicit Small Polylogarithmic Exponents on Non-Linear / Minimal-Energy Sets under GRH (Theorem 2):** Achieves explicit low exponents $(\log X)^{10+\varepsilon}$ / $(\log X)^{8.2+\varepsilon}$ ($100\%$-Goldbach) on globally spread, non-linear $B_{s_k}$-sets of minimal $2s_k$-th additive energy $E_{s_k}(\mathcal{Z}) \le s_k! |\mathcal{Z}|^{s_k}$ (in contrast to arithmetic progressions or short intervals, which have maximal additive energy $E_2 \asymp H^3$), plus $(\log X)^{5+2\varepsilon}$ ($\ge 29.5\%$-Goldbach) on the $100\%$-composite Fibonacci product box (minimum gap $\asymp X^{1/2}/H$).
> 3. **Why Natural Digital / Lacunary Sequences Remain Harder (Theorem 3):** Proves an unconditional Riesz-product lower bound showing that mixed-base lacunary targets $2^{a_1} + 3^{a_2} + \cdots + p_r^{a_r}$ suffer **zero** circle-method minor-arc $L^\infty$ saving even outside power-saving major arcs—explaining why tailored algebraic/progression sequences admit polylogarithmic Goldbach theorems while predetermined digital targets ($m$-bit numbers, $\{2^k\}$, single-$N$ `1+1`) remain open.

| Reference / Suite | Proof Dependency | Counting Function $|\mathcal{E} \cap [1, X]|$ | Coverage | Spacing & Additive Structure | Exact Status on Post-GRH Baseline |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Perelli (1996); BKW (2000)** | **GRH-free ZFC** | $X^{1/d}$ (fixed $d$) | $100\%$ | Polynomial values $2\Phi(n)$, gap $\asymp X^{1-1/d}$ | Classical polynomial baseline; Vinogradov constant $\exp(c s d \log d)$ blocks growing degree |
| **Brüdern–Perelli (1998)** (*Ann. Inst. Fourier* 48) | **GRH-free ZFC** | $\exp((\log X)^{2/3+\varepsilon})$ | $100\%$ | Smooth sequence $\lfloor \exp((\log n)^\gamma)\rfloor$ ($1 < \gamma < 3/2$), dispersed | **Previous 28-year GRH-free ZFC record** (Thm 2 exp-sum bound formalized on `palomar-registry.org`) |
| **Languasco–Perelli (1994)** / `ShortIntervals.lean` | **Uses GRH** (now unconditional via `grh-lean`) | $(\log X)^3$ (dyadic union of $(2^k, 2^k + C k^2]$) | Positive prop. ($\ge c$) | **Clustered** in windows of width $O(\log^2 X)$, min gap $2$, max energy $E_2 \asymp H^3$ | Gives $(\log X)^3$ positive-density sequence if short-interval clustering is allowed |
| **Kaczorowski–Perelli–Pintz (1993; Corrigendum 1995)** | **Uses GRH** (now unconditional via `grh-lean`) | $(\log X)^{7+\varepsilon}$ (dyadic union of $(2^k, 2^k + k^{6+\varepsilon}]$) | **$100\%$** | **Clustered** in windows of width $(\log X)^{6+\varepsilon}$ ($E(x,H) \ll \sqrt{H}\log^3 x$), min gap $2$ | **Already gives unconditional clustered polylog $100\%$-Goldbach** once GRH is proved |
| **`goldbach-frontier` (`DoubleSieve` & `Main8.lean`, Dec 2026)** | **Imports `grh-lean`** (100% Lean-checked, 0 lemma gaps) | $X^{(29/225+\varepsilon)/k}$ (fixed-$k$ $B_k$) **and** $(\log X)^{2B+2}$ (large-step AP) | **$100\%$** | Uniform-in-step $d$ progression bound $\le C\sqrt{H}(\log 2X)^B$; choosing $d_k \asymp 2^k / k^{2B+1}$ gives **min gap $\asymp X/(\log X)^{2B+1}$** (linear AP, max energy $E_2 \asymp H^3$, unoptimized $2B+2 \ge 30$) | **Already gives unconditional, maximally dispersed polylog $100\%$-Goldbach on large-step APs** (end-to-end kernel-checked) |
| **This repo — Theorem 1** | **GRH-free & effective ZFC** (no `grh-lean`, no Siegel) | **$(\log X)^{1 + 3/\delta}$** (sharpened: $(\log X)^{1 + (1+\varepsilon)/\delta}$) | **$100\%$** | Prime-free $\mathbb{F}_{2^{rs}}/\mathbb{F}_{2^r}$ Bose–Chowla $B_{s_k}$-set, **minimal energy** $E_{s_k} \le s_k! Z^{s_k}$, globally spread | **Breaks the 28-year GRH-free ZFC barrier** $\exp((\log X)^{2/3+\varepsilon}) \to (\log X)^C$ (4 classical analytic inputs in `Challenge.lean`) |
| **This repo — Theorem 2** | **Uses Dirichlet GRH** (`dirichlet_grh` / `grh-lean`) | **$(\log X)^{10+\varepsilon}$ / $(\log X)^{8.2+\varepsilon}$** (and **$(\log X)^{5+2\varepsilon}$** box) | **$100\%$** ($\ge 29.5\%$ on box) | Non-linear $B_{s_k}$-set ($(\log X)^{8.2+\varepsilon}$, globally spread) & $100\%$-composite Fibonacci product box (strict min gap $\asymp X^{1/2}/H$) | **Explicit small polylog exponents** on minimal-energy $B_s$ and multiplicative composite sets (1 GRH analytic input in `Challenge.lean`) |
| **Open Frontier (Natural Digital Targets)** | Even with proved GRH (`grh-lean`) | $(\log X)^m$ ($m$-bit evens, $m \ge 2$) or $\log_2 X$ ($\{2^k\}$) | **Open** | Predetermined binary support (no finite-field or AP tailoring allowed) | **Theorem 3 Riesz-product wall** blocks circle-method minor-arc $L^\infty$ bounds; genuine gateway toward single-$N$ `1+1` |

---

## Reproducing All Checks

### 1. Lean 4 Build and Axiom Check
```bash
cd lean
lake build
lake env lean scripts/check_axioms.lean
```

### 2. Python Numerical Verification (Zero External Dependencies)
```bash
python3 verification/verify_polylog_goldbach.py
```
Verifies both prime-field $\mathbb{F}_{p^s}/\mathbb{F}_p$ (9 pairs up to $Q = 1330$) and prime-free characteristic-2 $\mathbb{F}_{2^{rs}}/\mathbb{F}_{2^r}$ (8 pairs up to $Q = 4095$) for exact $B_s$ structure, exact $2s$-th moment $\le s! \, q^s$, exhaustive Katz (1989) character-sum bounds across all $Q - 1$ nontrivial characters, exact DFT $\ell^1$ norms and reconstruction error ($\le 2\times 10^{-13}$), discrete-log modular equidistribution, 100% binary Goldbach on $\mathcal{E}_k$, GRH Fibonacci box collision-freeness, and Riesz-product minor-arc constants.

### 3. Paper Compilation
```bash
cd paper
make
```
