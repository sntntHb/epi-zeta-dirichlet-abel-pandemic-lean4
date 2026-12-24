# Zeta–Dirichlet Epidemic Network Theory: Truncated Riemann-Zeta Scale-Free Threshold Collapse, Euler-Product Intervention Layering, Abel Summation-by-Parts Rollout Bounds, and Weighted Cauchy–Schwarz Heterogeneity

**Riemann-8K–Inspired Lean 4.36.0 Formalization and 2020–2024 Global Excess-Mortality Open-Data Validation**

- **Author:** Keito Takeyama
- **Date:** December 24, 2026
- **Repository:** https://github.com/sntntHb/epi-zeta-dirichlet-abel-pandemic-lean4 (Release `v1.0.0`)
- **Lean 4 Artifact:** [`ZetaDirichletAbelEpidemic.lean`](../ZetaDirichletAbelEpidemic.lean) (`Init`-only, 2,103 lines, 196 theorems/lemmas, 43 definitions/structures, 11 instances, 620 audited declarations, 0 non-standard axioms, 0 warnings, 0 errors)

---

## Abstract

Inspired methodologically by the structured intermediate-lemma architecture of the **Riemann-8K** analytic-number-theory Lean 4 benchmark (`waltonfuture/Riemann-8K`, December 2026), we develop and machine-verify a standalone Lean 4.36.0 formalization of **Zeta–Dirichlet Epidemic Network Theory** over a custom ordered-field class (`ZetaEpidemicField`) instantiated on an exact rational quotient field (`RatQ`). Without any external imports beyond Lean's core `Init` library, `ZetaDirichletAbelEpidemic.lean` proves 196 theorems and lemmas across four analytic-number-theory–inspired pillars of mathematical epidemiology:

1. **Truncated Riemann-Zeta Scale-Free Threshold Collapse (Part I):** Using a telescoping upper bound on the truncated Basel series ($Z_N(2) = \sum_{k=1}^N k^{-2} \le 2 - 1/N < 2$) and an Oresme dyadic lower bound on the harmonic series ($H_{2^m} \ge 1 + m/2$), we machine-prove the Pastor-Satorras–Vespignani scale-free epidemic threshold collapse for power-law degree exponent $\gamma = 3$: $\lambda_c(2^m, 3) = Z_{2^m}(2) / H_{2^m} < 4 / (2 + m)$, proving analytically that the epidemic threshold vanishes as network size $N = 2^m$ grows.
2. **Euler-Product Intervention Layering (Part II):** Modeling $n$ independent non-pharmaceutical and pharmaceutical control layers with efficacies $e_k \in [0, 1)$ as a truncated Euler-style product $\Pi_n = \prod_{k=0}^{n-1}(1 - e_k)$, we prove the exact two-sided analytic sandwich $1 - \sum e_k \le \Pi_n \le (1 + \sum e_k)^{-1}$ (Bernoulli lower bound and reciprocal upper bound), strict layer-addition reduction, and diminishing marginal returns.
3. **Abel Summation-by-Parts Rollout Bounds (Part III):** Proving the exact discrete Abel summation-by-parts identity $\sum_{t=0}^{n-1} a_t b_t = A_n b_n + \sum_{t=0}^{n-1} A_{t+1}(b_t - b_{t+1})$, we apply it to cumulative epidemic excess mortality under a time-varying vaccination rollout $v_t$ and prove **Rollout Timing Dominance**: for any non-increasing baseline hazard, strictly faster early vaccination ($v_t^{(1)} \ge v_t^{(2)}$ for all $t$) strictly reduces cumulative mortality even when both countries converge to identical final coverage.
4. **Weighted Cauchy–Schwarz Heterogeneity & AM–HM Bounds (Part IV):** Proving the general finite-sum weighted Cauchy–Schwarz inequality $(\sum w_k x_k y_k)^2 \le (\sum w_k x_k^2)(\sum w_k y_k^2)$ with zero square-root axioms, we prove that contact-network heterogeneity never lowers the basic reproduction number ($\langle k^2 \rangle / \langle k \rangle \ge \langle k \rangle$, i.e., $R_0^{\mathrm{net}} \ge R_0^{\mathrm{hom}}$) and establish the weighted AM–HM transmission bound.

All 196 Lean theorems are complemented by 5 certified `RatQ` concrete witnesses and 10,000 exact `fractions.Fraction` randomized trials in [`verify_all.py`](../verify_all.py). Confronting these theoretical predictions with two live public Our World in Data / World Mortality Dataset / HMD datasets (2020–2024; $n = 117$ countries with paired vaccination and excess mortality, $n = 125$ countries for peak-mortality heavy-tail analysis), we find: (i) during the 2021-H2 Delta wave, countries with end-2021 vaccination $\ge 75\%$ ($n=35$) had median excess mortality of **+13.58%** versus **+40.12%** for $<50\%$ ($n=31$)—a **66.2% (2.95×) reduction** (Spearman $\rho = -0.5365$); (ii) directly validating Part III's Abel timing theorem, fast early adopters ($\ge 40\%$ vaccinated by July 1, 2021; $n=49$) experienced **+16.04%** median Delta excess mortality versus **+35.71%** for slow adopters ($<15\%$; $n=31$, **2.23× lower**, $\rho = -0.5152$); and (iii) cross-national peak excess mortality exhibits a pronounced heavy tail with empirical second-moment heterogeneity ratio $\kappa = \langle x^2 \rangle / \langle x \rangle^2 = \mathbf{1.3728} > 1$ ($\text{CV}^2 = 0.3728$). We explicitly document high-vaccination exceptions (such as Cuba, Aruba, Malaysia, and Brunei) and emphasize that machine-checked theorems verify deductive properties of idealized mathematical models rather than constituting a "Formal Resolution" of real-world pandemic control.

---

## 1. Methodological Inspiration from Riemann-8K and Verification Architecture

Recent formal-mathematics benchmarks—most notably **Riemann-8K** (`waltonfuture/Riemann-8K`, December 2026), which extracts 8,058 verified Lean 4 proof demonstrations across 4,139 intermediate theorems in analytic number theory (Dirichlet series, Euler products, functional equations, and analytic inequalities)—demonstrate that decomposing deep analytic arguments into clean, reusable intermediate lemmas substantially strengthens formal verification reliability. Here we adopt that **intermediate-lemma architectural discipline** inside mathematical epidemiology, building a self-contained proof stack from first principles:

- **Zero External Dependencies:** `ZetaDirichletAbelEpidemic.lean` imports nothing beyond Lean 4.36.0's built-in `Init`.
- **Custom Algebraic Kernel:** Defines `ZetaEpidemicField`, a complete ordered-field class (with verified polynomial normalizer `poly_eq_of_norm` and `ofNatZ` natural embedding) instantiated on an exact rational quotient field `RatQ`.
- **Axiom & Token Hygiene:** Automated auditing via `Audit.lean` verifies all **620 declarations** depend solely on Lean's standard kernel axioms (`propext`, `Quot.sound`, `Classical.choice`—zero `sorry`, `admit`, `axiom`, `unsafe`, `partial`, or `native_decide`).

| Verification Dimension | Measured Result | Status |
|---|---|---|
| Lean Toolchain | `leanprover/lean4:v4.36.0` (`Init`-only) | Pass (0 warnings, 0 errors) |
| Formalization Scale | 2,103 lines · 196 theorems/lemmas · 43 defs/structures · 11 instances | Pass |
| Axiom Audit (`Audit.lean`) | 620 audited declarations · `BAD_AXIOMS = 0` | Pass |
| Exact-Rational Verification | 5 certified `RatQ` witnesses + 10,000 exact `Fraction` randomized trials | Pass (`verify_all.py`) |

---

## 2. Machine-Checked Theorems (Parts I–V)

### Part I: Truncated Riemann-Zeta Sums, Oresme Dyadic Bounds, and Scale-Free Threshold Collapse
For a truncated power-law contact network $P(k) \propto k^{-\gamma}$ on degrees $k \in \{1, \dots, N\}$, the first two moments are proportional to the truncated Riemann-zeta partial sums $Z_N(\gamma - 1)$ and $Z_N(\gamma - 2)$. At the critical Barabási–Albert exponent $\gamma = 3$, the Pastor-Satorras–Vespignani epidemic threshold is $\lambda_c(N, 3) = \langle k \rangle / \langle k^2 \rangle = Z_N(2) / H_N$, where $Z_N(2) = \sum_{k=1}^N k^{-2}$ and $H_N = \sum_{k=1}^N k^{-1}$.
- `zeta2Sum_le_two_sub_inv`: $\forall N \ge 1,\ Z_N(2) \le 2 - 1/N < 2$ (telescoping via $1/(k+1)^2 < 1/(k(k+1)) = 1/k - 1/(k+1)$).
- `harmonicSum_pow2_ge`: $\forall m \in \mathbb{N},\ 1 + m/2 \le H_{2^m}$ (Oresme dyadic block grouping).
- `scale_free_gamma3_threshold_bound`: $\forall m \in \mathbb{N},\ \lambda_c(2^m, 3) < 4 / (2 + m)$, proving threshold collapse as $m \to \infty$.

### Part II: Euler-Product Intervention Layering
For $n$ independent control layers with efficacies $e_k \in [0, 1)$, the residual transmission factor is $\Pi_n = \prod_{k=0}^{n-1}(1 - e_k)$.
- `eulerLayer_bernoulli_lower_bound`: $1 - \sum_{k=0}^{n-1} e_k \le \Pi_n$.
- `eulerLayer_reciprocal_upper_bound`: $\Pi_n \le \left(1 + \sum_{k=0}^{n-1} e_k\right)^{-1}$ (via $(1 - e)(1 + e) = 1 - e^2 \le 1$).
- `eulerLayer_strict_reduction` and `eulerLayer_diminishing_returns`: adding any positive-efficacy layer strictly reduces residual transmission, while marginal absolute reduction shrinks as prior layers accumulate.

![Figure 1: Scale-free threshold collapse and Euler-product sandwich](../figures/fig1_zeta_threshold_and_euler_sandwich.svg)

### Part III: Abel Summation-by-Parts and Rollout Timing Dominance
- `abel_summation_by_parts`: $\sum_{t=0}^{n-1} a_t b_t = A_n b_n + \sum_{t=0}^{n-1} A_{t+1}(b_t - b_{t+1})$, where $A_k = \sum_{j=0}^{k-1} a_j$.
- `cumExcessMortality_abel_form`: exact Abel decomposition of cumulative excess mortality $\sum_{t=0}^{n-1} h_t(1 - \varepsilon v_t)$ into terminal cumulative baseline hazard and step-by-step vaccination increments.
- `rollout_dominance_reduces_mortality`: if $v_t^{(1)} \ge v_t^{(2)}$ for all $t$ with strict inequality at some step where baseline hazard $h_t > 0$, then cumulative mortality under rollout 1 is strictly lower than under rollout 2—even if both countries reach identical end-of-year coverage.

### Part IV: Weighted Cauchy–Schwarz Heterogeneity & AM–HM Bounds
- `weighted_cauchy_schwarz`: for non-negative weights $w_k \ge 0$, $(\sum w_k x_k y_k)^2 \le (\sum w_k x_k^2)(\sum w_k y_k^2)$ (proved purely algebraically over `ZetaEpidemicField` via the non-negative quadratic discriminant without square roots).
- `network_heterogeneity_never_lowers_r0`: $\langle k \rangle^2 \le \langle k^2 \rangle$, hence $R_0^{\mathrm{net}} = \tau \langle k^2 \rangle / \langle k \rangle \ge \tau \langle k \rangle = R_0^{\mathrm{hom}}$.
- `weighted_am_hm_bound`: $(\sum w_k)^2 \le (\sum w_k x_k)(\sum w_k / x_k)$ for $x_k > 0$.

### Part V: Certified `RatQ` Concrete Witnesses
Five exact rational theorems (`witness_zeta_gamma3_m3`, `witness_euler_three_layers`, `witness_abel_early_vs_late_rollout`, `witness_cauchy_schwarz_two_group`, `witness_am_hm_two_group`) instantiate Parts I–IV on concrete numerical examples and are independently cross-checked in [`verify_all.py`](../verify_all.py).

---

## 3. Empirical Open-Data Validation (2020–2024 Global Excess Mortality)

[`scripts/validate_open_data.py`](../scripts/validate_open_data.py) streams two public Our World in Data datasets in memory (zero raw CSV files stored in the repository) and writes reproducible metrics to [`data/validation_results.json`](../data/validation_results.json):

- **Excess Mortality P-Scores (HMD / Karlinsky & Kobak WMD via OWID):** `495,356` bytes, `14,529` rows, SHA-256 `21b5c5ba1c4bbb0f...`
- **COVID-19 Vaccination Coverage (Mathieu et al. / OWID):** `2,827,337` bytes, `79,011` rows, SHA-256 `6a38a172f95a7cfa...`

### Test 1: Vaccination Coverage vs. 2021-H2 Delta & Combined Excess Mortality ($n = 117$)
| End-2021 Vaccination Stratum | $n$ | Delta (2021-H2) Median P-Score | Delta Mean | 2021H2–2022H1 Median |
|---|---:|---:|---:|---:|
| `< 50%` vaccinated | 31 | **+40.12%** | +43.06% | +26.76% |
| `50–75%` vaccinated | 51 | **+26.09%** | +30.29% | +19.94% |
| `≥ 75%` vaccinated | 35 | **+13.58%** (66.2% / 2.95× drop) | +18.21% | +14.49% |

Spearman rank correlations: $\rho = -0.5365$ (end-2021 vaccination vs. 2021-H2 Delta excess mortality) and $\rho = -0.3238$ (vs. combined 2021H2–2022H1 excess mortality).

![Figure 2: Global COVID-19 excess mortality by vaccination coverage](../figures/fig2_covid_excess_mortality_by_vaccination.svg)

### Test 2: Abel Early-vs-Late Rollout Speed by July 1, 2021 ($n = 117$)
| Mid-2021 (Jul 1) Vaccination Speed | $n$ | Delta (2021-H2) Median P-Score |
|---|---:|---:|
| Slow (`< 15%`) | 31 | **+35.71%** |
| Moderate (`15–40%`) | 37 | **+37.45%** |
| Fast Early (`≥ 40%`) | 49 | **+16.04%** (2.23× lower) |

Spearman $\rho = -0.5152$. Lowest-excess fast adopters include Gibraltar (−11.1%), Bhutan (+0.4%), Sweden (+2.2%), Liechtenstein (+4.5%), and Iceland (+5.5%); highest-excess slow adopters include Bahamas (+85.1%), Algeria (+84.3%), Nicaragua (+73.7%), Belarus (+64.9%), and Philippines (+64.6%).

![Figure 3: Empirical validation of Abel early-rollout dominance](../figures/fig3_abel_early_rollout_validation.svg)

### Test 3: Heavy-Tailed Peak Excess Mortality & Cauchy–Schwarz Moment Ratio ($n = 125$)
Across $n = 125$ countries with 2020–2022 excess-mortality records, mean peak P-score is **+114.40%** versus median **+94.32%**, with extreme right-tail peaks in Ecuador (+417.5%), Guadeloupe (+400.0%), French Polynesia (+326.3%), Macao (+295.3%), Mayotte (+283.3%), and Bolivia (+273.2%). The empirical Cauchy–Schwarz heterogeneity ratio is $\kappa = \langle x^2 \rangle / \langle x \rangle^2 = \mathbf{1.3728} > 1$ ($\text{CV}^2 = 0.3728$).

![Figure 4: Heavy-tailed peak excess mortality and Cauchy-Schwarz heterogeneity](../figures/fig4_cauchy_schwarz_heavy_tail_peaks.svg)

---

## 4. Scope, Empirical Exceptions & Limitations

> **Scientific Scope Statement:** The machine-checked theorems in `ZetaDirichletAbelEpidemic.lean` establish exact deductive properties of idealized epidemic network, Euler-layer, discrete Abel rollout, and moment-heterogeneity models. They do **not** constitute a "Formal Resolution" of real-world pandemic epidemiology, nor is this repository part of the `Riemann-8K` benchmark or a proof of the Riemann Hypothesis.

- **Documented High-Vaccination Exceptions (14/35 countries with $\ge 75\%$ end-2021 coverage had combined 2021H2–2022H1 excess mortality $> 20\%$):** Most notably **Cuba** (94.5% end-2021 vaccination, +95.5% Delta P-score) had only 25.3% coverage by July 1, 2021 and suffered a severe Q3 Delta surge *before* its domestic rollout completed—an empirical illustration of Part III's Abel timing theorem. Similarly, **Malaysia** (17.7% mid-2021 → 75.0% end-2021; +39.6% combined) and **Brunei** (15.9% → 89.1%; +35.3% combined, driven by Omicron exit from zero-COVID) as well as **Aruba** (+49.8%), **Costa Rica** (+33.4%), **Ecuador** (+28.2%), **Chile** (+28.1%), and **UAE** (+26.8%) reflect late rollout timing, vaccine-platform efficacy differences, demographic age structure, and zero-COVID exit waves.
- **Data & Model Idealizations:** Excess mortality P-scores conflate direct COVID-19 deaths with indirect healthcare-disruption mortality and depend on 2015–2019 baseline stability; the Euler-product model assumes independent intervention layers, whereas behavioral risk compensation can induce layer correlation.

---

## References

1. Pastor-Satorras, R., & Vespignani, A. (2001). Epidemic spreading in scale-free networks. *Physical Review Letters*, 86(14), 3200–3203.
2. Hardy, G. H., Littlewood, J. E., & Pólya, G. (1952). *Inequalities* (2nd ed.). Cambridge University Press.
3. Karlinsky, A., & Kobak, D. (2021). Tracking excess mortality across countries during the COVID-19 pandemic with the World Mortality Dataset. *eLife*, 10, e69336.
4. Mathieu, E., et al. (2021). A global database of COVID-19 vaccinations. *Nature Human Behaviour*, 5, 947–953.
5. `waltonfuture/Riemann-8K` (2026). *Riemann-8K: Lean 4 Analytic Number Theory Intermediate-Theorem Proof Corpus*.
