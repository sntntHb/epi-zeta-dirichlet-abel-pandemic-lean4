# Zeta–Dirichlet Epidemic Network Theory (Lean 4 Formalization & 2020–2024 Open-Data Validation)

[![Verify Lean 4](https://github.com/sntntHb/epi-zeta-dirichlet-abel-pandemic-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/epi-zeta-dirichlet-abel-pandemic-lean4/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25586856.svg)](https://doi.org/10.5281/zenodo.25586856)

**Riemann-8K–inspired standalone Lean 4.36.0 formalization** of four analytic-number-theory–inspired pillars of mathematical epidemiology—truncated Riemann-zeta scale-free threshold collapse, Euler-product intervention layering, discrete Abel summation-by-parts rollout bounds, and weighted Cauchy–Schwarz heterogeneity—paired with live 2020–2024 global excess-mortality and vaccination open-data validation.

## Key Artifacts

- **Lean 4.36.0 Proof (`Init`-only):** [`ZetaDirichletAbelEpidemic.lean`](ZetaDirichletAbelEpidemic.lean) — **2,103 lines**, **196 theorems/lemmas**, **43 definitions/structures**, **11 instances**, **620 audited declarations**, **0 non-standard axioms**, **0 warnings**, **0 errors**.
- **Exact-Rational Verification Suite:** [`verify_all.py`](verify_all.py) — confirms all 5 certified `RatQ` witnesses, 10,000 exact `fractions.Fraction` randomized trials, and Lean hygiene checks.
- **Live Open-Data Validation:** [`scripts/validate_open_data.py`](scripts/validate_open_data.py) → [`data/validation_results.json`](data/validation_results.json) (streams OWID / World Mortality Dataset / HMD data in memory; no raw CSVs stored).
- **Manuscript & Figures:** [`paper/PAPER.md`](paper/PAPER.md), [`paper/manuscript.tex`](paper/manuscript.tex), [`paper/manuscript.pdf`](paper/manuscript.pdf), and 4 vector SVGs in [`figures/`](figures/).

## Highlighted Machine-Checked Theorems

1. **Part I — Truncated Riemann-Zeta Scale-Free Threshold Collapse:**
   - `zeta2Sum_le_two_sub_inv`: $Z_N(2) = \sum_{k=1}^N k^{-2} \le 2 - 1/N < 2$.
   - `harmonicSum_pow2_ge`: $1 + m/2 \le H_{2^m}$ (Oresme dyadic block lower bound).
   - `scale_free_gamma3_threshold_bound`: $\lambda_c(2^m, 3) = Z_{2^m}(2)/H_{2^m} < 4 / (2 + m)$.
2. **Part II — Euler-Product Intervention Layering:**
   - `eulerLayer_bernoulli_lower_bound` & `eulerLayer_reciprocal_upper_bound`: $1 - \sum e_k \le \prod_{k=0}^{n-1}(1 - e_k) \le (1 + \sum e_k)^{-1}$.
3. **Part III — Abel Summation-by-Parts & Rollout Timing Dominance:**
   - `abel_summation_by_parts`, `cumExcessMortality_abel_form`, `rollout_dominance_reduces_mortality`.
4. **Part IV — Weighted Cauchy–Schwarz Heterogeneity & AM–HM Bounds:**
   - `weighted_cauchy_schwarz` (algebraic, zero square roots), `network_heterogeneity_never_lowers_r0`, `weighted_am_hm_bound`.

## Empirical Summary (2020–2024 OWID / WMD / HMD)

- **Delta-Wave Excess Mortality ($n = 117$):** Median P-score fell **66.2% (2.95×)** from **+40.12%** (`<50%` end-2021 vacc, $n=31$) to **+13.58%** (`≥75%`, $n=35$; Spearman $\rho = -0.5365$).
- **Abel Early-Rollout Timing ($n = 117$):** Fast early adopters (`≥40%` by July 1, 2021; $n=49$) had **2.23× lower** Delta excess mortality (**+16.04%** vs. **+35.71%** for `<15%`, $n=31$; $\rho = -0.5152$).
- **Heavy-Tailed Peak Heterogeneity ($n = 125$):** Empirical Cauchy–Schwarz ratio $\kappa = \langle x^2 \rangle / \langle x \rangle^2 = \mathbf{1.3728} > 1$.

## Reproducibility

```bash
lean ZetaDirichletAbelEpidemic.lean
python3 verify_all.py
python3 scripts/validate_open_data.py
python3 scripts/generate_figures.py
```

## Scope & Limitations

Machine-checked theorems establish deductive properties of idealized mathematical models and do **not** constitute a "Formal Resolution" of real-world pandemic control. The structured intermediate-lemma proof style is inspired methodologically by `Riemann-8K` (`waltonfuture/Riemann-8K`, Dec 2026); this repository is an independent mathematical epidemiology project and does not prove the Riemann Hypothesis.

## Citation & Permanent Archive
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25586856`](https://doi.org/10.5281/zenodo.25586856)
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25586855`](https://doi.org/10.5281/zenodo.25586855)
