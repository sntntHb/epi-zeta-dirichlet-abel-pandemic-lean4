#!/usr/bin/env python3
"""
Build a self-contained print-ready HTML manuscript with embedded vector SVGs
for headless Chrome PDF export (paper/manuscript.pdf).
"""

from __future__ import annotations
from pathlib import Path
import base64

ROOT = Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
FIG_DIR = ROOT / "figures"


def embed_svg(name: str) -> str:
    raw = (FIG_DIR / name).read_bytes()
    b64 = base64.b64encode(raw).decode("ascii")
    return f"data:image/svg+xml;base64,{b64}"


def main() -> int:
    fig1 = embed_svg("fig1_zeta_threshold_and_euler_sandwich.svg")
    fig2 = embed_svg("fig2_covid_excess_mortality_by_vaccination.svg")
    fig3 = embed_svg("fig3_abel_early_rollout_validation.svg")
    fig4 = embed_svg("fig4_cauchy_schwarz_heavy_tail_peaks.svg")

    doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<title>Zeta-Dirichlet Epidemic Network Theory (Riemann-8K-Inspired Lean 4 Formalization and 2020-2024 Global Excess-Mortality Validation)</title>
<style>
  @page {{ size: A4; margin: 18mm 17mm 18mm 17mm; }}
  body {{ font-family: 'Georgia', 'Times New Roman', serif; color: #0f172a; line-height: 1.5; font-size: 10.3pt; margin: 0; }}
  h1 {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 15.8pt; line-height: 1.25; margin: 0 0 6pt 0; color: #0f172a; }}
  .subtitle {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 10.5pt; color: #334155; margin-bottom: 10pt; font-weight: 600; }}
  .meta {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 8.8pt; color: #475569; border-bottom: 1.5px solid #cbd5e1; padding-bottom: 8pt; margin-bottom: 12pt; }}
  h2 {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 12pt; color: #1e3a8a; border-bottom: 1px solid #e2e8f0; padding-bottom: 3pt; margin-top: 14pt; margin-bottom: 7pt; page-break-after: avoid; }}
  p {{ margin: 0 0 7pt 0; text-align: justify; }}
  .abstract {{ background: #f8fafc; border-left: 3.5px solid #1d4ed8; padding: 9pt 11pt; margin: 10pt 0 12pt 0; font-size: 9.6pt; }}
  table {{ width: 100%; border-collapse: collapse; margin: 8pt 0 10pt 0; font-family: 'Segoe UI', Arial, sans-serif; font-size: 8.6pt; }}
  th, td {{ border: 1px solid #cbd5e1; padding: 4.5pt 6pt; text-align: left; }}
  th {{ background: #f1f5f9; font-weight: 700; color: #0f172a; }}
  figure {{ margin: 10pt 0 12pt 0; page-break-inside: avoid; text-align: center; }}
  figure img {{ width: 100%; height: auto; border: 1px solid #e2e8f0; border-radius: 4px; }}
  figcaption {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 8.3pt; color: #475569; margin-top: 4pt; text-align: left; }}
  code {{ font-family: 'Consolas', 'Courier New', monospace; font-size: 8.5pt; background: #f1f5f9; padding: 1pt 3pt; border-radius: 2px; }}
  ul {{ margin: 4pt 0 8pt 16pt; padding: 0; }}
  li {{ margin-bottom: 3.5pt; }}
  .callout {{ background: #fff7ed; border-left: 3.5px solid #ea580c; padding: 8pt 10pt; margin: 9pt 0; font-size: 9.4pt; }}
</style>
</head>
<body>
<h1>Zeta–Dirichlet Epidemic Network Theory: Truncated Riemann-Zeta Scale-Free Threshold Collapse, Euler-Product Intervention Layering, Abel Summation-by-Parts Rollout Bounds, and Weighted Cauchy–Schwarz Heterogeneity</h1>
<div class="subtitle">Riemann-8K–Inspired Lean 4.36.0 Formalization and 2020–2024 Global Excess-Mortality Open-Data Validation</div>
<div class="meta">
  <strong>Author:</strong> Keito Takeyama &nbsp;|&nbsp;
  <strong>Date:</strong> December 24, 2026 &nbsp;|&nbsp;
  <strong>Lean 4.36.0:</strong> 2,103 lines · 196 theorems/lemmas · 620 audited declarations · 0 non-standard axioms<br/>
  <strong>Repository:</strong> https://github.com/sntntHb/epi-zeta-dirichlet-abel-pandemic-lean4 (Release v1.0.0)
</div>

<div class="abstract">
  <strong>Abstract.</strong> Inspired methodologically by the structured intermediate-lemma architecture of the <code>Riemann-8K</code> analytic-number-theory Lean 4 benchmark (<code>waltonfuture/Riemann-8K</code>, Dec 2026), we present a standalone, machine-checked Lean 4.36.0 formalization (<code>ZetaDirichletAbelEpidemic.lean</code>, 2,103 lines, 196 theorems/lemmas, zero external imports beyond <code>Init</code>, zero non-standard axioms across 620 audited declarations) over a custom ordered-field class (<code>ZetaEpidemicField</code>) instantiated on an exact rational quotient field (<code>RatQ</code>). We prove: (1) truncated Riemann-zeta scale-free threshold collapse (&lambda;<sub>c</sub>(2<sup>m</sup>, 3) = Z<sub>2<sup>m</sup></sub>(2)/H<sub>2<sup>m</sup></sub> &lt; 4/(2+m) via telescoping Z<sub>N</sub>(2) &lt; 2 and Oresme dyadic H<sub>2<sup>m</sup></sub> &ge; 1 + m/2); (2) Euler-product intervention layering sandwich (1 &minus; &sum;e<sub>k</sub> &le; &prod;(1 &minus; e<sub>k</sub>) &le; (1 + &sum;e<sub>k</sub>)<sup>&minus;1</sup>); (3) exact discrete Abel summation-by-parts and rollout timing dominance; and (4) general finite-sum weighted Cauchy–Schwarz heterogeneity (R<sub>0</sub><sup>net</sup> &ge; R<sub>0</sub><sup>hom</sup>) and weighted AM–HM bounds. Confronting these theorems with live 2020–2024 OWID/WMD/HMD data (n = 117 paired countries; n = 125 peak-mortality countries), Delta-wave excess mortality dropped 66.2% (2.95&times;) between &lt;50% and &ge;75% end-2021 vaccination (+40.12% vs. +13.58%, &rho; = &minus;0.5365), early adopters (&ge;40% by Jul 1, 2021) suffered 2.23&times; lower Delta excess mortality (+16.04% vs. +35.71%, &rho; = &minus;0.5152), and cross-national peak excess mortality exhibits heavy-tailed heterogeneity &kappa; = &langle;x<sup>2</sup>&rangle;/&langle;x&rangle;<sup>2</sup> = 1.3728 &gt; 1.
</div>

<h2>1. Riemann-8K–Inspired Formal Verification Architecture</h2>
<p><code>ZetaDirichletAbelEpidemic.lean</code> adopts an intermediate-lemma proof architecture inspired by <code>Riemann-8K</code>, building standalone (<code>Init</code>-only) from a verified polynomial normalizer (<code>poly_eq_of_norm</code>) and exact rational quotient field (<code>RatQ</code>) up to five concrete epidemiological witnesses. Independent verification in <code>verify_all.py</code> confirms all 5 witnesses and 10,000 exact <code>fractions.Fraction</code> randomized trials.</p>

<table>
  <thead><tr><th>Formalization Metric</th><th>Verified Result</th><th>Audit Status</th></tr></thead>
  <tbody>
    <tr><td>Toolchain &amp; Dependencies</td><td>Lean 4.36.0 (<code>Init</code>-only, 0 external imports)</td><td>Pass</td></tr>
    <tr><td>Source Size &amp; Declarations</td><td>2,103 lines · 196 theorems/lemmas · 43 defs/structures · 11 instances</td><td>Pass</td></tr>
    <tr><td>Axiom Hygiene (<code>Audit.lean</code>)</td><td>620 audited declarations · 0 non-standard axioms</td><td>Pass (<code>BAD_AXIOMS=0</code>)</td></tr>
    <tr><td>Forbidden Tokens</td><td>0 occurrences of <code>sorry</code>, <code>admit</code>, <code>axiom</code>, <code>unsafe</code>, <code>partial</code></td><td>Pass</td></tr>
  </tbody>
</table>

<h2>2. Machine-Checked Theorems (Parts I–IV)</h2>
<p><strong>Parts I–II:</strong> Theorems <code>zeta2Sum_le_two_sub_inv</code>, <code>harmonicSum_pow2_ge</code>, and <code>scale_free_gamma3_threshold_bound</code> prove the Pastor-Satorras–Vespignani scale-free threshold collapse &lambda;<sub>c</sub>(2<sup>m</sup>, 3) &lt; 4/(2+m). Theorems <code>eulerLayer_bernoulli_lower_bound</code> and <code>eulerLayer_reciprocal_upper_bound</code> establish the exact two-sided Euler-product sandwich for stacked independent interventions.</p>

<figure>
  <img src="{fig1}" alt="Figure 1: Scale-Free Threshold Collapse and Euler-Product Sandwich"/>
  <figcaption><strong>Figure 1.</strong> Truncated Riemann-zeta scale-free threshold collapse &lambda;<sub>c</sub>(2<sup>m</sup>, 3) &lt; 4/(2+m) (Panel A) and exact Euler-product intervention layering sandwich (Panel B).</figcaption>
</figure>

<p><strong>Parts III–IV:</strong> Theorems <code>abel_summation_by_parts</code>, <code>cumExcessMortality_abel_form</code>, and <code>rollout_dominance_reduces_mortality</code> prove that faster early vaccination strictly lowers cumulative excess mortality even for identical terminal coverage. Theorems <code>weighted_cauchy_schwarz</code>, <code>network_heterogeneity_never_lowers_r0</code>, and <code>weighted_am_hm_bound</code> establish purely algebraic heterogeneity amplification with zero square-root axioms.</p>

<h2>3. Empirical Open-Data Validation (2020–2024 OWID / WMD / HMD)</h2>
<p><code>scripts/validate_open_data.py</code> streamed two live public datasets in memory (SHA-256 prefixes: <code>21b5c5ba...</code>, <code>6a38a172...</code>).</p>

<table>
  <thead><tr><th>Empirical Stratum (2020–2024 OWID / WMD / HMD)</th><th>Sample</th><th>Delta (2021-H2) Median</th><th>Combined Median</th></tr></thead>
  <tbody>
    <tr><td>End-2021 Vaccination &lt; 50%</td><td>n = 31</td><td><strong>+40.12%</strong></td><td>+26.76%</td></tr>
    <tr><td>End-2021 Vaccination 50–75%</td><td>n = 51</td><td>+26.09%</td><td>+19.94%</td></tr>
    <tr><td>End-2021 Vaccination &ge; 75%</td><td>n = 35</td><td><strong>+13.58%</strong> (2.95&times; drop)</td><td>+14.49%</td></tr>
    <tr><td>Mid-2021 (Jul 1) Slow Rollout (&lt; 15%)</td><td>n = 31</td><td><strong>+35.71%</strong></td><td>&mdash;</td></tr>
    <tr><td>Mid-2021 (Jul 1) Fast Early (&ge; 40%)</td><td>n = 49</td><td><strong>+16.04%</strong> (2.23&times; lower)</td><td>&mdash;</td></tr>
  </tbody>
</table>

<figure>
  <img src="{fig2}" alt="Figure 2: Global COVID-19 Excess Mortality by Vaccination"/>
  <figcaption><strong>Figure 2.</strong> 2021-H2 Delta-wave and 2021H2–2022H1 combined excess mortality stratified by end-2021 vaccination coverage across n = 117 countries (Spearman &rho; = &minus;0.5365).</figcaption>
</figure>

<figure>
  <img src="{fig3}" alt="Figure 3: Abel Early Rollout Timing Validation"/>
  <figcaption><strong>Figure 3.</strong> Empirical validation of Part III's Abel rollout timing theorem: July 1, 2021 vaccination speed vs. 2021-H2 Delta excess mortality across n = 117 countries (Spearman &rho; = &minus;0.5152).</figcaption>
</figure>

<figure>
  <img src="{fig4}" alt="Figure 4: Cauchy-Schwarz Heavy-Tail Peak Excess Mortality"/>
  <figcaption><strong>Figure 4.</strong> Heavy-tailed distribution of 2020–2022 peak excess mortality across n = 125 countries, yielding empirical Cauchy–Schwarz heterogeneity ratio &kappa; = &langle;x<sup>2</sup>&rangle;/&langle;x&rangle;<sup>2</sup> = 1.3728 &gt; 1.</figcaption>
</figure>

<h2>4. Scope, Empirical Exceptions &amp; Limitations</h2>
<div class="callout">
  <strong>Scientific Scope Note:</strong> Machine-checked Lean 4 theorems verify deductive properties of idealized network, Euler-layer, Abel rollout, and heterogeneity models. They do <em>not</em> constitute a "Formal Resolution" of real-world pandemic control, nor is this repository part of <code>Riemann-8K</code> or a proof of the Riemann Hypothesis.
</div>
<ul>
  <li><strong>High-Vaccination Exceptions (14/35 countries &ge;75% end-2021 had &gt;20% combined excess mortality):</strong> <strong>Cuba</strong> (94.5% end-2021, +95.5% Delta) had only 25.3% coverage by Jul 1, 2021—directly illustrating Part III's Abel timing effect. <strong>Malaysia</strong> (17.7% mid-2021, +39.6% combined), <strong>Brunei</strong> (15.9% mid-2021, +35.3% Omicron-exit), <strong>Aruba</strong> (+49.8%), <strong>Costa Rica</strong> (+33.4%), <strong>Ecuador</strong> (+28.2%), <strong>Chile</strong> (+28.1%), and <strong>UAE</strong> (+26.8%) reflect late timing, vaccine-platform efficacy differences, demographic age structure, and zero-COVID exit waves.</li>
  <li><strong>Model &amp; Data Idealizations:</strong> Excess mortality P-scores combine direct and indirect pandemic mortality and depend on 2015–2019 baseline stability; independent Euler layers neglect behavioral risk compensation.</li>
</ul>

<h2>References</h2>
<p style="font-size: 8.8pt; line-height: 1.4;">
[1] Pastor-Satorras, R., &amp; Vespignani, A. (2001). Epidemic spreading in scale-free networks. <em>Phys. Rev. Lett.</em>, 86(14), 3200–3203.<br/>
[2] Karlinsky, A., &amp; Kobak, D. (2021). Tracking excess mortality across countries during the COVID-19 pandemic with the World Mortality Dataset. <em>eLife</em>, 10, e69336.<br/>
[3] Mathieu, E., et al. (2021). A global database of COVID-19 vaccinations. <em>Nature Human Behaviour</em>, 5, 947–953.<br/>
[4] <code>waltonfuture/Riemann-8K</code> (2026). <em>Riemann-8K: Lean 4 Analytic Number Theory Intermediate-Theorem Proof Corpus</em>.
</p>
</body>
</html>
"""
    out_html = PAPER_DIR / "manuscript_print.html"
    out_html.write_text(doc, encoding="utf-8")
    print(f"WROTE {out_html} ({out_html.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
