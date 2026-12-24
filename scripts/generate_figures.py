#!/usr/bin/env python3
"""
Generate 4 publication-grade vector SVG figures for:
Zeta-Dirichlet Epidemic Network Theory (Riemann-8K-Inspired Lean 4 Formalization
and 2020-2024 Global Excess-Mortality & Vaccination Open-Data Validation).
"""

from __future__ import annotations
import json
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parent.parent
DATA_PATH = ROOT / "data" / "validation_results.json"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)


def svg_header(w: int, h: int, title: str) -> list[str]:
    return [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">',
        f"  <title>{escape(title)}</title>",
        "  <style>",
        "    .bg { fill: #ffffff; }",
        "    .panel { fill: #f8fafc; stroke: #cbd5e1; stroke-width: 1; }",
        "    .grid { stroke: #e2e8f0; stroke-width: 1; stroke-dasharray: 3,3; }",
        "    .axis { stroke: #334155; stroke-width: 1.4; }",
        "    .title { font-family: 'Segoe UI', Arial, sans-serif; font-size: 15.5px; font-weight: 700; fill: #0f172a; }",
        "    .subtitle { font-family: 'Segoe UI', Arial, sans-serif; font-size: 11.6px; fill: #475569; }",
        "    .ptitle { font-family: 'Segoe UI', Arial, sans-serif; font-size: 13px; font-weight: 700; fill: #1e293b; }",
        "    .label { font-family: 'Segoe UI', Arial, sans-serif; font-size: 11px; fill: #334155; }",
        "    .tick { font-family: 'Segoe UI', Arial, sans-serif; font-size: 10px; fill: #475569; }",
        "    .annot { font-family: 'Segoe UI', Arial, sans-serif; font-size: 10.2px; font-weight: 600; fill: #0f172a; }",
        "    .legend { font-family: 'Segoe UI', Arial, sans-serif; font-size: 10px; fill: #1e293b; }",
        "  </style>",
        f'  <rect class="bg" x="0" y="0" width="{w}" height="{h}" rx="6"/>',
    ]


def polyline(points: list[tuple[float, float]], stroke: str, width: float = 2.4, dash: str = "") -> str:
    pts = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
    d = f' stroke-dasharray="{dash}"' if dash else ""
    return f'  <polyline fill="none" stroke="{stroke}" stroke-width="{width}"{d} points="{pts}"/>'


def build_fig1(data: dict) -> None:
    w, h = 980, 440
    out = svg_header(w, h, "Figure 1: Riemann-Zeta Scale-Free Threshold Collapse & Euler-Product NPI Sandwich")
    out.append('  <text class="title" x="24" y="28">Figure 1. Riemann-Zeta Scale-Free Threshold Collapse (Part I) &amp; Euler-Product NPI Sandwich (Part II)</text>')
    out.append('  <text class="subtitle" x="24" y="46">Exact Lean 4 analytic bounds: λ_c(2^m, 3) = Z(2)/H &lt; 4/(2+m) → 0 (Panel A) and 1−∑e ≤ ∏(1−e) ≤ 1/(1+∑e) (Panel B)</text>')

    zb = data["test4_theoretical_benchmarks"]["zeta_gamma3_dyadic_collapse"]
    eb = data["test4_theoretical_benchmarks"]["euler_product_sandwich"]

    # Panel A: Zeta threshold collapse vs m = 1..8
    ax0, ay0, aw, ah = 70, 82, 400, 295
    out.append(f'  <rect class="panel" x="{ax0}" y="{ay0}" width="{aw}" height="{ah}"/>')
    out.append(f'  <text class="ptitle" x="{ax0}" y="{ay0 - 10}">A. Scale-Free γ=3 Epidemic Threshold λ_c(2^m, 3)</text>')

    def mx(m: float) -> float:
        return ax0 + ((m - 1.0) / 7.0) * aw

    def my(val: float) -> float:
        return ay0 + ah - (val / 1.45) * ah

    for yv in [0.0, 0.25, 0.5, 0.75, 1.0, 1.25]:
        y = my(yv)
        out.append(f'  <line class="grid" x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{ax0-8}" y="{y+4:.1f}" text-anchor="end">{yv:.2f}</text>')
    for r in zb:
        x = mx(r["m"])
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{ay0}" x2="{x:.1f}" y2="{ay0+ah}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{ay0+ah+16}" text-anchor="middle">2^{r["m"]}</text>')

    pts_ub = [(mx(r["m"]), my(r["proved_upper_bound_4_over_2_plus_m"])) for r in zb]
    pts_ex = [(mx(r["m"]), my(r["exact_lambda_c"])) for r in zb]
    out.append(polyline(pts_ub, "#dc2626", 2.4, "5,3"))
    out.append(polyline(pts_ex, "#0f766e", 2.8))
    for r in zb:
        out.append(f'  <circle cx="{mx(r["m"]):.1f}" cy="{my(r["exact_lambda_c"]):.1f}" r="3.8" fill="#0f766e" stroke="#ffffff" stroke-width="1"/>')

    # Highlight Witness 1 at m=4 (N=16)
    r4 = zb[3]
    out.append(f'  <circle cx="{mx(4):.1f}" cy="{my(r4["exact_lambda_c"]):.1f}" r="5.2" fill="#0f766e" stroke="#0f172a" stroke-width="1.4"/>')
    out.append(f'  <text class="annot" x="{mx(4)+8:.1f}" y="{my(r4["exact_lambda_c"])-12:.1f}" fill="#0f766e">W1 (N=16): {r4["exact_lambda_c"]:.3f} &lt; 2/3</text>')

    out.append(f'  <rect x="{ax0+178}" y="{ay0+14}" width="210" height="46" fill="#ffffff" fill-opacity="0.93" stroke="#cbd5e1" rx="4"/>')
    out.append(f'  <line x1="{ax0+186}" y1="{ay0+29}" x2="{ax0+210}" y2="{ay0+29}" stroke="#dc2626" stroke-width="2.4" stroke-dasharray="5,3"/>')
    out.append(f'  <text class="legend" x="{ax0+216}" y="{ay0+33}">Proved bound 4 / (2 + m)</text>')
    out.append(f'  <line x1="{ax0+186}" y1="{ay0+47}" x2="{ax0+210}" y2="{ay0+47}" stroke="#0f766e" stroke-width="2.6"/>')
    out.append(f'  <text class="legend" x="{ax0+216}" y="{ay0+51}">Exact λ_c = Z_N(2) / H_N</text>')

    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0+ah}" x2="{ax0+aw}" y2="{ay0+ah}"/>')
    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0+ah}"/>')
    out.append(f'  <text class="label" x="{ax0+aw/2}" y="{ay0+ah+36}" text-anchor="middle">Maximum Degree Cutoff N = 2^m</text>')
    out.append(f'  <text class="label" transform="rotate(-90 22 {ay0+ah/2})" x="22" y="{ay0+ah/2}" text-anchor="middle">Scale-Free Threshold λ_c(N, 3)</text>')

    # Panel B: Euler-product NPI sandwich (k=1..6 layers at e=0.25)
    bx0, by0, bw, bh = 545, 82, 405, 295
    out.append(f'  <rect class="panel" x="{bx0}" y="{by0}" width="{bw}" height="{bh}"/>')
    out.append(f'  <text class="ptitle" x="{bx0}" y="{by0 - 10}">B. Euler-Product Layered NPI Sandwich (e_i = 25%)</text>')

    def bx(k: float) -> float:
        return bx0 + ((k - 1.0) / 5.0) * bw

    def by(val: float) -> float:
        return by0 + bh - ((val + 0.1) / 1.0) * bh

    for yv in [0.0, 0.2, 0.4, 0.6, 0.8]:
        y = by(yv)
        out.append(f'  <line class="grid" x1="{bx0}" y1="{y:.1f}" x2="{bx0+bw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{bx0-8}" y="{y+4:.1f}" text-anchor="end">{yv:.1f}</text>')
    for r in eb:
        x = bx(r["layers"])
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{by0}" x2="{x:.1f}" y2="{by0+bh}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{by0+bh+16}" text-anchor="middle">{r["layers"]} layers</text>')

    pts_rec = [(bx(r["layers"]), by(r["reciprocal_upper"])) for r in eb]
    pts_ep = [(bx(r["layers"]), by(r["exact_euler_prod"])) for r in eb]
    pts_bn = [(bx(r["layers"]), by(max(-0.05, r["bernoulli_lower"]))) for r in eb if r["layers"] <= 4]
    out.append(polyline(pts_rec, "#dc2626", 2.4, "5,3"))
    out.append(polyline(pts_ep, "#2563eb", 2.8))
    out.append(polyline(pts_bn, "#64748b", 2.2, "3,3"))

    # Witness 2 at k=4: 81/256 = 0.3164
    out.append(f'  <circle cx="{bx(4):.1f}" cy="{by(81/256):.1f}" r="5" fill="#2563eb" stroke="#ffffff" stroke-width="1.2"/>')
    out.append(f'  <text class="annot" x="{bx(4)+6:.1f}" y="{by(81/256)-10:.1f}" fill="#1d4ed8">W2 (4 layers): 81/256 = 0.316</text>')

    out.append(f'  <rect x="{bx0+176}" y="{by0+14}" width="218" height="62" fill="#ffffff" fill-opacity="0.93" stroke="#cbd5e1" rx="4"/>')
    for idx, (col, dash, lbl) in enumerate([
        ("#dc2626", "5,3", "Reciprocal upper: 1 / (1 + ∑e)"),
        ("#2563eb", "", "Exact Euler product: ∏(1 − e)"),
        ("#64748b", "3,3", "Bernoulli lower: 1 − ∑e"),
    ]):
        yy = by0 + 29 + idx * 17
        d = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'  <line x1="{bx0+184}" y1="{yy}" x2="{bx0+206}" y2="{yy}" stroke="{col}" stroke-width="2.4"{d}/>')
        out.append(f'  <text class="legend" x="{bx0+212}" y="{yy+4}">{escape(lbl)}</text>')

    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0+bh}" x2="{bx0+bw}" y2="{by0+bh}"/>')
    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0}" x2="{bx0}" y2="{by0+bh}"/>')
    out.append(f'  <text class="label" x="{bx0+bw/2}" y="{by0+bh+36}" text-anchor="middle">Number of Independent Control Layers m</text>')
    out.append(f'  <text class="label" transform="rotate(-90 498 {by0+bh/2})" x="498" y="{by0+bh/2}" text-anchor="middle">Residual Transmission Factor</text>')

    out.append("</svg>")
    (FIG_DIR / "fig1_zeta_threshold_and_euler_sandwich.svg").write_text("\n".join(out), encoding="utf-8")


def build_fig2(data: dict) -> None:
    w, h = 980, 440
    out = svg_header(w, h, "Figure 2: COVID-19 Excess Mortality by End-2021 Vaccination Coverage")
    out.append('  <text class="title" x="24" y="28">Figure 2. Global Excess Mortality P-Score by End-2021 Vaccination Coverage (n = 117 Countries)</text>')
    out.append('  <text class="subtitle" x="24" y="46">Delta-wave median excess mortality falls 66.2% (40.1% → 13.6%, ρ = −0.54); high-vacc outliers highlight timing &amp; Omicron-exit effects</text>')

    t1 = data["test1_excess_mortality_by_vacc"]
    sd = t1["delta_2021h2_by_end21_vacc"]
    sc = t1["comb_2021h2_2022h1_by_end21_vacc"]

    # Panel A: Grouped bar chart (Delta 2021-H2 vs Combined 2021H2-2022H1)
    ax0, ay0, aw, ah = 70, 82, 400, 295
    out.append(f'  <rect class="panel" x="{ax0}" y="{ay0}" width="{aw}" height="{ah}"/>')
    out.append(f'  <text class="ptitle" x="{ax0}" y="{ay0 - 10}">A. Median Excess Mortality P-Score by Vaccination Stratum</text>')

    def my(p: float) -> float:
        return ay0 + ah - (p / 48.0) * ah

    for pv in [0, 10, 20, 30, 40]:
        y = my(pv)
        out.append(f'  <line class="grid" x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{ax0-8}" y="{y+4:.1f}" text-anchor="end">+{pv}%</text>')

    strata = [
        ("Vacc < 50%", "vacc_lt_50"),
        ("Vacc 50–75%", "vacc_50_to_75"),
        ("Vacc ≥ 75%", "vacc_ge_75"),
    ]
    gw = aw / 3.0
    bw_bar = 34
    for i, (lbl, key) in enumerate(strata):
        cx = ax0 + (i + 0.5) * gw
        vd = sd[key]["median_pscore"]
        vc = sc[key]["median_pscore"]
        out.append(f'  <rect x="{cx-bw_bar-3:.1f}" y="{my(vd):.1f}" width="{bw_bar}" height="{ay0+ah-my(vd):.1f}" fill="#dc2626" fill-opacity="0.88" rx="2"/>')
        out.append(f'  <rect x="{cx+3:.1f}" y="{my(vc):.1f}" width="{bw_bar}" height="{ay0+ah-my(vc):.1f}" fill="#2563eb" fill-opacity="0.85" rx="2"/>')
        out.append(f'  <text class="annot" x="{cx-bw_bar/2-3:.1f}" y="{my(vd)-5:.1f}" text-anchor="middle" fill="#b91c1c">+{vd:.1f}%</text>')
        out.append(f'  <text class="annot" x="{cx+bw_bar/2+3:.1f}" y="{my(vc)-5:.1f}" text-anchor="middle" fill="#1d4ed8">+{vc:.1f}%</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{ay0+ah+16}" text-anchor="middle">{escape(lbl)} (n={sd[key]["n"]})</text>')

    out.append(f'  <rect x="{ax0+196}" y="{ay0+14}" width="194" height="46" fill="#ffffff" fill-opacity="0.93" stroke="#cbd5e1" rx="4"/>')
    out.append(f'  <rect x="{ax0+206}" y="{ay0+24}" width="12" height="10" fill="#dc2626"/>')
    out.append(f'  <text class="legend" x="{ax0+224}" y="{ay0+33}">Delta 2021-H2 (ρ=−0.54)</text>')
    out.append(f'  <rect x="{ax0+206}" y="{ay0+41}" width="12" height="10" fill="#2563eb"/>')
    out.append(f'  <text class="legend" x="{ax0+224}" y="{ay0+50}">2021H2–2022H1 (ρ=−0.32)</text>')

    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0+ah}" x2="{ax0+aw}" y2="{ay0+ah}"/>')
    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0+ah}"/>')
    out.append(f'  <text class="label" transform="rotate(-90 22 {ay0+ah/2})" x="22" y="{ay0+ah/2}" text-anchor="middle">Median Excess Mortality P-Score (%)</text>')

    # Panel B: Scatter End-2021 Vacc (%) vs Delta 2021-H2 P-Score
    bx0, by0, bw, bh = 545, 82, 405, 295
    out.append(f'  <rect class="panel" x="{bx0}" y="{by0}" width="{bw}" height="{bh}"/>')
    out.append(f'  <text class="ptitle" x="{bx0}" y="{by0 - 10}">B. End-2021 Vaccination vs. Delta-Wave Excess Mortality</text>')

    def bx(v: float) -> float:
        return bx0 + (min(105.0, v) / 105.0) * bw

    def by(p: float) -> float:
        return by0 + bh - ((max(-15.0, min(105.0, p)) + 15.0) / 120.0) * bh

    for pv in [0, 25, 50, 75, 100]:
        y = by(pv)
        cls = "axis" if pv == 0 else "grid"
        out.append(f'  <line class="{cls}" x1="{bx0}" y1="{y:.1f}" x2="{bx0+bw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{bx0-8}" y="{y+4:.1f}" text-anchor="end">{pv:+d}%</text>')
    for vv in [0, 25, 50, 75, 100]:
        x = bx(vv)
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{by0}" x2="{x:.1f}" y2="{by0+bh}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{by0+bh+16}" text-anchor="middle">{vv}%</text>')

    for c in t1["countries"]:
        is_exc = c["vacc_end2021_pct"] >= 75.0 and c["delta_mean_pscore"] > 25.0
        col = "#d97706" if is_exc else ("#0f766e" if c["vacc_end2021_pct"] >= 75.0 else "#dc2626")
        r = 4.4 if is_exc else 3.2
        out.append(f'  <circle cx="{bx(c["vacc_end2021_pct"]):.1f}" cy="{by(c["delta_mean_pscore"]):.1f}" r="{r}" fill="{col}" fill-opacity="0.80" stroke="#ffffff" stroke-width="0.6"/>')
        if c["country"] in {"Cuba", "Malaysia", "Costa Rica", "Sweden", "Algeria"}:
            dx = -6 if c["vacc_end2021_pct"] > 70 else 6
            anc = "end" if dx < 0 else "start"
            out.append(f'  <text class="tick" x="{bx(c["vacc_end2021_pct"])+dx:.1f}" y="{by(c["delta_mean_pscore"])-4:.1f}" text-anchor="{anc}" fill="{col}" font-weight="600">{escape(c["country"])}</text>')

    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0+bh}" x2="{bx0+bw}" y2="{by0+bh}"/>')
    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0}" x2="{bx0}" y2="{by0+bh}"/>')
    out.append(f'  <text class="label" x="{bx0+bw/2}" y="{by0+bh+36}" text-anchor="middle">Share Vaccinated by Dec 31, 2021 (%)</text>')
    out.append(f'  <text class="label" transform="rotate(-90 498 {by0+bh/2})" x="498" y="{by0+bh/2}" text-anchor="middle">Delta-Wave Mean P-Score (%)</text>')

    out.append("</svg>")
    (FIG_DIR / "fig2_covid_excess_mortality_by_vaccination.svg").write_text("\n".join(out), encoding="utf-8")


def build_fig3(data: dict) -> None:
    w, h = 980, 440
    out = svg_header(w, h, "Figure 3: Abel Early-vs-Late Rollout Speed Validation")
    out.append('  <text class="title" x="24" y="28">Figure 3. Abel Early-Rollout Dominance (Part III): Mid-2021 Speed vs. Delta Excess Mortality</text>')
    out.append('  <text class="subtitle" x="24" y="46">Countries reaching ≥40% vaccinated by July 1, 2021 had 2.23× lower median Delta excess mortality (+16.0% vs. +35.7%, ρ = −0.52)</text>')

    t2 = data["test2_abel_early_rollout"]
    sp = t2["by_mid2021_rollout_speed"]

    # Panel A: Stratified by Mid-2021 Rollout Speed
    ax0, ay0, aw, ah = 70, 82, 395, 295
    out.append(f'  <rect class="panel" x="{ax0}" y="{ay0}" width="{aw}" height="{ah}"/>')
    out.append(f'  <text class="ptitle" x="{ax0}" y="{ay0 - 10}">A. Delta Excess Mortality by Mid-2021 Rollout Speed</text>')

    bars = [
        ("Slow Rollout\n(<15% Jul '21)", sp["slow_lt_15pct"], "#dc2626"),
        ("Moderate\n(15–40% Jul '21)", sp["moderate_15_to_40pct"], "#d97706"),
        ("Fast Early\n(≥40% Jul '21)", sp["fast_ge_40pct"], "#0f766e"),
    ]

    def my(p: float) -> float:
        return ay0 + ah - (p / 45.0) * ah

    for pv in [0, 10, 20, 30, 40]:
        y = my(pv)
        out.append(f'  <line class="grid" x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{ax0-8}" y="{y+4:.1f}" text-anchor="end">+{pv}%</text>')

    gw = aw / 3.0
    bw_bar = 70
    for i, (lbl, st, col) in enumerate(bars):
        cx = ax0 + (i + 0.5) * gw
        yt = my(st["median_pscore"])
        out.append(f'  <rect x="{cx-bw_bar/2:.1f}" y="{yt:.1f}" width="{bw_bar}" height="{ay0+ah-yt:.1f}" fill="{col}" fill-opacity="0.88" rx="3"/>')
        out.append(f'  <text class="annot" x="{cx:.1f}" y="{yt-15:.1f}" text-anchor="middle" fill="{col}">+{st["median_pscore"]:.1f}%</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{yt-4:.1f}" text-anchor="middle">(n={st["n"]})</text>')
        l1, l2 = lbl.split("\n")
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{ay0+ah+15}" text-anchor="middle">{escape(l1)}</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{ay0+ah+27}" text-anchor="middle">{escape(l2)}</text>')

    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0+ah}" x2="{ax0+aw}" y2="{ay0+ah}"/>')
    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0+ah}"/>')
    out.append(f'  <text class="label" transform="rotate(-90 22 {ay0+ah/2})" x="22" y="{ay0+ah/2}" text-anchor="middle">Median Delta-Wave P-Score (%)</text>')

    # Panel B: Lowest-Excess Fast Adopters vs Highest-Excess Slow Adopters
    bx0, by0, bw, bh = 550, 82, 405, 295
    out.append(f'  <rect class="panel" x="{bx0}" y="{by0}" width="{bw}" height="{bh}"/>')
    out.append(f'  <text class="ptitle" x="{bx0}" y="{by0 - 10}">B. Fast Early Adopters vs. Slow-Rollout Delta Surges</text>')

    rows = [(x["country"], x["delta_mean_pscore"], "#0f766e") for x in t2["lowest_delta_fast_adopters"][:5]] + [
        (x["country"], x["delta_mean_pscore"], "#dc2626") for x in t2["highest_delta_slow_adopters"][:5]
    ]

    def bx(p: float) -> float:
        left = bx0 + 106
        span = bw - 138
        return left + ((p + 15.0) / 110.0) * span

    xz = bx(0.0)
    out.append(f'  <line class="axis" x1="{xz:.1f}" y1="{by0}" x2="{xz:.1f}" y2="{by0+bh}"/>')
    for pv in [0, 30, 60, 90]:
        x = bx(pv)
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{by0}" x2="{x:.1f}" y2="{by0+bh}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{by0+bh+16}" text-anchor="middle">{pv:+d}%</text>')

    rh = bh / len(rows)
    for i, (nm, val, col) in enumerate(rows):
        cy = by0 + (i + 0.5) * rh
        x1 = min(xz, bx(val))
        blen = abs(bx(val) - xz)
        out.append(f'  <rect x="{x1:.1f}" y="{cy-7.5:.1f}" width="{max(2.0, blen):.1f}" height="15" fill="{col}" fill-opacity="0.86" rx="2"/>')
        out.append(f'  <text class="tick" x="{bx0+100}" y="{cy+3.5:.1f}" text-anchor="end">{escape(nm)}</text>')
        lx = bx(val) + 4 if val >= 0 else xz + 4
        out.append(f'  <text class="tick" x="{lx:.1f}" y="{cy+3.5:.1f}" fill="{col}" font-weight="600">{val:+.1f}%</text>')

    out.append(f'  <text class="label" x="{bx0+106+(bw-138)/2:.1f}" y="{by0+bh+36}" text-anchor="middle">Delta-Wave Mean Excess Mortality P-Score (%)</text>')
    out.append("</svg>")
    (FIG_DIR / "fig3_abel_early_rollout_validation.svg").write_text("\n".join(out), encoding="utf-8")


def build_fig4(data: dict) -> None:
    w, h = 980, 440
    out = svg_header(w, h, "Figure 4: Weighted Cauchy-Schwarz Heavy-Tail Pandemic Peaks")
    out.append('  <text class="title" x="24" y="28">Figure 4. Weighted Cauchy–Schwarz Moment Ratio (Part IV) &amp; Heavy-Tail Pandemic Peaks (n = 125)</text>')
    out.append('  <text class="subtitle" x="24" y="46">Empirical 2020–2022 peak P-scores satisfy ⟨x²⟩ / ⟨x⟩² = 1.3728 &gt; 1 (mean +114.4% vs. median +94.3%), with extreme tail &gt;400%</text>')

    t3 = data["test3_cauchy_schwarz_heavy_tail_peaks"]
    peaks = sorted([x["peak_pscore_2020_2022"] for x in t3["all_peaks"]], reverse=True)

    # Panel A: Rank-ordered heavy-tail curve (Zipf / Zeta rank plot)
    ax0, ay0, aw, ah = 70, 82, 400, 295
    out.append(f'  <rect class="panel" x="{ax0}" y="{ay0}" width="{aw}" height="{ah}"/>')
    out.append(f'  <text class="ptitle" x="{ax0}" y="{ay0 - 10}">A. Rank-Ordered Country Peak P-Scores (n = 125)</text>')

    def mx(rk: int) -> float:
        return ax0 + ((rk - 1.0) / max(1, len(peaks) - 1)) * aw

    def my(p: float) -> float:
        return ay0 + ah - (min(450.0, p) / 450.0) * ah

    for pv in [0, 100, 200, 300, 400]:
        y = my(pv)
        out.append(f'  <line class="grid" x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{ax0-8}" y="{y+4:.1f}" text-anchor="end">+{pv}%</text>')
    for rv in [1, 30, 60, 90, 125]:
        x = mx(rv)
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{ay0}" x2="{x:.1f}" y2="{ay0+ah}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{ay0+ah+16}" text-anchor="middle">#{rv}</text>')

    pts = [(mx(i + 1), my(p)) for i, p in enumerate(peaks)]
    out.append(polyline(pts, "#7c3aed", 2.6))
    out.append(f'  <line x1="{ax0}" y1="{my(t3["mean_peak_pscore"]):.1f}" x2="{ax0+aw}" y2="{my(t3["mean_peak_pscore"]):.1f}" stroke="#dc2626" stroke-width="1.6" stroke-dasharray="4,3"/>')
    out.append(f'  <line x1="{ax0}" y1="{my(t3["median_peak_pscore"]):.1f}" x2="{ax0+aw}" y2="{my(t3["median_peak_pscore"]):.1f}" stroke="#0f766e" stroke-width="1.6" stroke-dasharray="3,3"/>')

    out.append(f'  <rect x="{ax0+164}" y="{ay0+16}" width="224" height="62" fill="#ffffff" fill-opacity="0.93" stroke="#cbd5e1" rx="4"/>')
    out.append(f'  <text class="annot" x="{ax0+174}" y="{ay0+33}" fill="#6d28d9">κ = ⟨x²⟩ / ⟨x⟩² = {t3["cauchy_schwarz_kappa_m2_over_m1sq"]:.4f}</text>')
    out.append(f'  <text class="tick" x="{ax0+174}" y="{ay0+50}" fill="#b91c1c">Mean peak: +{t3["mean_peak_pscore"]:.1f}%</text>')
    out.append(f'  <text class="tick" x="{ax0+174}" y="{ay0+66}" fill="#0f766e">Median peak: +{t3["median_peak_pscore"]:.1f}%</text>')

    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0+ah}" x2="{ax0+aw}" y2="{ay0+ah}"/>')
    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0+ah}"/>')
    out.append(f'  <text class="label" x="{ax0+aw/2}" y="{ay0+ah+36}" text-anchor="middle">Country Rank (1 = Highest Peak Excess Mortality)</text>')
    out.append(f'  <text class="label" transform="rotate(-90 22 {ay0+ah/2})" x="22" y="{ay0+ah/2}" text-anchor="middle">2020–2022 Peak P-Score (%)</text>')

    # Panel B: Top 10 Heavy-Tail Peak Excess Mortality Countries
    bx0, by0, bw, bh = 550, 82, 405, 295
    out.append(f'  <rect class="panel" x="{bx0}" y="{by0}" width="{bw}" height="{bh}"/>')
    out.append(f'  <text class="ptitle" x="{bx0}" y="{by0 - 10}">B. Top-10 Heavy-Tail Peak Excess Mortality Countries</text>')

    top10 = t3["top10_heavy_tail_peaks"]

    def bx(p: float) -> float:
        left = bx0 + 114
        span = bw - 152
        return left + (min(430.0, p) / 430.0) * span

    for pv in [0, 100, 200, 300, 400]:
        x = bx(pv)
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{by0}" x2="{x:.1f}" y2="{by0+bh}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{by0+bh+16}" text-anchor="middle">+{pv}%</text>')

    rh = bh / len(top10)
    x0 = bx(0)
    for i, item in enumerate(top10):
        cy = by0 + (i + 0.5) * rh
        val = item["peak_pscore_2020_2022"]
        out.append(f'  <rect x="{x0:.1f}" y="{cy-7.5:.1f}" width="{max(2.0, bx(val)-x0):.1f}" height="15" fill="#7c3aed" fill-opacity="0.84" rx="2"/>')
        nm = item["country"].replace("French Polynesia", "Fr. Polynesia")
        out.append(f'  <text class="tick" x="{bx0+108}" y="{cy+3.5:.1f}" text-anchor="end">{escape(nm)}</text>')
        out.append(f'  <text class="tick" x="{bx(val)+4:.1f}" y="{cy+3.5:.1f}" fill="#6d28d9" font-weight="600">+{val:.0f}%</text>')

    out.append(f'  <text class="label" x="{bx0+114+(bw-152)/2:.1f}" y="{by0+bh+36}" text-anchor="middle">Peak Monthly/Weekly Excess Mortality P-Score (%)</text>')
    out.append("</svg>")
    (FIG_DIR / "fig4_cauchy_schwarz_heavy_tail_peaks.svg").write_text("\n".join(out), encoding="utf-8")


def main() -> int:
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    build_fig1(data)
    build_fig2(data)
    build_fig3(data)
    build_fig4(data)
    for p in sorted(FIG_DIR.glob("*.svg")):
        print(f"WROTE {p.name} ({p.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
