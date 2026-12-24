#!/usr/bin/env python3
"""
Stream live 2020-2024 OWID/World Mortality Dataset excess-mortality P-scores and
global COVID-19 vaccination coverage directly in memory (zero raw CSVs saved to disk),
compute empirical tests of Parts I-IV, and write data/validation_results.json with SHA-256 digests.
"""

from __future__ import annotations
import csv
import datetime as dt
import hashlib
import io
import json
import math
import statistics
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
DATA_DIR.mkdir(parents=True, exist_ok=True)

URLS = {
    "owid_covid_excess": {
        "name": "Karlinsky & Kobak World Mortality Dataset / HMD / OWID Excess Mortality P-Scores (2020-2024)",
        "url": "https://ourworldindata.org/grapher/excess-mortality-p-scores-average-baseline.csv?v=1&csvType=full&useColumnShortNames=true",
        "citation": "Human Mortality Database (HMD) & World Mortality Dataset (Karlinsky & Kobak) via Our World in Data (2020-2024).",
    },
    "owid_covid_vacc": {
        "name": "Our World in Data Global COVID-19 Vaccination Coverage (%, 2020-2024)",
        "url": "https://ourworldindata.org/grapher/share-people-vaccinated-covid.csv?v=1&csvType=full&useColumnShortNames=true",
        "citation": "Mathieu et al. / Our World in Data COVID-19 Vaccination Dataset (2020-2024).",
    },
}


def fetch_csv(url: str) -> tuple[list[dict[str, str]], int, str]:
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=35) as resp:
        raw = resp.read()
    digest = hashlib.sha256(raw).hexdigest()
    rows = list(csv.DictReader(io.StringIO(raw.decode("utf-8-sig"))))
    return rows, len(raw), digest


def pf(v: str | None) -> float | None:
    if v is None or v.strip() == "":
        return None
    try:
        return float(v)
    except ValueError:
        return None


def spearman_rho(xs: list[float], ys: list[float]) -> float:
    def ranks(vals: list[float]) -> list[float]:
        indexed = sorted(enumerate(vals), key=lambda t: t[1])
        out = [0.0] * len(vals)
        i = 0
        while i < len(indexed):
            j = i
            while j + 1 < len(indexed) and indexed[j + 1][1] == indexed[i][1]:
                j += 1
            avg_r = 0.5 * (i + j) + 1.0
            for k in range(i, j + 1):
                out[indexed[k][0]] = avg_r
            i = j + 1
        return out

    rx, ry = ranks(xs), ranks(ys)
    mx, my = statistics.mean(rx), statistics.mean(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))
    return round(num / den, 4) if den > 0 else 0.0


def main() -> int:
    ex_rows, ex_b, ex_sha = fetch_csv(URLS["owid_covid_excess"]["url"])
    vc_rows, vc_b, vc_sha = fetch_csv(URLS["owid_covid_vacc"]["url"])

    ex_delta: dict[str, list[float]] = {}
    ex_comb: dict[str, list[float]] = {}
    ex_peak: dict[str, float] = {}
    names: dict[str, str] = {}

    for r in ex_rows:
        code = r.get("code", "")
        val = pf(r.get("p_avg_all_ages"))
        if len(code) != 3 or val is None:
            continue
        names[code] = r["entity"]
        d = r["day"]
        if "2020-03-01" <= d <= "2022-12-31":
            if code not in ex_peak or val > ex_peak[code]:
                ex_peak[code] = val
        if "2021-07-01" <= d <= "2021-12-31":
            ex_delta.setdefault(code, []).append(val)
        if "2021-07-01" <= d <= "2022-06-30":
            ex_comb.setdefault(code, []).append(val)

    vc_mid21: dict[str, float] = {}
    vc_end21: dict[str, float] = {}
    for r in vc_rows:
        code = r.get("code", "")
        val = pf(r.get("people_vaccinated_per_hundred"))
        if len(code) != 3 or val is None:
            continue
        d = r["day"]
        if d <= "2021-07-01":
            if val > vc_mid21.get(code, -1.0):
                vc_mid21[code] = val
        if d <= "2021-12-31":
            if val > vc_end21.get(code, -1.0):
                vc_end21[code] = val

    # --- Test 1: Delta (2021-H2) & Combined (2021-H2..2022-H1) Excess Mortality by End-2021 Vacc ---
    t1_list = []
    for iso in sorted(ex_comb):
        if iso in vc_end21 and iso in ex_delta and len(ex_delta[iso]) >= 4 and len(ex_comb[iso]) >= 6:
            t1_list.append({
                "country": names[iso],
                "iso3": iso,
                "vacc_end2021_pct": round(vc_end21[iso], 1),
                "vacc_mid2021_pct": round(vc_mid21.get(iso, 0.0), 1),
                "delta_mean_pscore": round(statistics.mean(ex_delta[iso]), 2),
                "comb_mean_pscore": round(statistics.mean(ex_comb[iso]), 2),
            })

    def sum_t1(sub: list[dict], key: str) -> dict:
        return {
            "n": len(sub),
            "median_pscore": round(statistics.median(x[key] for x in sub), 2) if sub else None,
            "mean_pscore": round(statistics.mean(x[key] for x in sub), 2) if sub else None,
        }

    s_lo = [x for x in t1_list if x["vacc_end2021_pct"] < 50.0]
    s_mid = [x for x in t1_list if 50.0 <= x["vacc_end2021_pct"] < 75.0]
    s_hi = [x for x in t1_list if x["vacc_end2021_pct"] >= 75.0]

    test1 = {
        "n_countries": len(t1_list),
        "spearman_end21_vacc_vs_delta": spearman_rho([x["vacc_end2021_pct"] for x in t1_list], [x["delta_mean_pscore"] for x in t1_list]),
        "spearman_end21_vacc_vs_comb": spearman_rho([x["vacc_end2021_pct"] for x in t1_list], [x["comb_mean_pscore"] for x in t1_list]),
        "delta_2021h2_by_end21_vacc": {
            "vacc_lt_50": sum_t1(s_lo, "delta_mean_pscore"),
            "vacc_50_to_75": sum_t1(s_mid, "delta_mean_pscore"),
            "vacc_ge_75": sum_t1(s_hi, "delta_mean_pscore"),
        },
        "comb_2021h2_2022h1_by_end21_vacc": {
            "vacc_lt_50": sum_t1(s_lo, "comb_mean_pscore"),
            "vacc_50_to_75": sum_t1(s_mid, "comb_mean_pscore"),
            "vacc_ge_75": sum_t1(s_hi, "comb_mean_pscore"),
        },
        "high_vacc_exceptions_comb_gt_20": sorted(
            [x for x in s_hi if x["comb_mean_pscore"] > 20.0],
            key=lambda x: x["comb_mean_pscore"],
            reverse=True,
        ),
        "countries": t1_list,
    }

    # --- Test 2: Abel Early-vs-Late Rollout Speed (Mid-2021 Vaccination vs. Delta Excess Mortality) ---
    r_slow = [x for x in t1_list if x["vacc_mid2021_pct"] < 15.0]
    r_med = [x for x in t1_list if 15.0 <= x["vacc_mid2021_pct"] < 40.0]
    r_fast = [x for x in t1_list if x["vacc_mid2021_pct"] >= 40.0]

    test2 = {
        "n_countries": len(t1_list),
        "spearman_mid21_speed_vs_delta": spearman_rho([x["vacc_mid2021_pct"] for x in t1_list], [x["delta_mean_pscore"] for x in t1_list]),
        "by_mid2021_rollout_speed": {
            "slow_lt_15pct": sum_t1(r_slow, "delta_mean_pscore"),
            "moderate_15_to_40pct": sum_t1(r_med, "delta_mean_pscore"),
            "fast_ge_40pct": sum_t1(r_fast, "delta_mean_pscore"),
        },
        "lowest_delta_fast_adopters": sorted(r_fast, key=lambda x: x["delta_mean_pscore"])[:6],
        "highest_delta_slow_adopters": sorted(r_slow, key=lambda x: x["delta_mean_pscore"], reverse=True)[:6],
    }

    # --- Test 3: Heavy-Tailed Peak Excess Mortality & Empirical Cauchy-Schwarz Moment Ratio ---
    pos_peaks = [
        {"country": names[iso], "iso3": iso, "peak_pscore_2020_2022": round(v, 2)}
        for iso, v in sorted(ex_peak.items())
        if v > 0
    ]
    vals = [x["peak_pscore_2020_2022"] for x in pos_peaks]
    m1 = statistics.mean(vals)
    m2 = statistics.mean(v * v for v in vals)
    kappa = m2 / (m1 * m1)
    test3 = {
        "n_countries": len(pos_peaks),
        "mean_peak_pscore": round(m1, 2),
        "median_peak_pscore": round(statistics.median(vals), 2),
        "second_moment_peak": round(m2, 2),
        "cauchy_schwarz_kappa_m2_over_m1sq": round(kappa, 4),
        "empirical_cv2": round(kappa - 1.0, 4),
        "top10_heavy_tail_peaks": sorted(pos_peaks, key=lambda x: x["peak_pscore_2020_2022"], reverse=True)[:10],
        "all_peaks": pos_peaks,
    }

    # --- Test 4: Theoretical Riemann-Zeta & Euler-Product Benchmarks ---
    zeta_bench = []
    for m in range(1, 9):
        N = 2 ** m
        z2 = sum(1.0 / (k * k) for k in range(1, N + 1))
        hn = sum(1.0 / k for k in range(1, N + 1))
        zeta_bench.append({
            "m": m,
            "N": N,
            "Z_N_2": round(z2, 5),
            "H_N": round(hn, 5),
            "exact_lambda_c": round(z2 / hn, 5),
            "proved_upper_bound_4_over_2_plus_m": round(4.0 / (2.0 + m), 5),
        })

    euler_bench = []
    for k in range(1, 7):
        s_sum = 0.25 * k
        euler_bench.append({
            "layers": k,
            "sum_e": round(s_sum, 2),
            "bernoulli_lower": round(max(-1.0, 1.0 - s_sum), 4),
            "exact_euler_prod": round(0.75 ** k, 4),
            "reciprocal_upper": round(1.0 / (1.0 + s_sum), 4),
        })

    result = {
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "datasets": {
            "owid_covid_excess": {**URLS["owid_covid_excess"], "bytes": ex_b, "rows": len(ex_rows), "sha256": ex_sha},
            "owid_covid_vacc": {**URLS["owid_covid_vacc"], "bytes": vc_b, "rows": len(vc_rows), "sha256": vc_sha},
        },
        "test1_excess_mortality_by_vacc": test1,
        "test2_abel_early_rollout": test2,
        "test3_cauchy_schwarz_heavy_tail_peaks": test3,
        "test4_theoretical_benchmarks": {
            "zeta_gamma3_dyadic_collapse": zeta_bench,
            "euler_product_sandwich": euler_bench,
        },
    }

    out_path = DATA_DIR / "validation_results.json"
    out_path.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(f"WROTE {out_path} ({out_path.stat().st_size} bytes)")
    print("TEST1 DELTA:", test1["n_countries"], "rho=", test1["spearman_end21_vacc_vs_delta"], test1["delta_2021h2_by_end21_vacc"])
    print("TEST1 COMB:", "rho=", test1["spearman_end21_vacc_vs_comb"], test1["comb_2021h2_2022h1_by_end21_vacc"])
    print("TEST2 ABEL SPEED:", "rho=", test2["spearman_mid21_speed_vs_delta"], test2["by_mid2021_rollout_speed"])
    print("TEST3 HEAVY TAIL:", test3["n_countries"], "mean=", test3["mean_peak_pscore"], "med=", test3["median_peak_pscore"], "kappa=", test3["cauchy_schwarz_kappa_m2_over_m1sq"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
