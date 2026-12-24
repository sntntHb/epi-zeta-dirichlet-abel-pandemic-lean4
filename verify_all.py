#!/usr/bin/env python3
"""
Exact rational (fractions.Fraction) randomized and witness verification suite
for ZetaDirichletAbelEpidemic.lean.
"""

from __future__ import annotations
from fractions import Fraction
from pathlib import Path
import random
import re
import sys


def harmonic_sum(N: int) -> Fraction:
    return sum((Fraction(1, k) for k in range(1, N + 1)), Fraction(0))


def zeta2_sum(N: int) -> Fraction:
    return sum((Fraction(1, k * k) for k in range(1, N + 1)), Fraction(0))


def euler_residual(es: list[Fraction]) -> Fraction:
    acc = Fraction(1)
    for e in es:
        acc *= (1 - e)
    return acc


def verify_witnesses() -> None:
    # Witness 1: Scale-free gamma=3 threshold vanishing at m=4 (N=16)
    z16 = zeta2_sum(16)
    h16 = harmonic_sum(16)
    assert z16 < 2
    assert 1 + Fraction(4, 2) <= h16
    assert z16 / h16 < Fraction(4, 6)

    # Witness 2: 4-layer Swiss-cheese Euler-product sandwich
    es = [Fraction(1, 4)] * 4
    s = sum(es, Fraction(0))
    res = euler_residual(es)
    assert 1 - s <= res == Fraction(81, 256) <= Fraction(1, 1 + s)

    # Witness 3: Abel summation-by-parts & early-rollout dominance
    h = [Fraction(1), Fraction(2), Fraction(1)]
    v1 = [Fraction(1, 5), Fraction(2, 5), Fraction(3, 5)]
    v2 = [Fraction(0), Fraction(1, 5), Fraction(2, 5)]
    m1 = sum((h[t] * (1 - v1[t]) for t in range(3)), Fraction(0))
    m2 = sum((h[t] * (1 - v2[t]) for t in range(3)), Fraction(0))
    assert m1 == Fraction(12, 5) < Fraction(16, 5) == m2
    # Check Abel identity explicitly
    S = [sum(h[: t + 1], Fraction(0)) for t in range(3)]
    abel_m1 = S[2] * (1 - v1[2]) + sum((S[t] * (v1[t + 1] - v1[t]) for t in range(2)), Fraction(0))
    assert abel_m1 == m1

    # Witness 4: Weighted Cauchy-Schwarz 3-degree contact network
    w = [Fraction(1, 2), Fraction(3, 10), Fraction(1, 5)]
    k = [Fraction(1), Fraction(4), Fraction(10)]
    assert sum(w, Fraction(0)) == 1
    mk = sum((wi * ki for wi, ki in zip(w, k)), Fraction(0))
    mk2 = sum((wi * ki * ki for wi, ki in zip(w, k)), Fraction(0))
    assert mk == Fraction(37, 10) and mk2 == Fraction(253, 10) and mk * mk < mk2

    # Witness 5: Weighted AM-HM generation-interval bound
    wg = [Fraction(1, 2), Fraction(1, 2)]
    g = [Fraction(2), Fraction(6)]
    assert sum((wi * gi for wi, gi in zip(wg, g)), Fraction(0)) == 4
    assert sum((wi / gi for wi, gi in zip(wg, g)), Fraction(0)) == Fraction(1, 3)
    assert sum(wg, Fraction(0)) ** 2 < 4 * Fraction(1, 3)


def verify_randomized(n_trials: int = 10_000) -> None:
    rng = random.Random(20261224)
    # Part I: Verify dyadic bounds m=0..7
    for m in range(8):
        N = 2 ** m
        z2 = zeta2_sum(N)
        hn = harmonic_sum(N)
        assert z2 <= 2 - Fraction(1, N) < 2
        assert 1 + Fraction(m, 2) <= hn
        assert z2 / hn < Fraction(4, 2 + m)

    for _ in range(n_trials):
        # Part II: Euler-product sandwich
        k_layers = rng.randint(1, 6)
        es = [Fraction(rng.randint(1, 9), 20) for _ in range(k_layers)]
        s = sum(es, Fraction(0))
        res = euler_residual(es)
        assert 1 - s <= res <= Fraction(1, 1 + s)

        # Part III: Exact Abel summation-by-parts
        n = rng.randint(2, 6)
        a = [Fraction(rng.randint(1, 10), 5) for _ in range(n)]
        b = [Fraction(rng.randint(0, 10), 10) for _ in range(n)]
        lhs = sum((a[t] * b[t] for t in range(n)), Fraction(0))
        S = [sum(a[: t + 1], Fraction(0)) for t in range(n)]
        rhs = S[n - 1] * b[n - 1] - sum((S[t] * (b[t + 1] - b[t]) for t in range(n - 1)), Fraction(0))
        assert lhs == rhs

        # Part IV: Weighted Cauchy-Schwarz & AM-HM
        w = [Fraction(rng.randint(0, 10), 10) for _ in range(n)]
        x = [Fraction(rng.randint(-10, 10), 3) for _ in range(n)]
        g = [Fraction(rng.randint(1, 10), 2) for _ in range(n)]
        sw = sum(w, Fraction(0))
        swx = sum((wi * xi for wi, xi in zip(w, x)), Fraction(0))
        swx2 = sum((wi * xi * xi for wi, xi in zip(w, x)), Fraction(0))
        assert swx * swx <= sw * swx2
        swg = sum((wi * gi for wi, gi in zip(w, g)), Fraction(0))
        sw_invg = sum((wi / gi for wi, gi in zip(w, g)), Fraction(0))
        assert sw * sw <= swg * sw_invg


def verify_lean_hygiene() -> None:
    lean_path = Path(__file__).resolve().parent / "ZetaDirichletAbelEpidemic.lean"
    text = lean_path.read_text(encoding="utf-8")
    forbidden = ["sorry", "admit", "axiom", "unsafe", "partial", "implemented_by", "extern", "OrderedFieldCore"]
    hits = [tok for tok in forbidden if re.search(rf"\b{re.escape(tok)}\b", text)]
    assert not hits, f"Forbidden tokens found in Lean file: {hits}"


def main() -> int:
    verify_lean_hygiene()
    verify_witnesses()
    verify_randomized(10_000)
    print("ALL CHECKS PASSED: 5 certified RatQ witnesses + 10,000 exact Fraction randomized trials + Lean hygiene clean.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
