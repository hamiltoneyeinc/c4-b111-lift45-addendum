#!/usr/bin/env python3
"""Standalone Reproducible Verifier & Calculator for Lift45 (R(C_4, B_{111}) <= 135).

Given any 45x45 srg(45,12,3,3) adjacency matrix (Case 1) or any 20x20 Case-2 absolute
weight matrix H, this standalone script checks in <1 second whether an all-reflection
F_3 affine lift (Case 1) or an orthogonal signing S^2 = 13I (Case 2) is obstructed by
exact finite-field dual certificates (F_3 linear/quadratic or F_2 mod-4/mod-8).

Usage:
  python3 reproducible_lift45_calculator.py --demo
  python3 reproducible_lift45_calculator.py --check-bundle lift45_exact_certificates.json
"""
from __future__ import annotations

import argparse
import json
import time
from itertools import combinations as choose
from itertools import product
from pathlib import Path
from typing import Any

import numpy as np


def solve_mod_p(A: np.ndarray, p: int, b: np.ndarray | None = None):
    """Exact Gauss-Jordan elimination over F_p (p in {2, 3}). Returns (x, K) or (None, dual_cert)."""
    m, n = A.shape
    if b is None:
        b = np.zeros(m, dtype=np.int16)
    M = np.hstack((A.astype(np.int16) % p, b.reshape(-1, 1).astype(np.int16) % p, np.eye(m, dtype=np.int16)))
    piv = []
    for j in range(n):
        k = len(piv)
        h = np.flatnonzero(M[k:, j])
        if not len(h):
            continue
        i = k + int(h[0])
        M[[k, i]] = M[[i, k]]
        inv = int(M[k, j])  # In F_2 and F_3, nonzero x satisfies x^{-1} = x.
        M[k, :] = (M[k, :] * inv) % p
        w = np.flatnonzero(M[:, j])
        w = w[w != k]
        M[w, :] = (M[w, :] - M[w, j : j + 1] * M[k : k + 1, :]) % p
        piv.append(j)
    bad = np.flatnonzero(M[len(piv) :, n])
    if len(bad):
        cert = M[len(piv) + int(bad[0]), n + 1 :] % p
        cert = (cert * int((cert @ b) % p)) % p
        return None, cert
    x = np.zeros(n, dtype=np.int16)
    x[piv] = M[: len(piv), n]
    K = np.eye(n, dtype=np.int16)
    K[piv] = (-M[: len(piv), :n]) % p
    K = np.delete(K, piv, axis=1) % p
    return x, K


def check_case1_srg45(A: np.ndarray) -> dict[str, Any]:
    """Check whether an srg(45,12,3,3) adjacency matrix A admits an all-reflection F_3 lift."""
    t0 = time.perf_counter()
    assert A.shape == (45, 45) and (A == A.T).all() and not A.diagonal().any()
    assert (A @ A == 9 * np.eye(45, dtype=np.int16) + 3).all(), "Input is not srg(45,12,3,3)"
    ii, jj = np.where(np.triu(A))
    M = np.zeros((45, 45, 270), dtype=np.int16)
    M[ii, jj] = M[jj, ii] = np.eye(270, dtype=np.int16)
    N = [set(np.flatnonzero(A[i])) for i in range(45)]
    pairs = [((i, j), sorted(N[i] & N[j])) for i, j in choose(range(45), 2)]
    d = np.array([M[i, t] - M[j, t] for (i, j), t in pairs], dtype=np.int16) % 3
    E = d.sum(1) % 3
    F_mat = (d[:, 0] - d[:, 1]) % 3
    _, K = solve_mod_p(E, 3)
    FK = (F_mat @ K) % 3
    zero_rows = np.flatnonzero(~FK.any(1))
    if len(zero_rows):
        r0 = int(zero_rows[0])
        y, _ = solve_mod_p(E.T, 3, F_mat[r0])
        assert y is not None and np.array_equal((E.T @ y) % 3, F_mat[r0] % 3)
        return {
            "obstructed": True,
            "mechanism": "F3_LINEAR_DUAL",
            "nullity": int(K.shape[1]),
            "forced_zero_pair": list(pairs[r0][0]),
            "dual_support_size": int(np.count_nonzero(y)),
            "elapsed_ms": round((time.perf_counter() - t0) * 1000, 2),
        }
    qi, qj = np.triu_indices(K.shape[1])
    U = (FK[:, qi] * FK[:, qj]) % 3
    sol, z = solve_mod_p(U, 3, np.ones(990, dtype=np.int16))
    if sol is None:
        assert np.all((U.T @ z) % 3 == 0) and int(z.sum() % 3) == 1
        return {
            "obstructed": True,
            "mechanism": "F3_QUADRATIC_DUAL",
            "nullity": int(K.shape[1]),
            "quadratic_vars": int(U.shape[1]),
            "dual_support_size": int(np.count_nonzero(z)),
            "elapsed_ms": round((time.perf_counter() - t0) * 1000, 2),
        }
    return {"obstructed": False, "mechanism": "NONE", "nullity": int(K.shape[1])}


def check_case2_H20(H: np.ndarray) -> dict[str, Any]:
    """Check whether a 20x20 Case-2 absolute weight matrix H admits an orthogonal signing S^2 = 13I."""
    t0 = time.perf_counter()
    E20 = np.eye(20, dtype=np.int16)
    B20 = np.kron(np.eye(5, dtype=np.int16), np.ones((4, 4), dtype=np.int16))
    assert H.shape == (20, 20) and (H == H.T).all() and not H.diagonal().any()
    assert np.array_equal(H @ H, 9 * E20 - 2 * B20 + 6 * np.ones((20, 20), dtype=np.int16))
    I20, J20 = np.triu_indices(20, 1)
    a, b = np.where(np.triu(H) == 1)
    X = np.zeros((90, 20, 20), dtype=np.int16)
    X[np.arange(90), a, b] = X[np.arange(90), b, a] = 1
    M4 = (H @ X + X @ H)[:, I20, J20].T % 2
    rhs4 = ((H @ H)[I20, J20] // 2) % 2
    sol4, cert4 = solve_mod_p(M4, 2, rhs4)
    if sol4 is None:
        assert np.all((M4.T @ cert4) % 2 == 0) and int((cert4 @ rhs4) % 2) == 1
        return {
            "obstructed": True,
            "mechanism": "F2_MOD4_DUAL",
            "dual_support_size": int(np.count_nonzero(cert4)),
            "elapsed_ms": round((time.perf_counter() - t0) * 1000, 2),
        }
    visited = {0}
    tree_rows = []
    while len(visited) < 20:
        u, v = next((i, j) for i in sorted(visited) for j in range(20) if j not in visited and H[i, j] == 1)
        tree_rows.append(X[:, u, v])
        visited.add(v)
    sol4g, K = solve_mod_p(np.vstack((M4, tree_rows)), 2, np.r_[rhs4, np.zeros(19, dtype=np.int16)])
    assert sol4g is not None

    def F8(y, G_mat=H):
        S = G_mat.copy()
        S[a, b] = S[b, a] = 1 - 2 * (y % 2)
        vv = (S @ S)[I20, J20]
        return (vv // 4) % 2

    z0 = F8(sol4g)
    cols = [(F8(sol4g + k) ^ z0) for k in K.T]
    cols += [(F8(sol4g + k + l) ^ z0) for k, l in choose(K.T, 2)]
    for u, v in zip(*np.where(np.triu(H) == 2)):
        G2 = H.copy()
        G2[u, v] = G2[v, u] = -2
        cols.append(F8(sol4g, G2) ^ z0)
    M8 = np.array(cols, dtype=np.int16).T % 2
    sol8, cert8 = solve_mod_p(M8, 2, z0)
    if sol8 is None:
        assert np.all((M8.T @ cert8) % 2 == 0) and int((cert8 @ z0) % 2) == 1
        return {
            "obstructed": True,
            "mechanism": "F2_MOD8_DUAL",
            "kernel_dim": int(K.shape[1]),
            "dual_support_size": int(np.count_nonzero(cert8)),
            "elapsed_ms": round((time.perf_counter() - t0) * 1000, 2),
        }
    return {"obstructed": False, "mechanism": "NONE"}


def seed_srg(word: str) -> np.ndarray:
    A = np.zeros((45, 45), dtype=np.int16)
    for i, (s, t) in enumerate(((1, 0), (0, 1), (1, 1), (1, 2))):
        for x, y in product(range(3), repeat=2):
            u = 9 + 9 * i + 3 * ((s * x + t * y) % 3)
            A[3 * x + y, u : u + 3] = 1
    digits = iter(map(int, word))
    for i, j in choose(range(12), 2):
        if i // 3 != j // 3:
            d = next(digits)
            for k in range(3):
                A[9 + 3 * i + k, 9 + 3 * j + (k + d) % 3] = 1
    return A + A.T


def main() -> int:
    ap = argparse.ArgumentParser(description="Reproducible Lift45 finite-field obstruction calculator.")
    ap.add_argument("--demo", action="store_true", help="Run demo on the 3 seed srg(45,12,3,3) graphs (incl. Hermitian GQ(4,2)).")
    ap.add_argument("--check-bundle", type=Path, default=None, help="Verify every Case-1 SRG and Case-2 H in a JSON bundle.")
    args = ap.parse_args()

    if args.check_bundle:
        data = json.loads(args.check_bundle.read_text(encoding="utf-8"))
        c1_ok = sum(1 for r in data["case1_srgs"] if check_case1_srg45(np.array([int(c) for c in r["adj_flat"]], dtype=np.int16).reshape(45, 45))["obstructed"])
        c2_ok = sum(1 for r in data["case2_packings"] if check_case2_H20(np.array([int(c) for c in r["H_flat"]], dtype=np.int16).reshape(20, 20))["obstructed"])
        print(json.dumps({"case1_obstructed": c1_ok, "case1_total": len(data["case1_srgs"]), "case2_obstructed": c2_ok, "case2_total": len(data["case2_packings"])}, indent=2))
        return 0 if (c1_ok == len(data["case1_srgs"]) and c2_ok == len(data["case2_packings"])) else 1

    seeds = [
        ("seed_0_hermitian_GQ42", "000000000012120210210021120022011202110220101022220202"),
        ("seed_1_family_B", "000000000021021012012201102010122022101112002211010220"),
        ("seed_2_family_C", "000000000000111222000222111012021201102120210201012120"),
    ]
    out = {name: check_case1_srg45(seed_srg(w)) for name, w in seeds}
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
