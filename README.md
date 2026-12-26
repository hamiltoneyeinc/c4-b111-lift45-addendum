# A Hybrid Proof of R(C₄, B₁₁₁) ≤ 135 via Triple-Lift Obstructions

*Previously titled: "Elimination of the q = 11 Triple-Lift Obstruction: Closing R(C₄, B₁₁₁) ≤ 135" (v1.0.0, DOI `10.5281/zenodo.25642179`).*

**Author:** Christopher Hamilton, OD ([ORCID 0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615))  
**Preprint PDF:** [paper/Hamilton_2026_C4_B111_Lift45_Addendum.pdf](paper/Hamilton_2026_C4_B111_Lift45_Addendum.pdf)  
**Zenodo Archive (v1.1.0):** [`10.5281/zenodo.25657402`](https://doi.org/10.5281/zenodo.25657402) (Concept DOI: [`10.5281/zenodo.25642178`](https://doi.org/10.5281/zenodo.25642178); supersedes `v1.0.0` `10.5281/zenodo.25642179`)  
**Continues:** [Formal Ramsey Theory Across Three Families](https://doi.org/10.5281/zenodo.25574629) (original Lean dependency `v1.1.0` `10.5281/zenodo.25579345`; revised `v1.2.0` `10.5281/zenodo.25657401`)

![Visual Proof Card](visual_proof_card.png)

## Prior-Art Notice & Abstract (v1.1.0, December 26, 2026)

**Important prior-art notice:** Two days before our December 25, 2026 `v1.0.0` release (on December 23, 2026, 17:43:23 UTC), Y. Chen and Y. Zhong posted an unrefereed preprint (`ChenDuan01/ramsey-quadrilateral-books`, Theorem 1; not checked by us) claiming the stronger exact value **R(C₄, B₁₁₁) = 134** (and more generally R(C₄, B_(q²−q+1)) ≤ q² + q + 2 for all integers q ≥ 4). Accordingly, this addendum claims **zero new numerical records**; it documents an independent hybrid proof of the weaker bound **R(C₄, B₁₁₁) ≤ 135** via the `Lift45` reduction of our companion Lean archive (`10.5281/zenodo.25579345`; attribution updated in `v1.2.0`, `10.5281/zenodo.25657401`, which also credits Luis Boza, August 24, 2026, `10.5281/zenodo.22086492`, and earlier star-Ramsey sources for `q ≠ 11`).

Pure-kernel Lean 4.33.1 (`lean/C4Q11Lift45Closure.lean`, zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proves that every Case 1 lift obeys a universal signing dichotomy T = ±DAD via a `ZMod 5` quadratic non-residue obstruction on (2M − 13I)² = 297I₄₅, that all-even lifts fail via a `ZMod 7` cube-root phase character giving W² = 12I₄₅ (where 12 ≡ 5 mod 7 is a non-square), and that Case 2 forces a rank-5 Gram idempotent G² = 12G yielding a 10 × 10 Seidel matrix C² = 9I₁₀, alongside Lean soundness interfaces for linear and quadratic F₃ dual refutations (Case 1) and mod-4 and mod-8 F₂ dual refutations (Case 2).

Section 2.2 of the preprint gives the self-contained geometric bridge from C² = 9I₁₀ (citing Shrikhande 1959 and van Lint and Seidel 1966) to 1,407 Case 2 packings across 10 S₆ × {±1} orbits (1,176 canonical 20 × 20 matrices H modulo global sign). Dual-encoded `cake_lpr` UNSAT proofs (176 unique proofs across all 78 non-isomorphic srg(45,12,3,3) bases and all 10 Case 2 orbits) and independent Python and standalone C99 checks of all 1,254 finite-field duals (78 Case 1 bases plus 1,176 Case 2 matrices) refute every instance. Combining the two-hypothesis Lean closure theorem with the published 78-graph classification of Coolsaet, Degraer, and Spence (2006) for Case 1 and the Section 2.2 completeness reduction for Case 2 establishes an independent hybrid proof of **134 ≤ R(C₄, B₁₁₁) ≤ 135**.

All Lean modules (`lean/`), exact certificates (`verification/lift45_exact_certificates.dat`), verifiers, and verification receipts (`verification/receipts/verification_summary.json`, whose historical `v1.0.0` metadata is superseded by this revision) remain byte-identical to `v1.0.0`. This version supersedes earlier versions and mirrors.

## Explicit Scope Boundary

- **Unconditional pure-kernel Lean 4.33.1 theorems** (`lean/C4Q11Lift45Closure.lean`, locked by `lean/LockLift45Closure.lean`): 9 public theorems covering Case 1 signing dichotomy (`ZMod 5`), Case 1 all-even elimination (`ZMod 7`), Case 1 reduction to all-reflection F₃ lifts, Case 2 quotient block sums and Seidel equation C² = 9I₁₀, and soundness interfaces for all four finite-field dual families.
- **Explicitly declared non-Lean completeness bridges:**
  1. **Case 1 base completeness:** relies on Coolsaet, Degraer, and Spence (2006, *Electronic Journal of Combinatorics* 13(1), #R32) for completeness of the 78 non-isomorphic srg(45,12,3,3) graphs.
  2. **Case 2 packing completeness:** the bridge from C² = 9I₁₀ to 1,407 packings in 10 symmetry orbits (1,176 canonical H matrices) is proved mathematically in Section 2.2 of the preprint (citing Shrikhande 1959 and van Lint and Seidel 1966) rather than inside Lean 4.

## Reproducible Verification

### 1. Verify all 1,254 finite-field dual certificates in C99 (< 0.2 s)
```bash
mkdir -p build
gcc -O2 -std=c99 -Wall -Wextra -Werror -o build/tier_x_verifier2 verification/tier_x_verifier2.c
./build/tier_x_verifier2 verification/lift45_exact_certificates.dat
```

### 2. Run the standalone Python obstruction calculator on the 3 seed SRGs
```bash
python3 verification/reproducible_lift45_calculator.py --demo
```

### 3. Verify Lean 4.33.1 proofs (requires upstream `C4Q11DeepObstructions.olean` from DOI 10.5281/zenodo.25579345)
```bash
lean --threads=1 -DwarningAsError=true -o build/C4Q11Lift45Closure.olean lean/C4Q11Lift45Closure.lean
leanchecker -v C4Q11Lift45Closure
lean --threads=1 -DwarningAsError=true -o build/LockLift45Closure.olean lean/LockLift45Closure.lean
```

### 4. Verify repository integrity
```bash
sha256sum -c --strict MANIFEST.sha256
```

## Repository Contents

- `paper/Hamilton_2026_C4_B111_Lift45_Addendum.pdf` — Compiled vector preprint PDF (and Typst source + vector Figure 1 + card generator + Zenodo metadata).
- `lean/C4Q11Lift45Closure.lean` — Pure-kernel Lean 4.33.1 formalization (9 public theorems, 165 declarations, zero `sorry`/`native_decide`, byte-identical to `v1.0.0`).
- `lean/LockLift45Closure.lean` — Definition-body (`rfl`) and statement-type lock module (byte-identical to `v1.0.0`).
- `verification/tier_x_verifier2.c` — Zero-dependency standalone C99 verifier for all 78 Case 1 SRGs and 1,176 Case 2 matrices.
- `verification/lift45_exact_certificates.dat` — Exact F₃ and F₂ dual certificates for all 1,254 matrices.
- `verification/reproducible_lift45_calculator.py` — Standalone Python obstruction solver/calculator.
- `verification/receipts/` — Sanitized verification summary (frozen `v1.0.0`) and all 176 dual-encoded `cake_lpr` LRAT proof digests.
- `MANIFEST.sha256` — Strict SHA-256 manifest covering every deliverable file.
- `LICENSE` (MIT for code) and `LICENSE-CC-BY-4.0.txt` (CC BY 4.0 for preprint and figures).

## Citation

```bibtex
@misc{hamilton2026c4b111lift45,
  author       = {Hamilton, Christopher},
  title        = {A Hybrid Proof of R(C4, B111) <= 135 via Triple-Lift Obstructions},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {1.1.0},
  doi          = {10.5281/zenodo.25657402},
  url          = {https://doi.org/10.5281/zenodo.25657402},
  note         = {Concept DOI 10.5281/zenodo.25642178}
}
```
