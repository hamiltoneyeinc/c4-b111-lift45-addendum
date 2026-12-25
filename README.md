# Elimination of the q = 11 Triple-Lift Obstruction: Closing R(C₄, B₁₁₁) ≤ 135

**Author:** Christopher Hamilton, OD ([ORCID 0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615))  
**Preprint PDF:** [paper/Hamilton_2026_C4_B111_Lift45_Addendum.pdf](paper/Hamilton_2026_C4_B111_Lift45_Addendum.pdf) (4 pages)  
**Zenodo Archive DOI:** [10.5281/zenodo.25642179](https://doi.org/10.5281/zenodo.25642179)  
**Continues:** [Formal Ramsey Theory Across Three Families (v1.1.0, DOI 10.5281/zenodo.25579345)](https://doi.org/10.5281/zenodo.25579345)

![Visual Proof Card](visual_proof_card.png)

## Abstract

Faudree, Rousseau, and Sheehan (1978) asked whether R(C₄, B_(q²−q+1)) ≤ q² + q + 3 holds for prime powers q ≥ 7. In a companion Lean 4.33.1 release (Hamilton 2026, DOI 10.5281/zenodo.25579345), all remaining prime powers q ≥ 7 except q = 11 were resolved, and R(C₄, B₁₁₁) ≤ 135 was reduced equivalently to nonexistence of a finite triple-lift configuration `Lift45` with either 45 fixed triples (Case 1) or 5 fixed triples and 20 exchanged pairs (Case 2).

Here we prove in pure-kernel Lean 4.33.1 (`lean/C4Q11Lift45Closure.lean`, zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) that every Case 1 lift obeys a universal signing dichotomy T = ±DAD via a `ZMod 5` quadratic non-residue obstruction on (2M − 13I)² = 297I₄₅, that all-even lifts fail via a `ZMod 7` cube-root phase character giving W² = 12I₄₅ (where 12 ≡ 5 mod 7 is a non-square), and that Case 2 forces a rank-5 Gram idempotent G² = 12G yielding a 10 × 10 Seidel matrix C² = 9I₁₀. We also prove Lean soundness interfaces for linear and quadratic F₃ dual refutations (Case 1) and mod-4 and mod-8 F₂ dual refutations (Case 2).

Section 2.2 of the preprint gives the self-contained geometric bridge from C² = 9I₁₀ (citing Shrikhande 1959 and van Lint and Seidel 1966) to 1,407 Case 2 packings across 10 S₆ × {±1} orbits (1,176 canonical 20 × 20 matrices H modulo global sign). Dual-encoded `cake_lpr` UNSAT proofs (176 unique proofs across all 78 non-isomorphic srg(45,12,3,3) bases and all 10 Case 2 orbits) and independent Python and standalone C99 checks of all 1,254 finite-field duals (78 Case 1 bases plus 1,176 Case 2 matrices) refute every instance. Combining the two-hypothesis Lean closure theorem with the published 78-graph classification of Coolsaet, Degraer, and Spence (2006) for Case 1 and the Section 2.2 completeness reduction for Case 2 establishes **134 ≤ R(C₄, B₁₁₁) ≤ 135**.

## Explicit Scope Boundary

- **Unconditional pure-kernel Lean 4.33.1 theorems** (`lean/C4Q11Lift45Closure.lean`, locked by `lean/LockLift45Closure.lean`): Case 1 signing dichotomy (`ZMod 5`), Case 1 all-even elimination (`ZMod 7`), Case 1 reduction to all-reflection F₃ lifts, Case 2 quotient block sums and Seidel equation C² = 9I₁₀, and soundness interfaces for all four finite-field dual families.
- **Explicitly declared non-Lean completeness bridges:**
  1. **Case 1 base completeness:** relies on Coolsaet, Degraer, and Spence (2006, *Electronic Journal of Combinatorics* 13(1), #R32) for completeness of the 78 non-isomorphic srg(45,12,3,3) graphs.
  2. **Case 2 packing completeness:** the bridge from C² = 9I₁₀ to 1,407 packings in 10 symmetry orbits (1,176 canonical H matrices) is proved mathematically in Section 2.2 of the preprint (citing Shrikhande 1959 and van Lint and Seidel 1966) rather than inside Lean 4.

## Reproducible Verification

### 1. Verify all 1,254 finite-field dual certificates in C99 (< 0.2 s)
```bash
gcc -O2 -std=c99 -Wall -Wextra -Werror -o /tmp/tier_x_verifier2 verification/tier_x_verifier2.c
/tmp/tier_x_verifier2 verification/lift45_exact_certificates.dat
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

- `paper/Hamilton_2026_C4_B111_Lift45_Addendum.pdf` — Compiled 4-page vector preprint PDF (and Typst source + vector Figure 1 + Zenodo metadata).
- `lean/C4Q11Lift45Closure.lean` — Pure-kernel Lean 4.33.1 formalization (9 public theorems, 165 declarations, zero `sorry`/`native_decide`).
- `lean/LockLift45Closure.lean` — Definition-body (`rfl`) and statement-type lock module.
- `verification/tier_x_verifier2.c` — Zero-dependency standalone C99 verifier for all 78 Case 1 SRGs and 1,176 Case 2 matrices.
- `verification/lift45_exact_certificates.dat` — Exact F₃ and F₂ dual certificates for all 1,254 matrices.
- `verification/reproducible_lift45_calculator.py` — Standalone Python obstruction solver/calculator.
- `verification/receipts/` — Sanitized verification summary and all 176 dual-encoded `cake_lpr` LRAT proof digests.
- `MANIFEST.sha256` — Strict SHA-256 manifest covering every deliverable file.
- `LICENSE` (MIT for code) and `LICENSE-CC-BY-4.0.txt` (CC BY 4.0 for preprint and figures).

## Citation

```bibtex
@misc{hamilton2026c4b111lift45,
  author       = {Hamilton, Christopher},
  title        = {Elimination of the q = 11 Triple-Lift Obstruction: Closing R(C4, B111) <= 135},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25642179},
  url          = {https://doi.org/10.5281/zenodo.25642179}
}
```
