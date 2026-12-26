#set document(
  title: "A Hybrid Proof of R(C4, B111) <= 135 via Triple-Lift Obstructions",
  author: "Christopher Hamilton, OD",
)
#set page(paper: "us-letter", margin: (x: 0.88in, y: 0.82in), numbering: "1")
#set text(font: "DejaVu Sans", size: 9.2pt, fill: rgb("#111827"))
#set par(justify: true, leading: 0.60em)
#show table: set par(justify: false)
#set heading(numbering: "1.")

#align(center)[
  #text(size: 13.8pt, weight: "bold")[
    A Hybrid Proof of $R(C_4, B_(111)) <= 135$ via Triple-Lift Obstructions
  ]
  #v(0.35em)
  #text(size: 9.8pt)[Christopher Hamilton, OD (ORCID 0009-0007-5367-8615)]
  #v(0.18em)
  #text(size: 8.4pt, fill: rgb("#4B5563"))[Independent Research Preprint · December 25, 2026 (v1.1.0, revised December 26, 2026 · DOI 10.5281/zenodo.25657402)]
  #v(0.14em)
  #text(size: 7.8pt, fill: rgb("#6B7280"))[_Previously titled: "Elimination of the q = 11 Triple-Lift Obstruction: Closing R(C_4, B_111) <= 135" (v1.0.0, DOI 10.5281/zenodo.25642179)._]
]

#v(0.45em)
#rect(width: 100%, fill: rgb("#F8FAFC"), stroke: 0.6pt + rgb("#CBD5E1"), inset: 8.5pt)[
  #text(weight: "bold")[Abstract.]
  Faudree, Rousseau, and Sheehan (1978) established $q^2 + q + 2 <= R(C_4, B_(q^2 - q + 1)) <= q^2 + q + 4$ for prime
  powers $q$ and asked whether the upper bound is attained (Problem 1). Prior to our December 25, 2026 release, Y. Chen
  and Y. Zhong (December 23, 2026, unrefereed; not checked by us) claimed the stronger equality
  $R(C_4, B_(q^2 - q + 1)) = q^2 + q + 2$ for all prime powers $q >= 4$, including $R(C_4, B_(111)) = 134$. In our
  companion Lean 4.33.1 archive (Hamilton 2026, DOI 10.5281/zenodo.25579345; attribution updated in v1.2.0,
  DOI 10.5281/zenodo.25657401), direct Lean proofs established $R(C_4, B_(q^2 - q + 1)) <= q^2 + q + 3$ for all prime
  powers $q >= 4$ except $q = 11$ (a bound previously implied via Boza's August 24, 2026 transfer inequality,
  DOI 10.5281/zenodo.22086492, together with star-Ramsey results of Tse, Boza, Waddle, Yi Yu, and Kawane) and reduced
  $R(C_4, B_(111)) <= 135$ equivalently to nonexistence of a finite triple-lift configuration `Lift45` with either 45
  fixed triples (Case 1) or 5 fixed triples and 20 exchanged pairs (Case 2). Here we give an independent hybrid proof of
  the weaker upper bound $R(C_4, B_(111)) <= 135$ (claiming zero new numerical records). Pure-kernel Lean 4.33.1
  (`C4Q11Lift45Closure.lean`, zero `sorry`, zero `native_decide`, standard axioms only) proves that every Case 1 lift
  obeys a universal signing dichotomy $T = plus.minus D A D$ via a `ZMod 5` quadratic non-residue obstruction on
  $(2M - 13I)^2 = 297 I_(45)$, that all-even lifts fail via a `ZMod 7` cube-root phase character giving
  $W^2 = 12 I_(45)$ ($12 equiv 5 mod 7$ non-square), and that Case 2 forces a rank-5 Gram idempotent $G^2 = 12 G$
  yielding a $10 times 10$ Seidel matrix $C^2 = 9 I_(10)$, alongside soundness interfaces for $FF_3$ and $FF_2$ dual
  refutations. Section 2.2 bridges $C^2 = 9 I_(10)$ (citing Shrikhande 1959 and van Lint and Seidel 1966) to 1,407 Case 2
  packings across 10 $S_6 times {plus.minus 1}$ orbits (1,176 canonical $20 times 20$ matrices $H$). Dual-encoded
  `cake_lpr` UNSAT proofs (176 unique proofs across all 78 $"srg"(45,12,3,3)$ bases and all 10 Case 2 orbits) and
  independent Python and C99 checks of all 1,254 finite-field duals refute every instance. Combining the two-hypothesis
  Lean theorem with Coolsaet, Degraer, and Spence (2006) (Case 1) and Section 2.2 (Case 2) yields an independent hybrid
  proof of $134 <= R(C_4, B_(111)) <= 135$.
]

= Problem, Prior Art, and Scope

For integers $n >= 1$, let $B_n = K_2 + overline(K)_n$ denote the $n$-page book graph. Problem 1 of Faudree, Rousseau,
and Sheehan (1978) asks whether $R(C_4, B_(q^2 - q + 1)) = q^2 + q + 4$ occurs for prime powers $q$. In our companion
Lean 4.33.1 archive (`C4FRS7CompleteResolution` and `C4Q11DeepObstructions`, Hamilton 2026, original dependency
DOI 10.5281/zenodo.25579345; revised attribution in v1.2.0, DOI 10.5281/zenodo.25657401), direct Lean proofs gave
$R(C_4, B_(q^2 - q + 1)) <= q^2 + q + 3$ for all prime powers $q >= 4$ with $q != 11$ (a bound already settled or
implied earlier through Luis Boza's August 24, 2026 Corollary 3.2, DOI 10.5281/zenodo.22086492, by Tse, Boza, Waddle,
Yi Yu, and Kawane) and reduced the historical $[134, 136]$ case at $q = 11$ (lower bound from Faudree, Rousseau, and
Sheehan 1978, tabulated in Radziszowski 2026 DS1 Rev. 18 §4.4(c)) via an exact Lean equivalence `q11_iff_triple_lift`
between `C4BookGraph 135 111` and a finite triple-lift structure `Lift45` on 45 triples with involution $p$ fixing
either 45 triples (Case 1) or 5 triples (Case 2).

*Prior-art and Revision Note (v1.1.0, December 26, 2026):* Two days prior to our December 25, 2026 `v1.0.0` release
(specifically December 23, 2026, 17:43:23 UTC), Y. Chen and Y. Zhong posted an unrefereed preprint (`ChenDuan01/ramsey-quadrilateral-books`, Theorem 1; not checked by us) claiming $R(C_4, B_(q^2 - q + 1)) <= q^2 + q + 2$ for all integers
$q >= 4$, and hence $R(C_4, B_(111)) = 134$---stronger by one than the bound $R(C_4, B_(111)) <= 135$ proved here.
Revision `v1.1.0` retitles this addendum accordingly, credits Chen and Zhong (2026) and Boza (2026), claims zero new
numerical records, and removes internal host-environment labels from Table 1 while keeping every Lean proof module
(`lean/`), certificate file, verifier, and verification receipt under `verification/` byte-identical to `v1.0.0`. We
thank Luis Boza Prieto for correspondence bringing Boza (2026) to our attention.

To keep the exact boundary between machine-checked kernel theorems and non-Lean arguments transparent, our top Lean
theorem `q11_conditional_ramsey_closure` takes two explicit hypotheses (`hCase2` and `hNoSRG45ReflectionLift`):

+ *Unconditional Lean 4.33.1 kernel results:* Case 1 signing dichotomy (`ZMod 5`), Case 1 all-even elimination
  (`ZMod 7`), Case 1 reduction to all-reflection $FF_3$ lifts, Case 2 quotient block sums and $10 times 10$ Seidel
  equation $C^2 = 9 I_(10)$, and soundness interfaces for all four finite-field dual certificate families.
+ *Explicitly declared non-Lean completeness bridges:* (i) For Case 1, completeness of the 78 non-isomorphic
  $"srg"(45,12,3,3)$ graphs cites Coolsaet, Degraer, and Spence (2006). (ii) For Case 2, the bridge from Lean's
  proved equation $C^2 = 9 I_(10)$ to the exhaustive list of 1,407 packings (10 symmetry orbits; 1,176 canonical $H$
  matrices) is proved mathematically in Section 2.2 citing Shrikhande (1959) and van Lint and Seidel (1966), and
  every orbit and matrix is independently refuted by both dual `cake_lpr` UNSAT proofs and dual Python and C99 dual
  checkers.

= Algebraic Obstructions

== Case 1 Reduction

When all 45 triples are fixed, `q11_all_triangles_srg` forces the base matrix $B$ to be an $"srg"(45,12,3,3)$ with
each edge carrying a permutation of `"Fin" 3` such that distinct common-neighbor paths between $i != j$ compose to
permutations differing by a nonzero translation in $ZZ slash 3 ZZ$. Defining `edgeSign` $T_(i j) in {+1, -1}$ on edges
implies all three common-neighbor products agree, defining $M_(i j) = T_(i t) T_(j t) in {+1, -1}$.

If $M$ is not rank-1 (i.e., $T$ is neither switching-equivalent to $+A$ nor to $-A$), root-cut double-counting forces
$M^2 = 13 M + 32 I_(45)$, so the integral matrix $W = 2 M - 13 I_(45)$ satisfies $W^2 = 297 I_(45)$. Reducing modulo
5 gives $(det W)^2 equiv 297^(45) equiv 2^(45) equiv 2 mod 5$ in `ZMod 5`. Since 2 is not a square in `ZMod 5`, no
such matrix exists (`q11_case1_signing_dichotomy` via `odd_square_obstruction (297 : ZMod 5)`). Hence
$T = plus.minus D A D$ for a diagonal sign matrix $D$.

If $T = +D A D$ (all-even), switching by $D$ produces skew-symmetric $c_(i j) in ZZ slash 3 ZZ$ with pairwise distinct
common-neighbor differences $c_(i t) - c_(j t)$. Mapping $0, 1, 2$ to the order-3 subgroup ${1, 2, 4} subset "ZMod" 7$
(`phase`) yields a $45 times 45$ matrix $W$ over `ZMod 7` whose off-diagonal entries of $W^2$ vanish because
$1 + 2 + 4 equiv 0 mod 7$ and whose diagonal equals 12, giving $W^2 = 12 I_(45)$ and
$(det W)^2 equiv 12^(45) equiv 5^(45) equiv 5 mod 7$. Since 5 is not a square in `ZMod 7`, all-even lifts are
impossible (`q11_case1_all_even_impossible`). Every Case 1 lift therefore yields an all-reflection symmetric map
$c : "Fin" 45 times "Fin" 45 -> ZZ slash 3 ZZ$ separating all common neighbors (`q11_case1_reflection_f3_reduction`).

Over $FF_3$, separation forces the linear sum system $E c = 0$ (990 equations in 270 edges) and non-vanishing
differences $F c != 0$. Spanning-tree gauge $c_(i j) -> c_(i j) + g_i + g_j$ leaves every difference
$(c_(i u) - c_(j u)) - (c_(i v) - c_(j v))$ invariant, so fixing a spanning tree to zero is without loss of
generality. Regenerating all 78 non-isomorphic $"srg"(45,12,3,3)$ graphs from three 54-trit seeds via $FF_3$-switching
(pairwise distinguished by sorted $K_4$-per-vertex multisets), 77 graphs admit an explicit Farkas dual
$E^top y = F_(r_0)$ (`q11_case1_f3_linear_dual_sound`). The sole remaining base, Hermitian $"GQ"(4,2)$ (nullity 57),
dies under quadratic linearization: using $x != 0 arrow.l.r.double x^2 = 1$ in $FF_3$, the lifted matrix $U$ of
pairwise products on a verified full-rank kernel basis $K$ admits a dual $z in FF_3^(990)$ with $U^top z = 0$ and
$sum z_r = 1$ (`q11_case1_f3_quad_dual_sound`).

== Case 2 Reduction

When 5 triples are fixed, `q11_signed_groups` yields a symmetric $20 times 20$ matrix $H$ partitioned into five
groups of four with $H^2 + 2 B_"blk" = 6 J + 9 I$ and an orthogonal signing $S$ with $|S| = H$ and $S^2 = 13 I_(20)$.
In `q11_case2_gram_seidel_ten`, Lean 4 proves that every row satisfies block sum $2 + delta_(g(i), x)$ (3 inside its
own group and 2 in every other group, summing to 11), so $G = 6 I - 2 B_"blk" - J + 2 H$ satisfies $G^2 = 12 G$ and
yields a $10 times 10$ symmetric Seidel matrix $C$ with zero diagonal, off-diagonal entries in ${+1, -1}$, and
$C^2 = 9 I_(10)$.

We now complete the unformalized geometric bridge from $C^2 = 9 I_(10)$ to the finite packing enumeration. Because
$G$ is symmetric and $G^2 = 12 G$, $G$ is positive semidefinite with rank $"tr"(G) slash 12 = 60 slash 12 = 5$, so
$G_(i j) = chevron.l v_i, v_j chevron.r$ for 20 vectors $v_1, dots, v_(20) in RR^5$ of squared norm 3. For each 4-block
$P$, summing $G_(i j)$ over $j in P$ gives $6 - 2(4) - 4 + 2(3) = 0$, so $sum_(i in P) v_i = 0$ in $RR^5$. Since
$||v_i minus.plus v_j||^2 = 6 minus.plus 2 G_(i j)$, we have $v_i = plus.minus v_j$ precisely when $G_(i j) = plus.minus 3$:
across distinct blocks $G_(i j) = 2 H_(i j) - 1$, so $H_(i j) = 2$ gives $v_i = +v_j$ ($G_(i j) = +3$) while $G_(i j) = -3$
is forbidden ($H_(i j) = -1 < 0$); within a block $G_(i j) = 2 H_(i j) - 3$, so $H_(i j) = 0$ ($i != j$) gives
$v_i = -v_j$ ($G_(i j) = -3$) while $H_(i j) = 2$ would give $G_(i j) = +1$, impossible since each row has a unique
entry $H_(i j) = 2$ and no other $G_(i j) = -3$ partner. Hence the 20 vectors lie on 10 equiangular lines in $RR^5$ at
angle $1 slash 3$ with Seidel matrix $C^2 = 9 I_(10)$. Switching signs of rows 1–9 so row 0 is $+1$ yields a
$9 times 9$ adjacency matrix $A_9 = (J_9 - I_9 - C') slash 2$ satisfying $A_9^2 + A_9 = 2 I_9 + 2 J_9$, i.e., an
$"srg"(9,4,1,2)$, which is unique up to isomorphism and isomorphic to $K_3 square K_3$ (Shrikhande 1959). Consequently
the 10 lines are unique up to orthogonal equivalence (van Lint and Seidel 1966) and coincide with the antipodal
quotient of the 20 vertices of the Johnson graph $J(6,3)$, represented by the 10 complementary pairs of 3-subsets of
${0, dots, 5}$ as vectors in ${+1, -1}^6$ orthogonal to $bold(1)$.

Define a *packing* as a multiset of five zero-sum 4-tuples of signed line vectors $(a, s) in {0, dots, 9} times {+1, -1}$
covering each of the 10 lines with total multiplicity 2 and obeying the sign rule above. Every zero-sum 4-tuple is
either a *Type I* antipodal-pair block ${(a, +1), (a, -1), (b, +1), (b, -1)}$ (45 pairs) or a *Type II* signed regular
tetrahedron of four distinct lines summing to zero (30 signed tetrahedra). Because a Type I line is already used twice
and any line shared across two Type II blocks must carry the same sign (since $G_(i j) != -3$ across blocks), Type I
and Type II blocks partition the 10 lines into disjoint subsets. Backtracking over $t_2 in {0, dots, 5}$ Type II blocks
(allowing repeats) plus all perfect matchings of the remaining $2(5 - t_2)$ lines into Type I blocks yields exactly
1,407 packings, collapsing under the full symmetry group $S_6 times {plus.minus 1}$ (order 1,440) into exactly 10
orbits; quotienting only by global sign of the Type II subset gives 1,176 canonical $20 times 20$ matrices $H$
(cross-checked via isomorphism invariants to lie strictly inside the 10 orbits).

Writing $S_(i j) = H_(i j)(1 - 2 x_(i j))$ on the 90 weight-1 edges reduces $S^2 equiv 0 mod 4$ to a binary linear
system $M_4 x = "rhs"_4$ over $FF_2$, eliminating 1,110 of the 1,176 canonical $H$ matrices via explicit $FF_2$ duals
(`q11_case2_mod4_sound`). For the remaining 66 matrices, diagonal sign switching $S -> D S D$ fixes a spanning tree of
19 weight-1 edges to $+1$ without loss of generality; on the verified full-rank mod-4 kernel $K$, $(S^2)_(i j) slash 4 mod 2$
is quadratic in the weight-1 kernel bits and linear in the 10 weight-2 edge sign flips with no cross terms, so an
explicit $FF_2$ dual $w_8$ with $w_8 dot z_0 = 1$ and vanishing parity on all linear, quadratic-pair, and weight-2
differences refutes every signing (`q11_case2_mod8_sound` interface).

= Verification and Transfer

#figure(
  table(
    columns: (auto, auto, 1fr, auto),
    stroke: none,
    align: (left, center, left, right),
    table.hline(stroke: 1.0pt),
    table.header([*Layer*], [*Units*], [*Artifact and Independent Checker*], [*Result*]),
    table.hline(stroke: 0.6pt),
    [Lean 4.33.1], [9 thms], [`C4Q11Lift45Closure.lean`, body+type lock `LockLift45Closure.lean` (2 negative lock mutants rejected), `leanchecker`, 165 decls, standard axioms only], [PASS],
    [Dual SAT LRAT], [176 proofs], [78 Case 1 SRGs + 10 Case 2 orbits (1,407 packings) $times$ 2 zero-shared-code CNF encoders + `cake_lpr`], [176 UNSAT],
    [Dual Exact Duals], [1,254 duals], [78 Case 1 $FF_3$ + 1,176 Case 2 $FF_2$ duals checked by Python + standalone C99 (`-Wall -Wextra -Werror`, 4/4 mutants rejected)], [1,254 PASS],
    [Dual SMT Checks], [6 checks], [ZMod 5/7 non-residue, cube-root sum, 4+8 split, $FF_3$ square, and Reiman 136 vs. 135 side-checks in Z3 + cvc5], [6 UNSAT],
    table.hline(stroke: 1.0pt),
  ),
  caption: [Independent clean-environment replay across four separate verification layers (9 Lean theorems, 176 dual-encoded `cake_lpr` SAT proofs, 1,254 exact finite-field duals, and 6 dual SMT side checks; 42 s wall time), while explicitly recording the two non-Lean completeness bridges.],
) <tab-verification>

@tab-verification summarizes our independent replay across four separate verification layers. Every SAT obstruction was
proved UNSAT using two zero-shared-code CNF encoders (one-hot BFS spanning tree vs. 2-bit auxiliary-difference DFS
spanning tree for Case 1; un-gauged XOR truth-table vs. tree-gauged sequential DP for Case 2) and independently verified
by `cake_lpr` with 176 globally unique LRAT digests. Every one of the 1,254 finite-field duals (78 Case 1 bases plus
1,176 Case 2 canonical $H$ matrices) was checked by both Python and a standalone C99 checker written strictly from the
mathematical specification.

@fig-obstruction displays the obstruction breakdown across the 1,254 matrices (Panel A) and tests out-of-sample
behavior of the generalized $FF_3$ sum-zero consistency operator on two external strongly regular graph catalogs
from McKay (Panel B). For any $"srg"(v, k, lambda, mu)$ with $3 divides lambda$ and $3 divides mu$, the homogeneous
system $E c = 0$ over $FF_3$ asking that $sum_(t in N(i) inter N(j)) (c_(i t) - c_(j t)) = 0$ for all $i < j$ always
contains the $(v - 1)$-dimensional vertex-potential gauge space ${g_i + g_j}$. We call a graph *gauge-rigid* if
$dim ker_(FF_3)(E) = v - 1$ (zero non-gauge solutions) and *linearly obstructed* if some common-neighbor difference
$c_(i t_1) - c_(j t_1) - (c_(i t_2) - c_(j t_2))$ vanishes identically on $ker_(FF_3)(E)$. Note that for $lambda, mu >= 6$,
pigeonhole already rules out pairwise-distinct $FF_3$ values; Panel B specifically measures whether the linear sum-zero
operator $E$ alone collapses non-gauge solutions. Locked before download, this operator linearly obstructs 225 of 227
graphs in `sr361566rep.g6` ($"srg"(36,15,6,6)$, 99.1%, 212 gauge-rigid) and 85 of 227 graphs in `sr351899.g6`
($"srg"(35,18,9,9)$, 37.4%, 44 gauge-rigid), totaling 310 of 454 graphs with zero edits.

#figure(
  image("fig1_lift45_obstruction_transfer.pdf", width: 95%),
  caption: [Panel A: Exact finite-field dual breakdown across 78 Case 1 $"srg"(45,12,3,3)$ bases (77 linear $FF_3$, 1 quadratic $FF_3$) and 1,176 Case 2 canonical $H$ matrices (1,110 mod-4 $FF_2$, 66 mod-8 $FF_2$). Panel B: Out-of-sample linear obstruction and gauge-rigidity rates of the generalized $FF_3$ sum-zero operator $E$ on McKay catalogs `sr361566rep.g6` and `sr351899.g6`.],
) <fig-obstruction>

= References

Boza, L. (2026). On Quadrilateral–Book Ramsey Numbers. _Zenodo_, August 24, 2026, DOI 10.5281/zenodo.22086492.

Chen, Y., and Zhong, Y. (2026). Exact Ramsey numbers for a quadrilateral versus a book with $q^2 - q + 1$ pages. _GitHub repository_ `ChenDuan01/ramsey-quadrilateral-books` (unrefereed, December 23, 2026).

Coolsaet, K., Degraer, J., and Spence, E. (2006). The strongly regular (45,12,3,3) graphs. _Electronic Journal of Combinatorics_, 13(1), \#R32.

Faudree, R. J., Rousseau, C. C., and Sheehan, J. (1978). More from the good book. _Proceedings of the Ninth Southeastern Conference on Combinatorics, Graph Theory, and Computing_, Congressus Numerantium 21, 289–299.

Hamilton, C. (2026). Formal Ramsey Theory Across Three Families: Quadrilateral-Book Exact Closures, Off-Diagonal Book Rigidity, and Copy-Lift Lower Bounds (original Lean dependency v1.1.0, DOI 10.5281/zenodo.25579345; revised attribution v1.2.0, DOI 10.5281/zenodo.25657401; Concept DOI 10.5281/zenodo.25574629). _Zenodo_.

Radziszowski, S. P. (2026). Small Ramsey numbers (Revision 18, April 2026). _Electronic Journal of Combinatorics_, Dynamic Survey DS1.

Shrikhande, S. S. (1959). The uniqueness of the $L_2$ association scheme. _Annals of Mathematical Statistics_, 30(3), 781–798.

van Lint, J. H., and Seidel, J. J. (1966). Equilateral point sets in elliptic geometry. _Indagationes Mathematicae_, 28, 335–348.
