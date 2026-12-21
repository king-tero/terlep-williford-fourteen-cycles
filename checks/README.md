# Independent checks on the Terlep–Williford graphs

This directory accompanies [the article](../heptagon.pdf). The scripts check polynomial identities, examples over small fields and counts obtained directly from the incidence equations. The proofs for arbitrary fields are in the paper.

## Run

Start in this directory with Python 3.10 or newer and a C++17 compiler named `c++`. Use a virtual environment for the two Python packages.

~~~bash
set -euo pipefail
python3 -m pip install --require-hashes --only-binary=:all: -r requirements.txt
python3 -B run_checks.py
~~~

The runner builds in a temporary directory. It runs the Python checks with `-O`, so they use explicit exceptions. The final two tests introduce an incorrect cycle count and a false Python condition. Both errors must be detected. Once the dependencies are installed, the checks run offline.

See the [complete reference output](reference-output.txt). The tests check exact polynomial identities independently of the way the expressions are printed.

## What is checked

* [cycles.cpp](cycles.cpp) constructs neighbors by solving the original seven triangular incidence equations. A separate residual predicate checks the equations and the inverse neighbor maps. Finite fields are represented in polynomial bases, with all field axioms checked exhaustively. The nonprime fields use `F4=F2[t]/(t²+t+1)`, `F8=F2[t]/(t³+t+1)`, `F9=F3[t]/(t²+1)`, and `F25=F5[t]/(t²+2)`. Integer coefficients are embedded in the prime subfield; element labels are never reduced modulo the field order to perform field arithmetic.
* The program enumerates all simple paths of a prescribed length from the zero point. It pairs paths with the same endpoint when exactly one starts with the zero line. For orders at most eight, it checks all interior intersections directly. For orders nine, eleven, and thirteen, it checks the absence of shorter cycles before using the depth-seven correction described below. Field order eight is enumerated through depth seven with direct interior-intersection checks, and all six members of its explicit fourteen-cycle family are checked separately, including simplicity and incidence. Field order twenty-five is used for field and local incidence checks, not full path enumeration.
* [symbolic_identities.py](symbolic_identities.py) checks segment moments, the telescoping identity, both eliminations when the numerator vanishes, the rational substitutions and their denominators in the nonzero case, and the moments of the alternating hexagons.
* [exceptional_cycles.py](exceptional_cycles.py) verifies the change of coordinates in Lemma 6, its triangular determinant, the displayed matrix and endpoint correction of Section 7.4, and the surviving coordinates in characteristics two and three. It checks incidence in both directions, line increments, the short alternating walks and all 21 entries of Table 1, including the terminal equations. The identities used for reduction to small characteristics are integral.
* [heptagon_chart.py](heptagon_chart.py) enumerates the nonzero-numerator case over the fields of orders five, seven and eleven. It solves the three linear moment conditions, imposes the two necessary corner restrictions and checks the last moments.
* [hexagons.py](hexagons.py) checks the determinant in Section 7.1, the rank-one example for all six shears with parameter outside the prime subfield of order three in the field of order nine, the cyclic words in characteristic two and the sums of the contributions to Theorem 4.
* [finite_geometry.py](finite_geometry.py) enumerates the word types and the nonzero-numerator abscissa patterns. It tests every normalized six- and seven-vertex polygon over the fields of orders five and seven, allowing repeated nonconsecutive vertices and vertical sides. It counts bases and parameters in the two possible ranks for field orders 3, 5, 7, 9, 11 and 25. For example, over the field of order nine the rank-zero and rank-one contributions are 18,432 and 28,224. Their sum divided by nine gives 5,184 twelve-cycles through each edge, agreeing with the incidence count.

* [wenger.py](wenger.py) independently recovers the twelve-cycle polynomial of Section 7.3 by expanding the adjacency multiplicities of Cioabă, Lazebnik and Li and the Ihara–Bass trace formula. It handles orders two, three and four via the spectrum of each component.
* [components.py](components.py) computes the additive rank of all fundamental cycle displacements over the prime field, with orders 2, 3, 4, 5, 7, 8, 9 and 16. With the two higher binary extensions the defining polynomials are `t³+t+1` and `t⁴+t+1`.

The incidence equations, with point `p=(p1,...,p8)` and line `l=(l1,...,l8)`, are

```text
p2+l2 = p1*l1
p3+l3 = p1*l2
p4+l4 = p1*l3
p5+l5 = p1*l4
p6+l6 = p2*l3 - 2*p3*l2 + p4*l1
p7+l7 = p1*l6 + p2*l4 - 3*p4*l2 + 2*p5*l1
p8+l8 = 2*p2*l6 - 3*p6*l2 + p7*l1
```

The graph has two disjoint copies of the eight-dimensional field vector space as its vertex classes. These equations are the definition used by every incidence check in this directory.

## Enumeration convention and correction

All cycle counts below refer to simple unoriented cycles containing the fixed edge between the zero point and the zero line. A pair of internally disjoint paths from the zero point to a common endpoint at depth `d`, exactly one starting through that edge, determines one such cycle of length `2d`. There is no division by an orientation factor in this convention.

When the radius-five neighborhood is a tree and the depth-six checks exclude shorter cycles, distinct depth-six branches meet only at their endpoints. At depth seven, an intersecting pair must have the same depth-six vertex. Every twelve-cycle through the fixed edge contributes exactly `q−2` such pairs, from the choices of a common final neighbor other than its two predecessors. Therefore

```text
C14 = depth_seven_endpoint_pairs − (q−2)*C12.
```

The code uses this correction only after the necessary shorter-cycle checks. For orders three, five, and seven it also compares the corrected count with the direct interior-intersection count. It uses direct counts for even orders. The presence of eight-cycles rules out this correction there.

## Reference counts

| Field order | Characteristic | Girth at the fixed edge | Twelve-cycles through that edge | Fourteen-cycles through that edge |
|---:|---:|---:|---:|---:|
| 2 | 2 | 8 | 0 | 0 |
| 3 | 3 | 12 | 12 | 28 |
| 4 | 2 | 8 | 756 | 4536 |
| 5 | 5 | 12 | 96 | 0 |
| 7 | 7 | 12 | 576 | 0 |
| 8 | 2 | 8 | 87612 | 2762424 |
| 9 | 3 | 12 | 5184 | 92736 |
| 11 | 11 | 12 | 6000 | 0 |
| 13 | 13 | 12 | 13536 | 0 |

At field orders two, four, and eight, the numbers of eight-cycles through the fixed edge are respectively one, twenty-seven, and three hundred forty-three. The full graph at order two is checked to consist of sixty-four components, each an eight-cycle.

The twelve-cycle counts agree with [Theorem 4](../heptagon.pdf) in all three characteristic ranges. Multiplying the per-edge count by `q⁹/12` gives the total by the transitivity argument of Section 7.4. The fourteen-cycle column records finite counts. Theorem 2 classifies their vanishing for all prime powers.

For a shorter run, select field orders on the command line.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -pedantic cycles.cpp -o cycles
./cycles 4 8 9
```
