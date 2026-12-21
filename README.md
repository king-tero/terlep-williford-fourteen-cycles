# Fourteen-cycles in the Terlep–Williford graphs

Bernardo Quintero

[![Verify the article package](https://github.com/king-tero/terlep-williford-fourteen-cycles/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/terlep-williford-fourteen-cycles/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25506082.svg)](https://doi.org/10.5281/zenodo.25506082)

**DOI (v2):** [`10.5281/zenodo.25506082`](https://doi.org/10.5281/zenodo.25506082) (v1: [`10.5281/zenodo.25502380`](https://doi.org/10.5281/zenodo.25502380)) · **certXiv:** [certxiv:2612.00151](https://certxiv.org/abs/certxiv:2612.00151) · **Author:** Bernardo Quintero ([ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X))

[Article](heptagon.pdf) · [Source](heptagon.tex) · [Formal statements](validation/report/statements.txt) · [Claim map](validation/claims.json)

Why can a dense graph have many twelve-cycles but no fourteen-cycle? Project a walk in the [Terlep–Williford graph](https://doi.org/10.1137/11085298X) onto the plane. Outside characteristics two and three, a fourteen-cycle would give a heptagon with zero signed area and vanishing first and second moments. We show that three consecutive vertices would have to be collinear. The two lines of the walk meeting there would coincide.

This gives a computer-free answer to [Lazebnik, Sun and Wang, Problem 6, p. 121](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/3/7714/files/2022/03/Lazebnik_Sun_Wang_12_2016.pdf#page=17), also stated as [Lazebnik and Wang, Problem 24, p. 23](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds28/pdf/#page=23). The seven equations are those of Section 4.7 of the latter survey.

## Results

* **Theorem 1.** Over every field of characteristic different from two and three, even a cyclically nonbacktracking closed walk of length fourteen is impossible.
* **Theorem 2.** Over a finite field of order $q$ and characteristic $p$, the graph contains a fourteen-cycle exactly when $p$ is two or three and $q>2$.
* **Theorem 3.** The girth is twelve for odd $q$ and eight for even $q$. At $q=2$ the graph is the disjoint union of 64 eight-cycles.
* **Theorem 4.** Every edge is on the same number $N_{12}(q)$ of twelve-cycles. The graph has $q^9 N_{12}(q)/12$ such cycles in all.

| Characteristic | $N_{12}(q)/(q-1)^2$ |
|---|---|
| $p\ge 5$ | $q^2-7q+16$ |
| $p=3$ | $2q^2-11q+18$ |
| $p=2$ | $(q-2)(q^3-7q^2+36q-54)$ |

**Theorem 5.** The number of components is $q^{z+\max(0,5-q)}$, where $z$ counts the zero entries in $(2,2,6)$ in the field. Thus the graph is connected exactly in characteristics at least five. At $q=2,3,4$ the component counts are $64,27,256$.

The first four equations give the Wenger graph $W_4(q)$. In characteristic two the full graph splits into $q^3$ copies of $W_4(q)$, which can themselves be disconnected. The article explains how the theorem of [Lazebnik and Viglione](https://doi.org/10.1002/jgt.10064) on Wenger components enters the count and how the last three equations change the answer. Section 7.3 distinguishes the [known girth multiplicity](https://arxiv.org/abs/2311.04401v1) from the twelve-cycle count and relates the latter to the [adjacency spectrum](https://doi.org/10.1016/j.jctb.2014.02.008).

## What is formalized

The [Lean project](lean/Heptagon.lean) starts from the incidence equations. The exported proofs cover [210 named targets](validation/targets.txt). The following statements are in the namespace `Heptagon`.

| Result | Entry point |
|---|---|
| Obstruction for a proper heptagon with six vanishing moments in any characteristic other than two | `no_planar_heptagon` |
| Walk obstruction and exclusion of a copy of the fourteen-cycle in Theorem 1 | `no_fourteen_walk`, `cycle14_free` |
| Construction in the exceptional characteristics and the exact criterion in Theorem 2 | `cycle14_exceptional`, `cycle14_iff_char` |
| Girth in Theorem 3, including the two explicit constructions | `tw_girth`, `cycle8_of_two`, `cycle12_of_odd` |
| Twelve-cycles per edge and in total in Theorem 4 | `twelve_per_edge`, `twelve_total` |
| Connected components and connectivity in Theorem 5 | `tw_components`, `tw_connected_iff` |
| Edge transitivity and the parallel-line lemma | `tw_edge_transitive`, `hex_parallel_lines` |
| Graph size, degree and extremal lower bound | `tw_vertices`, `tw_edges`, `tw_degree`, `tw_extremal` |

The [printed definitions](validation/report/statements.txt) specify the graph and its cycles. An injective map from the twelve-cycle starting with a given point and line counts each unoriented cycle through that edge once. The unrooted count is the cardinality of a set of distinct edge sets. The formal proof of Theorem 5 determines directly which changes in the six coordinates can be realized by walks. Literature comparisons, the Wenger spectral calculation and illustrative examples lie outside these formal statements.

The [independent checks](checks/README.md) include exact polynomial identities, exhaustive small planar cases, and counts from the original incidence equations. For example, over the field of order nine, an edge lies on 5,184 twelve-cycles and 92,736 fourteen-cycles. The finite checks supplement the proofs.

## Reproduction

Start in the repository root with Bash, GNU coreutils and zstd. The [finite checks](checks/README.md) require Python 3.10 or newer, SymPy and a C++17 compiler. In a Python environment with the [requirements](checks/requirements.txt) installed, run the following commands.

~~~bash
set -euo pipefail
sha256sum --strict -c SHA256SUMS
python3 -B checks/run_checks.py
mkdir -p results
zstd -dc validation/heptagon.ndjson.zst > results/heptagon.ndjson
(cd results && sha256sum -c ../validation/export.sha256)
python3 -B validation/coverage.py results/heptagon.ndjson validation/targets.txt \
  | diff -u validation/report/coverage.log -
~~~

The [workflow](.github/workflows/verify.yml) runs the artifact checks on pushes and pull requests. The Lean build is available by manual dispatch. For the external kernels and negative controls, see the [replay guide](validation/README.md).

To reproduce the PDF, use pdfLaTeX with Latin Modern, AMS, geometry, booktabs, microtype and hyperref. The included PDF used pdfTeX 1.40.28. Other installations may give different PDF bytes.

~~~bash
set -eu
export SOURCE_DATE_EPOCH=1797724800 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -file-line-error -no-shell-escape -interaction=nonstopmode -halt-on-error heptagon.tex
done
~~~

## Disclosure and license

The author used AI in the research, Lean formalization, verification and writing of this work.

[Apache License 2.0](LICENSE)
