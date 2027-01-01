# (3,5)-Biregular Palette-Index Dichotomy

In a proper edge coloring, each vertex sees a set of colors called its *palette*.
The palette index minimizes the number of distinct palettes over all finite color budgets.
For degree pairs (3,5), the minimum depends on one question. Can pairwise disjoint
cycles cover all degree-five vertices? If so the index is five. Otherwise it is six.
A cyclic interval five-coloring always exists and always uses six palettes.
It therefore minimizes the palette count only in the second case.

The package proves **nine of ten assessed claims** in Lean. All nine statements
selected for comparison have proofs. The additional claim about polynomial
running time remains unformalized.

## Compared statements

The main (3,5) results concern finite nonempty loopless bipartite multigraphs.
Parallel edges can form a cycle of length two. Connectivity and simplicity are
required only where the individual statements specify them.

**C1.** Every finite nonempty (3,5)-biregular bipartite multigraph admits an MF-subgraph and a cyclic interval five-coloring. Its palette index is five or six.

**C2.** Five colors suffice to attain the index. Index five is equivalent to a disjoint cycle cover of the degree-five side, a spanning even cover, a 2-factor after adding loops on the degree-three side, and the stated parity cut condition.

**C3.** For every natural t, a connected simple (3,5)-biregular bipartite graph on 344 + 8t vertices has five vertex-disjoint bridges and index six.

**C4.** For (3,5), Tutte's construction on the graph with one loop added at each degree-three vertex has eight vertices per original vertex. Each 2-factor has exactly 6 to the power of the original vertex count matching preimages. The matching potential is at most four times the size of the degree-five side. Every perfect matching projects to a 2-factor. Running time is outside this formalization. The library also proves the local stopping rules and bounds on improving exchanges. See [Scope of the formalization](BARRIERS.md).

**C5.** For five colors and at most six palettes the missing pairs form either a disjoint edge and triangle or a five-cycle with specified multiplicities. A cyclic interval five-coloring attains the index exactly when no disjoint cycle cover of the degree-five side exists.

**C6.** Deleting bridges localizes the cycle-cover test. For a nonempty loopless multigraph and t at least one and at least the maximum degree, cyclic interval t-colorability is equivalent to colorability of every component with bridge ends restored as pendant edges. The two local tests can differ.

**C7.** For r ≥ 2, a cyclic interval (2r+1)-coloring of a (2r−1,2r+1)-biregular multigraph is equivalent to the specified layer decomposition. For simple graphs at r = 3 or 4 the first layer gives index at most 3r.

**C8.** For r ≥ 2 and a finite nonempty (2r−1,2r+1)-biregular bipartite multigraph, let h be the largest half-degree of a spanning even regular subgraph after loop addition. Every proper (2r+1)-coloring has at least 2r+2−h ≥ r+3 palettes, with the stated equality constraints. The unrestricted bounds are five at (3,5) and six at (5,7) and (7,9). A 32-vertex (7,9) example attains six using 13 colors.

**C9.** For a finite nonempty (a,b)-biregular bipartite multigraph with 1 ≤ a < b put k = ⌈b/a⌉. At integral ratios the index skips k+2, with k+1 characterized by a regular partition. At ratio two, connected simple (3t,6t)-biregular examples attain k+3 = 5 for every positive odd t. At nonintegral ratios the lower bound is k+2, rising to k+3 unless twice the ratio is integral. Two residual structures characterize equality at half-integral ratios.

## Checking the package

Use the Lean toolchain pinned in `lean-toolchain` with the Mathlib revision in
`lake-manifest.json`. From the package root run

```sh
lake build
lake build PaletteIndexBiregular.Sanity
lake env lean PaletteIndexBiregular/Verify.lean
```

Solution.lean imports the proofs of all nine comparison statements from PaletteIndexBiregular. The library and Solution.lean contain zero sorry and zero native_decide. Challenge.lean intentionally has nine sorry placeholders for comparison. PaletteIndexBiregular/Verify.lean checks the explicitly queried theorems, including all nine compared theorems. Independent Palomar Comparator verification remains a separate submission step.

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
The theorem names in `comparator.json` follow C1 through C9 in order.
The precise signatures are in `Challenge.lean`, and their proofs are exported by
`PaletteIndexBiregular/Main.lean`. The examples in `PaletteIndexBiregular/Sanity.lean`
test definitions and shared degree hypotheses. A degree example alone gives no
evidence for a further cut, coloring or factor assumption.

AI systems carried out the mathematical research and Lean formalization. No human mathematician has yet refereed the proof.

## Prior work

The questions at (3,5) come from Conjectures 1.3 and 1.4 of Casselgren and
Petrosyan (2019). Conjecture 1.3 was first posed by Casselgren and Toft (2015).
Casselgren, Petrosyan and Toft (2017, Theorem 2.2) proved that a (3,5)-biregular
graph has a cyclic interval 5-coloring if and only if it has an MF-subgraph, and
conjectured that every such graph has one. C1 proves that conjecture for
multigraphs and gets the coloring from the sufficiency direction of their
criterion, proved here by an adaptation of their path construction
(`cyclic_interval_5_coloring_of_mf`). C1 also proves again, by its own
argument, the lower bound five of Proposition 4.15 of Casselgren and Petrosyan.
The general conjectures remain outside the scope of this package.
The following works are the sources of the problem and further background.

- Carl Johan Casselgren, Petros A. Petrosyan. [Some results on the palette index of graphs](https://arxiv.org/abs/1805.00260).
- Petros A. Petrosyan. [On the Palette Index of Bipartite Graphs](https://csit.am/2017/Proceedings/DMCA/DMCA13.pdf).
- Carl Johan Casselgren, Petros A. Petrosyan, Bjarne Toft. [On interval and cyclic interval edge colorings of (3,5)-biregular graphs](https://doi.org/10.1016/j.disc.2016.09.020).
- Armen S. Asratian, Carl Johan Casselgren, Petros A. Petrosyan. [Some Results on Cyclic Interval Edge Colorings of Graphs](https://arxiv.org/abs/1606.09389).
- Carl Johan Casselgren. [A note on one-sided interval edge colorings of bipartite graphs](https://www.sciencedirect.com/science/article/pii/S0012365X21004039).
- Khachik S. Smbatyan. [Two results on the palette index of graphs](https://doi.org/10.46991/pysu:a/2021.55.1.036).
- MathDB. [The palette-index bound for biregular graphs](https://mathdb.com/p/t33b65e02d45/the-palette-index-bound-for-biregular-graphs).

The matching, factor and parity arguments also draw on the following classical work.

- Jack Edmonds. [Paths, Trees, and Flowers](https://doi.org/10.4153/CJM-1965-045-4) (pp. 451–452, matching time bound).
- Kostochka, Raspaud, Toft, West and Zirlin, [Cut-edges and regular factors in regular graphs of odd degree](https://doi.org/10.1007/s00373-020-02242-0). Theorem 1.4 in arXiv:1806.05347 gives the Belck and Tutte factor criterion used with loops. The parity cut condition of C2 is this criterion for 2-factors of the graph with one loop added at each degree-three vertex.
- L. Lovász, [The factorization of graphs. II](https://doi.org/10.1007/BF01889919), Acta Mathematica Academiae Scientiarum Hungaricae 23 (1972), 223–246. The parity (g, f)-factor theorem. The written proof in `sources/proof.md` derives the cut condition of C2 from its case g = f = 2 on the degree-five side and g = 0, f = 2 on the degree-three side, and the Lean statement calls the condition Lovász's. The two forms give the same inequality: a loop adds two to a degree, so a 2-factor of the graph with loops is exactly a subgraph with these parity bounds. The library proves this case itself (`lovasz_cut_of_two_factor`, `two_factor_of_lovasz_cut`), through Tutte's reduction and Mathlib's `SimpleGraph.tutte`. The original text was not opened.
- Alan J. Hoffman, [Some recent applications of the theory of linear inequalities to extremal combinatorial analysis](https://doi.org/10.1090/psapm/010/0114759), Proceedings of Symposia in Applied Mathematics 10 (1960), 113–127. Hoffman's circulation theorem, which the written proof uses to extract the subgraph of the MF-subgraph in C1 and the first layer in C7. The library proves the bipartite form it needs as `hoffman_bipartite_subgraph`. The original text was not opened.
- Dénes König, [Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre](https://doi.org/10.1007/BF01456961), Mathematische Annalen 77 (1916), 453–465. The edge-coloring theorem for bipartite multigraphs, proved here as `konig_edge_coloring` and used in C2, C7, C8 and C9. The original text was not consulted.
- Julius Petersen, [Die Theorie der regulären graphs](https://doi.org/10.1007/BF02392606), Acta Mathematica 15 (1891), 193–220. The 2-factor theorem for regular multigraphs of even degree, proved here with loops as `petersen_two_factor_decomp` and used in C7 and C8. The original text was not consulted.
- W. T. Tutte. [A Short Proof of the Factor Theorem for Finite Graphs](https://doi.org/10.4153/CJM-1954-033-3), Canadian Journal of Mathematics 6 (1954), 347–352, pp. 348–349. Tutte's reduction from prescribed degrees to perfect matchings, specialized to degree two with distinct incidences for the two ends of each loop. C4 is about this construction (`tutteRel`, `tutteGraph`).

The literature search also identified the following sources. Their original texts were not checked and no argument here relies on them.

- Mirko Horňák, Juraj Hudák. [On the Palette Index of Complete Bipartite Graphs](https://doi.org/10.7151/dmgt.2015).
- Aghasi B. Ghazaryan, Petros A. Petrosyan. [On the palette index of graphs having a spanning star](https://doi.org/10.46991/pysu:a/2022.56.3.085).
- Carl Johan Casselgren, Bjarne Toft. [On Interval Edge Colorings of Biregular Bipartite Graphs With Small Vertex Degrees](https://doi.org/10.1002/jgt.21841). Where Conjecture 1.3 was first posed.

Further comparisons in the manuscript use the following sources.

- Mirko Horňák, Rafał Kalinowski, Mariusz Meszka, Mariusz Woźniak. [Minimum Number of Palettes in Edge Colorings](https://doi.org/10.1007/s00373-013-1298-8). Introduction of palette index and connected cubic graph dichotomy.
- Simona Bonvicini, Giuseppe Mazzuoccolo. [Edge-colorings of 4-regular graphs with the minimum number of palettes](https://doi.org/10.1007/s00373-015-1658-7). Relation to cycle decompositions and even factors in regular graphs of degree four.
- Domenico Labbate, Davide Mattiolo, Giuseppe Mazzuoccolo, Federico Romaniello, Gloria Tabarelli. [A Characterization of Graphs with Small Palette Index](https://doi.org/10.3390/sym15010154). Decomposition into regular subgraphs for palette index at most three.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
