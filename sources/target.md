# Cyclic Interval 5-Colorings, Exact Palette-Index Dichotomy, and Bridge-Deletion Localization for (3,5)-Biregular Multigraphs

## Primary Source Conjectures (Verbatim)

From Carl Johan Casselgren and Petros A. Petrosyan, *"Some results on the palette index of graphs"*, Discrete Mathematics & Theoretical Computer Science, Vol. 21 no. 3 (2019), paper #11 (arXiv:1805.00260v4, p. 3):

> **Conjecture 1.3.** Every $(a,b)$-biregular graph admits a cyclic interval $\max\{a,b\}$-coloring.

> **Conjecture 1.4.** For any $(a,b)$-biregular graph $G$, $\check{s}(G)\leq 1+\max\{a,b\}$.

(Conjecture 1.3 was originally posed by Casselgren and Toft (2015); Casselgren, Petrosyan, and Toft (2017) proved that a $(3,5)$-biregular graph admits a cyclic interval $5$-coloring if and only if it contains an MF-subgraph, and proved cyclic interval $6$-colorability.)

## Definitions and Conventions

Throughout, a **multigraph** means a finite loopless undirected multigraph (parallel edges permitted, loops forbidden unless explicitly added in an auxiliary construction), and a **simple graph** (or **graph**) means a finite simple undirected graph. All degree counts $d_G(v)$, edge multiplicities $\mu_G(x, y)$, and cut counts $e_G(A, B)$ count edges with multiplicity. In a loopless multigraph, a **cycle** includes a $2$-cycle formed by a pair of parallel edges between two vertices.

- A **proper edge coloring** $\varphi : E(G) \to C$ (for a finite color set $C$) assigns distinct colors to any two distinct edges incident with a common vertex.
- The **palette** of a vertex $v \in V(G)$ under $\varphi$ is $S_G(v, \varphi) = \{\varphi(e) : e \in E(G) \text{ is incident with } v\}$.
- The **palette index** $\check{s}(G)$ of $G$ is the minimum of $|\{S_G(v, \varphi) : v \in V(G)\}|$ over all proper edge colorings $\varphi$ of $G$ (with no restriction on the number of colors $|C|$).
- A **cyclic interval $t$-coloring** of $G$ (for an integer $t \ge \max(1, \Delta(G))$) is a proper edge coloring $\varphi : E(G) \to \mathbb{Z}/t\mathbb{Z}$ such that for every $v \in V(G)$, the palette $S_G(v, \varphi)$ is a cyclic interval in $\mathbb{Z}/t\mathbb{Z}$ (that is, a set of consecutive residues modulo $t$, including $\emptyset$ and the full set $\mathbb{Z}/t\mathbb{Z}$).
- For integers $1 \le a < b$, an **$(a, b)$-biregular** multigraph (or simple graph) is a finite nonempty bipartite loopless multigraph (or simple graph) $G = (X, Y; E)$ with bipartition $(X, Y)$ ($X \neq \emptyset$, $Y \neq \emptyset$) such that $d_G(x) = a$ for every $x \in X$ and $d_G(y) = b$ for every $y \in Y$. Connectivity is not assumed unless explicitly stated.
- A **bridge** (or cut-edge) of a multigraph $G$ is an edge whose deletion increases the number of connected components of $G$. We write $B(G) \subseteq E(G)$ for the set of all bridges of $G$.
- Given a multigraph $G$ with bridge set $B(G)$ and connected components $H_1, \dots, H_m$ of $G - B(G)$ (including isolated vertices), the **stub-augmented multigraph** $\widehat{H}_i$ of $H_i$ is obtained from $H_i$ by attaching, for each bridge $e \in B(G)$ incident with a vertex $v \in V(H_i)$, one fresh degree-$1$ pendant vertex $p_{e, i}$ joined to $v$ by a pendant stub edge (so every original vertex $v \in V(H_i)$ satisfies $d_{\widehat{H}_i}(v) = d_G(v)$ and every pendant vertex has degree $1$). In an $(a, b)$-biregular multigraph $G = (X, Y)$, a component $H_i = \{y\}$ consisting of a single vertex $y \in Y$ (every incident edge of $y$ in $G$ is a bridge) is called an **isolated high** (so $\widehat{H}_i \cong K_{1, b}$), and a component $H_i = \{x\}$ with $x \in X$ is called an **isolated low** (so $\widehat{H}_i \cong K_{1, a}$).
- A **matching edge set** $M \subseteq E(G)$ is a set of pairwise vertex-disjoint edges of $G$, and $V(M) \subseteq V(G)$ denotes the set of vertices incident with an edge of $M$ (the vertices covered by $M$). We say $M$ **saturates** $Y$ if $Y \subseteq V(M)$.
- Given a multigraph $G = (X, Y; E)$ and disjoint subsets $S, T \subseteq V(G)$, $e_G(S, T)$ denotes the number of edges with one endpoint in $S$ and one endpoint in $T$, and $q_{\mathrm{odd}}(S, T)$ denotes the number of connected components $C$ of $G - (S \cup T)$ for which $e_G(C, T)$ is odd.
- An **MF-subgraph** of a $(3, 5)$-biregular multigraph $G = (X, Y)$ is a pair $(M, B)$ where $M \subseteq E(G)$ is a matching edge set saturating $Y$ and $B$ is a spanning subgraph of $G - M$ satisfying $d_B(y) = 2$ for every $y \in Y$, $d_B(x) = 2$ for every $x \in X \setminus V(M)$, and $d_B(x) \in \{0, 1\}$ for every $x \in X \cap V(M)$.
- For any $(2r - 1, 2r + 1)$-biregular multigraph $G = (X, Y)$ ($r \ge 2$), $G^+$ denotes the $(2r + 1)$-regular looped multigraph obtained from $G$ by adding one loop at each $x \in X$, where each loop contributes $2$ to the degree of its vertex.

## Main Theorems

### Theorem 1 (Unconditional Resolution of Conjectures 1.3 and 1.4 for $(3, 5)$-Biregular Multigraphs)

Every finite nonempty $(3, 5)$-biregular bipartite loopless multigraph $G = (X, Y)$ (connectivity not assumed) admits an MF-subgraph $(M, B)$ and a cyclic interval $5$-coloring. Consequently, without any connectivity or bridge assumptions,
$$5 \le \check{s}(G) \le 6 = 1 + \max\{3, 5\}.$$

### Theorem 2 (Exact Structural, Min-Max, Color-Budget, and Algorithmic Dichotomy for $(3, 5)$-Biregular Multigraphs)

Let $G = (X, Y)$ be any finite nonempty $(3, 5)$-biregular bipartite loopless multigraph (connectivity not assumed).

1. **Exact unrestricted range and $\Delta$-color sufficiency:** $\check{s}(G) \in \{5, 6\}$ (over all proper edge colorings with any finite number of colors), and there always exists a proper $5$-edge-coloring of $G$ attaining $\check{s}(G)$ distinct palettes (extra colors beyond $\Delta(G) = 5$ can never reduce the palette index).
2. **Structural and min-max characterization:** The following four conditions are equivalent:
   - (i) $\check{s}(G) = 5$ (over all proper edge colorings with any finite number of colors);
   - (ii) $G$ admits a proper $5$-edge-coloring with $5$ distinct palettes;
   - (iii) $G$ contains a spanning even subgraph $E$ with $d_E(y) = 2$ for every $y \in Y$ and $d_E(x) \in \{0, 2\}$ for every $x \in X$ — equivalently, $G$ contains a collection of pairwise vertex-disjoint cycles (allowing parallel-edge $2$-cycles) whose vertex union contains $Y$, or equivalently the $5$-regular looped multigraph $G^+$ has a spanning $2$-regular subgraph ($2$-factor);
   - (iv) For every pair of disjoint subsets $S, T \subseteq V(G)$,
     $$2|S| + 3|T| \ge e_G(S, T) + q_{\mathrm{odd}}(S, T).$$
   Otherwise $\check{s}(G) = 6$.
3. **Infinite family with at most one bridge per vertex attaining $\check{s}(G) = 6$:** There exist infinitely many pairwise non-isomorphic connected simple $(3, 5)$-biregular graphs $G$ (on $344 + 8t$ vertices for every integer $t \ge 0$) in which every vertex is incident with at most one bridge (in fact $G$ has exactly $5$ bridges, pairwise vertex-disjoint), yet $\check{s}(G) = 6$.
4. **Polynomial-time computability:** Given a finite nonempty $(3, 5)$-biregular bipartite loopless multigraph $G$, deciding whether $\check{s}(G) = 5$ or $\check{s}(G) = 6$, constructing a cyclic interval $5$-coloring of $G$ (via Theorem 1), and constructing a palette-optimal proper $5$-edge-coloring of $G$ attaining $\check{s}(G)$ distinct palettes can each be carried out in polynomial time in $|V(G)|$.

### Corollary 2.1 (Exact $5$-Color Missing-Pair Support Classification vs. Unrestricted Optimality of Cyclic Interval $5$-Colorings)

Let $G = (X, Y)$ be any finite nonempty $(3, 5)$-biregular bipartite loopless multigraph (connectivity not assumed), and let $\varphi : E(G) \to C$ be any proper $5$-edge-coloring ($|C| = 5$) producing $p \le 6$ distinct palettes. Let $L$ be the simple graph on vertex set $C$ whose edge set $E_L$ consists of the distinct $2$-element missing pairs $C \setminus S_G(x, \varphi)$ ($x \in X$), weighted by their positive multiplicities $w(e) = |\{x \in X : C \setminus S_G(x, \varphi) = e\}|$. Then:

1. **Fixed $5$-color support classification:** $p \in \{5, 6\}$, and up to relabeling the $5$ colors in $C$:
   - if $p = 5$, then $L \cong K_2 \sqcup K_3$, the unique edge of the $K_2$ component has multiplicity $\frac{2}{3}|Y|$, and each of the three edges of the $K_3$ component has multiplicity $\frac{1}{3}|Y|$;
   - if $p = 6$, then $L \cong C_5$, each of the five edges of $C_5$ has multiplicity $\frac{1}{3}|Y|$, and $\varphi$ is (after a single global permutation of $C$) a cyclic interval $5$-coloring of $G$.
2. **Exact palette count of cyclic interval $5$-colorings:** Every cyclic interval $5$-coloring of $G$ produces exact palette count $6$ (with each of the five cyclic-arc $X$-palettes occurring at exactly $\frac{1}{3}|Y|$ vertices of $X$ and the full $Y$-palette occurring at all $|Y|$ vertices of $Y$); in particular, no cyclic interval $5$-coloring of $G$ ever attains $5$ palettes.
3. **Link to the unrestricted optimum $\check{s}(G)$:** A cyclic interval $5$-coloring of $G$ attains the unrestricted palette index $\check{s}(G)$ (over all finite color budgets) if and only if $G$ admits no collection of pairwise vertex-disjoint cycles (allowing parallel-edge $2$-cycles) covering $Y$.

### Corollary 2.2 (Bridge-Deletion Localization of the $(3, 5)$ Dichotomy vs. Cyclic Interval Assembly)

Let $G = (X, Y)$ be any finite nonempty $(3, 5)$-biregular bipartite loopless multigraph (connectivity not assumed), let $B(G) \subseteq E(G)$ be its set of bridges, and let $H_1, \dots, H_m$ be the connected components of $G - B(G)$ (including isolated lows and isolated highs), with corresponding stub-augmented multigraphs $\widehat{H}_1, \dots, \widehat{H}_m$. Then:

1. **Local Test A (Bridge-deleted cycle-cover localization of $\check{s}(G)$):**
   $$\check{s}(G) = 5 \iff \text{every component } H_i \text{ of } G - B(G) \text{ contains a collection of pairwise vertex-disjoint cycles (allowing parallel-edge } 2\text{-cycles) covering } V(H_i) \cap Y$$
   (vacuously satisfied whenever $V(H_i) \cap Y = \emptyset$). Equivalently, $\check{s}(G) = 6$ if and only if at least one component $H_i$ of $G - B(G)$ lacks pairwise vertex-disjoint cycles covering $V(H_i) \cap Y$. In particular:
   - any isolated high $H_i = \{y\}$ ($y \in Y$ incident with $5$ bridges) immediately certifies $\check{s}(G) = 6$;
   - a connected simple $(3, 5)$-biregular graph with no isolated highs can still have $\check{s}(G) = 6$ via a nontrivial $2$-edge-connected component failing Local Test A (e.g., the central component of $G^{(t)}$ in Theorem 2(3));
   - conversely, there exists a connected simple $(3, 5)$-biregular graph on $24$ vertices ($|X| = 15$, $|Y| = 9$) with a bridge in which every component of $G - B(G)$ passes Local Test A, attaining $\check{s}(G) = 5$.
2. **Local Test B (Bridge-forest cyclic interval assembly via pendant stubs and rotations):**
   More generally, for any finite nonempty loopless multigraph $G$ with bridge set $B(G)$, connected components $H_1, \dots, H_m$ of $G - B(G)$, stub-augmented components $\widehat{H}_1, \dots, \widehat{H}_m$, and any integer $t \ge \max(1, \Delta(G))$, $G$ admits a cyclic interval $t$-coloring if and only if every $\widehat{H}_i$ admits a cyclic interval $t$-coloring (assembled across the acyclic bridge-block forest by cyclic shifts $c \mapsto c + \delta \pmod t$ on child components to agree on each parent bridge stub). For every $(3, 5)$-biregular multigraph with $t = 5$, every $\widehat{H}_i$ passes Local Test B unconditionally (by Theorem 1; trivially for isolated highs $\widehat{H}_i \cong K_{1, 5}$ and isolated lows $\widehat{H}_i \cong K_{1, 3}$).
3. **Separation of the two local tests:**
   Every isolated high $H_i = \{y\}$ fails Local Test A (forcing $\check{s}(G) = 6$) yet its stub-augmented star $\widehat{H}_i \cong K_{1, 5}$ passes Local Test B trivially (imposing no cyclic color coupling between its $5$ bridge arms). Moreover, in any proper $5$-edge-coloring of a $(3, 5)$-biregular multigraph $G$ with $5$ palettes (whose missing-pair support is $L \cong K_2 \sqcup K_3$ by Corollary 2.1(1)), no bridge $e \in B(G)$ can receive either of the two colors in the $K_2$ component; thus rotation assembly across the bridge forest relies on the color-transitive symmetry of $L \cong C_5$ and does not transfer to $5$-palette systems.

### Theorem 3 (Multi-Layer Characterization, Unconditional First-Layer Bound, Factor Lower Bound, and Color-Budget Threshold for $(2r - 1, 2r + 1)$-Biregular Multigraphs)

Let $r \ge 2$ be an integer.

1. **Exact multi-layer characterization of cyclic interval $(2r + 1)$-colorings:** A finite nonempty $(2r - 1, 2r + 1)$-biregular bipartite loopless multigraph $G = (X, Y)$ admits a cyclic interval $(2r + 1)$-coloring if and only if $E(G)$ admits a partition $E(G) = M \sqcup E(H_1) \sqcup \dots \sqcup E(H_r)$ where $M \subseteq E(G)$ is a matching edge set saturating $Y$, $W_0 := X \setminus V(M)$, $X \cap V(M)$ partitions into $W_1 \sqcup \dots \sqcup W_r$, and $H_1, \dots, H_r$ are spanning subgraphs of $G$ such that for each $j \in \{1, \dots, r\}$:
   - $d_{H_j}(y) = 2$ for every $y \in Y$;
   - if $1 \le j \le r - 1$, then $d_{H_j}(x) = 1$ for $x \in W_{j-1} \cup W_j$ and $d_{H_j}(x) = 2$ for all $x \in X \setminus (W_{j-1} \cup W_j)$;
   - if $j = r$, then $d_{H_r}(x) = 1$ for $x \in W_{r-1}$, $d_{H_r}(x) = 0$ for $x \in W_r$, and $d_{H_r}(x) = 2$ for all $x \in X \setminus (W_{r-1} \cup W_r)$.
2. **Unconditional first-layer existence and global upper bound for simple $(5, 7)$- and $(7, 9)$-biregular graphs:** For $r \in \{3, 4\}$, every finite nonempty simple $(2r - 1, 2r + 1)$-biregular graph $G = (X, Y)$ (with no connectivity or bridge restriction) admits a matching edge set $M \subseteq E(G)$ saturating $Y$ and a spanning subgraph $H_1$ of $G - M$ satisfying $d_{H_1}(y) = 2$ for every $y \in Y$, $d_{H_1}(x) = 1$ for every $x \in X \setminus V(M)$, and $d_{H_1}(x) \in \{1, 2\}$ for every $x \in X \cap V(M)$. Consequently,
   $$\check{s}(G) \le 3r$$
   for every simple $(5, 7)$-biregular graph ($\check{s}(G) \le 9$) and every simple $(7, 9)$-biregular graph ($\check{s}(G) \le 12$), with no bridge or connectivity restriction.
3. **Factor lower bound for $(2r + 1)$-colorings and sharp color-budget threshold at $r = 4$:**
   - For every integer $r \ge 2$ and every finite nonempty $(2r - 1, 2r + 1)$-biregular bipartite loopless multigraph $G = (X, Y)$, let $h \in \{0, 1, \dots, r - 1\}$ be the largest integer for which the $(2r + 1)$-regular looped multigraph $G^+$ contains a spanning $2h$-regular subgraph. Then every proper $(2r + 1)$-edge-coloring of $G$ produces at least $2r + 2 - h \ge r + 3$ distinct palettes, and equality $2r + 2 - h$ forces the missing-pair support graph to be isomorphic to $h K_2 \sqcup C_{2r + 1 - 2h}$ (with multiplicity $\frac{2}{2r - 1}|Y|$ on each $K_2$ edge and $\frac{1}{2r - 1}|Y|$ on each edge of $C_{2r + 1 - 2h}$). In particular, if $h = 0$ (no collection of pairwise vertex-disjoint cycles covers $Y$), every proper $(2r + 1)$-edge-coloring of $G$ produces at least $2r + 2$ palettes, with equality forcing a cyclic interval $(2r + 1)$-coloring up to a single global permutation of colors.
   - Independently of the $(2r + 1)$-color budget restriction, $\check{s}(G) \ge 5$ for every $(3, 5)$-biregular multigraph and $\check{s}(G) \ge 6$ for every $(5, 7)$- and $(7, 9)$-biregular multigraph.
   - For $r = 4$ ($(7, 9)$), extra colors strictly beat the $9$-color universal lower bound $r + 3 = 7$: there exists a connected simple $(7, 9)$-biregular graph on $32$ vertices ($|X| = 18$, $|Y| = 14$) admitting a proper $13$-edge-coloring with $6$ distinct palettes, and hence satisfying $\check{s}(G) = 6 < 7$.

### Theorem 4 (Universal Palette-Index Gap and Half-Integral Threshold Classification for General $(a, b)$-Biregular Multigraphs)

Let $1 \le a < b$ be integers, set $k = \lceil b/a \rceil \ge 2$, and let $G = (X, Y)$ be any finite nonempty $(a, b)$-biregular bipartite loopless multigraph (with no restriction on connectivity or the number of colors).

1. **Integral ratio ($b = ka$):**
   - $\check{s}(G) \neq k + 2$.
   - $\check{s}(G) = k + 1$ if and only if $X$ partitions into $k$ subsets $X_1, \dots, X_k$ such that each induced subgraph $G[X_i \cup Y]$ is an $a$-regular bipartite multigraph; otherwise $\check{s}(G) \ge k + 3$.
   - The gap to $k + 3$ is sharp: for every odd integer $t \ge 1$, there exists a connected simple $(3t, 6t)$-biregular graph on $18t$ vertices with $\check{s}(G) = 5 = k + 3$.
2. **Non-integral ratio ($a \nmid b$):**
   - $\check{s}(G) \ge k + 2$ always.
   - If $b/a \notin \frac{1}{2}\mathbb{Z}$, then $\check{s}(G) \ge k + 3$.
   - If $b/a = k - \frac{1}{2}$ (so $a = 2s$ is even and $b = (2k - 1)s$ for an integer $s \ge 1$), then $\check{s}(G) = k + 2$ if and only if $X$ contains $k - 2$ pairwise disjoint subsets $X_1, \dots, X_{k-2}$ such that each $G[X_i \cup Y]$ is $a$-regular and the residual $(2s, 3s)$-biregular multigraph $G' = G[(X \setminus \bigcup_{i=1}^{k-2} X_i) \cup Y]$ admits at least one of the following two structures:
     - **(H1)** a subset $X_{k-1} \subseteq V(G') \cap X$ such that $G'[X_{k-1} \cup Y]$ is $a$-regular, together with a bipartition $Y = Y_1 \sqcup Y_2$ such that every $x \in (V(G') \cap X) \setminus X_{k-1}$ sends exactly $s$ edges (counting multiplicity) to $Y_1$ and $s$ edges to $Y_2$; or
     - **(H2)** a partition $V(G') \cap X = A_1 \sqcup A_2 \sqcup A_3$ and an edge-partition $E(G') = E_{12} \sqcup E_{23} \sqcup E_{13}$ such that each $E_{ij}$ has all its $X$-endpoints in $A_i \cup A_j$, every $x \in A_i$ has degree $s$ in each of the two subgraphs $E_{ij}$ ($j \neq i$), and every $y \in Y$ has degree $s$ in each of $E_{12}, E_{23}, E_{13}$.
   - For every integer $s \ge 1$ and $k \ge 2$, the complete bipartite graph $K_{2s, (2k-1)s}$ admits both structures (H1) and (H2) and satisfies $\check{s}(K_{2s, (2k-1)s}) = k + 2$.
