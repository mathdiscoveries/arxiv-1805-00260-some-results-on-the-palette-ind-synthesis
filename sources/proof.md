# Proofs of Theorems 1–4 and Corollaries 2.1–2.2

Throughout these proofs, all multigraphs are finite, undirected, and loopless unless loops are explicitly added inside an auxiliary multigraph (such as $G^+$ or $G_1^\star$), where each loop contributes $2$ to the degree of its vertex. Degrees $d_G(v)$, edge multiplicities $\mu_G(x, y)$, and cut counts $e_G(A, B)$ always count edges with multiplicity. A **matching edge set** $M \subseteq E(G)$ is a set of pairwise vertex-disjoint edges, and $V(M) \subseteq V(G)$ denotes the set of vertices covered by $M$ (the endpoints of edges in $M$). In a loopless multigraph, a **cycle** includes a $2$-cycle formed by a pair of parallel edges between two vertices.

We invoke the following classical theorems of graph theory:
- **Hall's Marriage Theorem (1935):** A bipartite multigraph $G = (X, Y)$ has a matching edge set saturating $Y$ if and only if $|N_G(S)| \ge |S|$ for every $S \subseteq Y$.
- **König's Edge-Coloring Theorem (1916):** Every finite bipartite loopless multigraph $G$ admits a proper $\Delta(G)$-edge coloring.
- **Petersen's $2$-Factor Theorem (1891):** Every finite $2d$-regular multigraph (loops allowed) decomposes into $d$ edge-disjoint spanning $2$-regular subgraphs ($2$-factors).
- **Hoffman's Circulation Theorem (1960):** A finite directed multigraph $D = (V, A)$ with integer lower and upper arc bounds $0 \le \ell(a) \le u(a)$ ($u(a) \in \mathbb{Z}_{\ge 0} \cup \{\infty\}$) admits an integral circulation $f : A \to \mathbb{Z}$ with $\ell(a) \le f(a) \le u(a)$ and flow conservation at every vertex if and only if for every subset $K \subseteq V$,
  $$\sum_{a \in \delta^-(K)} \ell(a) \le \sum_{a \in \delta^+(K)} u(a),$$
  where $\delta^-(K)$ (resp. $\delta^+(K)$) is the set of arcs entering (resp. leaving) $K$.
- **Lovász's Parity $(g, f)$-Factor Theorem (1972)** (*The factorization of graphs, II*, Acta Math. Acad. Sci. Hungar. 23 (1972), 223–246): Let $G$ be a finite loopless multigraph and let $g, f : V(G) \to \mathbb{Z}_{\ge 0}$ satisfy $g(v) \le f(v) \le d_G(v)$ and $g(v) \equiv f(v) \pmod 2$ for every $v \in V(G)$. Then $G$ contains a spanning subgraph $E$ with $g(v) \le d_E(v) \le f(v)$ and $d_E(v) \equiv f(v) \pmod 2$ for every $v \in V(G)$ if and only if for all disjoint subsets $S, T \subseteq V(G)$,
  $$\sum_{v \in S} f(v) + \sum_{v \in T} \bigl(d_G(v) - g(v)\bigr) \ge e_G(S, T) + q_G(S, T),$$
  where $q_G(S, T)$ is the number of connected components $C$ of $G - (S \cup T)$ satisfying $\sum_{v \in V(C)} f(v) + e_G(C, T) \equiv 1 \pmod 2$.

---

## Proof of Theorem 1 (Constructive MF-Subgraph and Cyclic Interval $5$-Coloring)

Let $G = (X, Y; E)$ be any finite nonempty $(3, 5)$-biregular bipartite loopless multigraph (connectivity is not assumed). Note that $3|X| = 5|Y|$, so $|X| = \frac{5}{3}|Y| > 0$. Because every $x \in X$ has degree $3$, the edge multiplicity $\mu(x, y) := \mu_G(x, y)$ between any $x \in X$ and $y \in Y$ satisfies $\mu(x, y) \in \{0, 1, 2, 3\}$.

### Step 1: Fixing triple edges and initializing an admissible matching edge set

Let $Y_{\mathrm{fix}} = \{y \in Y : \exists x \in X \text{ with } \mu(x, y) = 3\}$ and $Y' = Y \setminus Y_{\mathrm{fix}}$. Because every $x \in X$ has degree $3$ and every $y \in Y$ has degree $5 < 6$, each $y \in Y_{\mathrm{fix}}$ has a unique neighbor $x_y \in X$ with $\mu(x_y, y) = 3$, and the vertices in $X_{\mathrm{fix}} = \{x_y : y \in Y_{\mathrm{fix}}\}$ are pairwise distinct and have all $3$ of their incident edges going to $Y_{\mathrm{fix}}$ (hence no edges to $Y'$). Let $X' = X \setminus X_{\mathrm{fix}}$ and consider the induced sub-multigraph $G' = G[X' \cup Y']$.

In $G'$, every $y \in Y'$ still has degree $5$ (since no edge from $X_{\mathrm{fix}}$ reaches $Y'$), whereas vertices in $X'$ may send edges to $Y_{\mathrm{fix}}$ and therefore have degree **at most $3$** in $G'$ (possibly $0$; in particular, $Y'$ may be empty, in which case all vertices of $X'$ are isolated in $G'$). If $Y' = \emptyset$, take $M' = \emptyset$. Otherwise, for any subset $S \subseteq Y'$, counting edges between $S$ and $N_{G'}(S)$ gives
$$5|S| = e_{G'}(S, N_{G'}(S)) \le 3|N_{G'}(S)| \implies |N_{G'}(S)| \ge \frac{5}{3}|S| \ge |S|.$$
By Hall's Marriage Theorem, $G'$ has a matching edge set $M' \subseteq E(G')$ saturating $Y'$. Adding one edge between $x_y$ and $y$ for each $y \in Y_{\mathrm{fix}}$ yields a matching edge set $M_0 \subseteq E(G)$ saturating all of $Y$ that uses a triple-edge pair $(x_y, y)$ at every $y \in Y_{\mathrm{fix}}$. We call any $Y$-saturating matching edge set $M \subseteq E(G)$ containing one edge between $x_y$ and $y$ for every $y \in Y_{\mathrm{fix}}$ *admissible*.

### Step 2: Convex potential reduction from high-gain starts ($g(u) \ge 4$)

For any admissible matching edge set $M \subseteq E(G)$, let $V(M) \subseteq V(G)$ be its set of covered vertices, write $m(y) \in X \cap V(M)$ for the partner of $y \in Y$ in $M$, set $U = X \setminus V(M)$ (note $U \subseteq X'$ and $|U| = |X| - |Y| = \frac{2}{3}|Y|$), and set $d_U(y) = e_G(U, y) = \sum_{x \in U} \mu(x, y)$ for every $y \in Y$. Since $y$ is matched to $m(y) \notin U$, we have $d_U(y) \le 5 - \mu(m(y), y) \le 4$ for all $y \in Y$, and $d_U(y) \le 5 - 3 = 2$ for all $y \in Y_{\mathrm{fix}}$.

For each unfixed vertex $y \in Y'$, every incident multiplicity is $1$ or $2$, so the multiset of positive multiplicities $\{\!\{\mu(x, y) : x \in N_G(y)\}\!\}$ is one of the three partitions of $5$ into parts in $\{1, 2\}$:
$$(1, 1, 1, 1, 1), \qquad (2, 1, 1, 1), \qquad (2, 2, 1).$$
Assign a potential function $f_y : \{0, 1, 2, 3, 4\} \to \mathbb{Z}_{\ge 0}$ according to the multiplicity profile of $y \in Y'$:
- For profile $(1, 1, 1, 1, 1)$: $(f_y(0), f_y(1), f_y(2), f_y(3), f_y(4)) = (0, 0, 0, 1, 3)$.
- For profiles $(2, 1, 1, 1)$ and $(2, 2, 1)$: $(f_y(0), f_y(1), f_y(2), f_y(3), f_y(4)) = (0, 0, 1, 2, 4)$.

For all three profiles, the first differences $\Delta_y(k) = f_y(k) - f_y(k - 1)$ for $k = 1, 2, 3, 4$ are nondecreasing: $(0, 0, 1, 2)$ for $(1, 1, 1, 1, 1)$ and $(0, 1, 1, 2)$ for $(2, 1, 1, 1)$ and $(2, 2, 1)$.

#### Local Lemma 1.1 (Deletion Gain and Addition Cost Bounds)
*Fix an unfixed vertex $y \in Y'$ with neighbor set $N = N_G(y)$ and positive edge weights $w_i = \mu(i, y)$ ($i \in N$) having profile in $\{(1,1,1,1,1), (2,1,1,1), (2,2,1)\}$. For any subset $S \subseteq N$, write $w(S) = \sum_{i \in S} w_i$. Let $W \subseteq N$ be any subset with $w(W) \le 4$.*
1. *(Deletion gain): For every subset $D \subseteq W$,*
   $$\sum_{i \in D} \bigl(f_y(w(W)) - f_y(w(W \setminus \{i\}))\bigr) \ge 3 \max\bigl(0, \, w(D) - 2\bigr).$$
2. *(Addition cost): Fix any $u \in W \cup \{\varnothing\}$ and set $V = W \setminus \{u\}$ (with $V = W$ if $u = \varnothing$). Then*
   $$\sum_{\substack{j \in N \setminus W \\ w(V \cup \{j\}) \le 4}} \bigl(f_y(w(V \cup \{j\})) - f_y(w(V))\bigr) \le \begin{cases} 4 & \text{if } u = \varnothing, \\ 3 & \text{if } u \in W. \end{cases}$$

*Proof of Local Lemma 1.1.*
1. Because the first differences of $f_y$ are nondecreasing, for every $i \in D$ we have $f_y(w(W)) - f_y(w(W) - w_i) \ge f_y(w(D)) - f_y(w(D) - w_i)$. Thus it suffices to verify the inequality when $W = D$. For $w(D) \le 2$ the right-hand side is $0$ and the left-hand side is nonnegative. For $w(D) \in \{3, 4\}$, we check all possible weight multisets of $D$ directly:
   - $w(D) = 3$ (RHS $= 3$):
     - Three singles $(1, 1, 1)$: $3(f_y(3) - f_y(2)) = 3 \cdot 1 = 3$ (for both $(0,0,0,1,3)$ and $(0,0,1,2,4)$).
     - One double and one single $(2, 1)$ (so $f_y = (0,0,1,2,4)$): $(f_y(3) - f_y(1)) + (f_y(3) - f_y(2)) = (2 - 0) + (2 - 1) = 3$.
   - $w(D) = 4$ (RHS $= 6$):
     - Four singles $(1, 1, 1, 1)$: $4(f_y(4) - f_y(3)) = 4 \cdot 2 = 8 \ge 6$.
     - One double and two singles $(2, 1, 1)$ ($f_y = (0,0,1,2,4)$): $(f_y(4) - f_y(2)) + 2(f_y(4) - f_y(3)) = 3 + 2(2) = 7 \ge 6$.
     - Two doubles $(2, 2)$ ($f_y = (0,0,1,2,4)$): $2(f_y(4) - f_y(2)) = 2 \cdot 3 = 6 \ge 6$.

2. Write $d = w(W) \in \{0, 1, 2, 3, 4\}$ and $d' = w(V) = d - w_u$ (taking $w_\varnothing = 0$). Note that $N \setminus W$ has total weight $5 - d$. We evaluate $C(W, u) = \sum_{j \in N \setminus W, \, d' + w_j \le 4} (f_y(d' + w_j) - f_y(d'))$ exhaustively by profile:
   - **Profile $(1, 1, 1, 1, 1)$, $f_y = (0, 0, 0, 1, 3)$:** Every $j \in N \setminus W$ has $w_j = 1$, and there are $5 - d$ such neighbors.
     - $u = \varnothing$ ($d' = d$): if $d = 4$, no $j$ satisfies $d' + 1 \le 4$, so $C = 0$; for $d = 0, 1, 2, 3$, $C = (5 - d)(f_y(d + 1) - f_y(d)) = 0, 0, 3, 4 \le 4$.
     - $u \in W$ ($d \ge 1$, $d' = d - 1$): for $d = 1, 2, 3, 4$, $C = (5 - d)(f_y(d) - f_y(d - 1)) = 0, 0, 2, 2 \le 3$.
   - **Profile $(2, 1, 1, 1)$, $f_y = (0, 0, 1, 2, 4)$:**
     - $u = \varnothing$ ($d' = d$):
       - $d = 0$: $N \setminus W$ has weights $(2, 1, 1, 1)$; $C = (f(2)-f(0)) + 3(f(1)-f(0)) = 1 + 0 = 1 \le 4$.
       - $d = 1$: $N \setminus W$ has weights $(2, 1, 1)$; $C = (f(3)-f(1)) + 2(f(2)-f(1)) = 2 + 2 = 4 \le 4$.
       - $d = 2$: either $N \setminus W$ has $(1, 1, 1)$ giving $3(f(3)-f(2)) = 3$, or $(2, 1)$ giving $(f(4)-f(2)) + (f(3)-f(2)) = 3 + 1 = 4 \le 4$.
       - $d = 3$: either $N \setminus W$ has $(1, 1)$ giving $2(f(4)-f(3)) = 4$, or $(2)$ with $3 + 2 = 5 > 4$ excluded, giving $0 \le 4$.
       - $d = 4$: no $j$ satisfies $4 + w_j \le 4$, giving $0 \le 4$.
     - $u \in W$ ($d \ge 1$):
       - $d = 1$: $w_u = 1, d' = 0$, $N \setminus W$ has $(2, 1, 1)$; $C = (f(2)-f(0)) + 2(f(1)-f(0)) = 1 \le 3$.
       - $d = 2$: if $W = \{2\}$ then $w_u = 2, d' = 0$, $N \setminus W$ has $(1, 1, 1)$, $C = 3(f(1)-f(0)) = 0$; if $W = \{1, 1\}$ then $w_u = 1, d' = 1$, $N \setminus W$ has $(2, 1)$, $C = (f(3)-f(1)) + (f(2)-f(1)) = 2 + 1 = 3 \le 3$.
       - $d = 3$: if $W = \{2, 1\}$ and $w_u = 2$ then $d' = 1$, $N \setminus W$ has $(1, 1)$, $C = 2(f(2)-f(1)) = 2$; if $W = \{2, 1\}$ and $w_u = 1$ then $d' = 2$, $N \setminus W$ has $(1, 1)$, $C = 2(f(3)-f(2)) = 2$; if $W = \{1, 1, 1\}$ then $w_u = 1, d' = 2$, $N \setminus W$ has $(2)$, $C = f(4)-f(2) = 3 \le 3$.
       - $d = 4$: $W = \{2, 1, 1\}$ and $N \setminus W$ has $(1)$; if $w_u = 2$ then $d' = 2$, $C = f(3)-f(2) = 1$; if $w_u = 1$ then $d' = 3$, $C = f(4)-f(3) = 2 \le 3$.
   - **Profile $(2, 2, 1)$, $f_y = (0, 0, 1, 2, 4)$:**
     - $u = \varnothing$ ($d' = d$):
       - $d = 0$: $N \setminus W$ has $(2, 2, 1)$; $C = 2(f(2)-f(0)) + (f(1)-f(0)) = 2 \le 4$.
       - $d = 1$: $N \setminus W$ has $(2, 2)$; $C = 2(f(3)-f(1)) = 4 \le 4$.
       - $d = 2$: $N \setminus W$ has $(2, 1)$; $C = (f(4)-f(2)) + (f(3)-f(2)) = 3 + 1 = 4 \le 4$.
       - $d = 3$: $N \setminus W$ has $(2)$ with $3 + 2 = 5 > 4$ excluded; $C = 0 \le 4$.
       - $d = 4$: $N \setminus W$ has $(1)$ with $4 + 1 = 5 > 4$ excluded; $C = 0 \le 4$.
     - $u \in W$ ($d \ge 1$):
       - $d = 1$: $w_u = 1, d' = 0$, $N \setminus W$ has $(2, 2)$; $C = 2(f(2)-f(0)) = 2 \le 3$.
       - $d = 2$: $w_u = 2, d' = 0$, $N \setminus W$ has $(2, 1)$; $C = (f(2)-f(0)) + (f(1)-f(0)) = 1 \le 3$.
       - $d = 3$: $W = \{2, 1\}$, $N \setminus W$ has $(2)$; if $w_u = 2$ then $d' = 1$, $C = f(3)-f(1) = 2$; if $w_u = 1$ then $d' = 2$, $C = f(4)-f(2) = 3 \le 3$.
       - $d = 4$: $W = \{2, 2\}$, $w_u = 2, d' = 2$, $N \setminus W$ has $(1)$; $C = f(3)-f(2) = 1 \le 3$. $\square$

For any admissible matching edge set $M$, define the nonnegative integer potential
$$\Phi(M) = \sum_{y \in Y'} f_y(d_U(y)),$$
with the convention $\Phi(M) = 0$ if $Y' = \emptyset$, and define for each unmatched vertex $u \in U = X \setminus V(M)$ its **removal gain**
$$g(u) := \sum_{y \in N_G(u) \cap Y'} \bigl(f_y(d_U(y)) - f_y(d_U(y) - \mu(u, y))\bigr)$$
(with $g(u) = 0$ when $N_G(u) \cap Y' = \emptyset$). Since $f_y(d) \le 4$ for every $d \in \{0, 1, 2, 3, 4\}$, we have the explicit bound
$$0 \le \Phi(M) \le 4|Y'| \le 4|Y|.$$
Starting from $M_0$, repeatedly perform any single alternating-path toggle in $G' = G[X' \cup Y']$ starting from an unmatched vertex $u \in U$ with $g(u) \ge 4$ (replacing $M$ by an admissible matching $M_z$ with unmatched set $U_z = (U \setminus \{u\}) \cup \{z\}$ for some $z \in X' \cap V(M)$) that strictly reduces $\Phi$, and stop as soon as **no $\Phi$-decreasing alternating-path exchange in $G'$ starts from any vertex $u \in U$ with $g(u) \ge 4$**. Because $\Phi$ takes nonnegative integer values and decreases by at least $1$ per exchange, this process terminates after **at most $4|Y'| \le 4|Y|$ exchanges**. Note that this restricted stopping condition does not require unrestricted local optimality over all exchanges (for example, in the $5 \times 3$ multigraph with multiplicity rows $(003, 012, 120, 120, 300)$ and one-based matching partners $(5, 2, 1)$, both unmatched rows $3$ and $4$ have $g(u) = 3 < 4$, so the search stops immediately at $\Phi = 4$ even though rematching column $2$ to row $3$ lowers $\Phi$ to $2$). Claim 1.2 establishes directly that the restricted stopping condition suffices for Hoffman's circulation criterion.

#### Claim 1.2
*For any admissible matching edge set $M \subseteq E(G)$ admitting no $\Phi$-decreasing alternating-path exchange in $G'$ starting from a vertex $u \in U = X \setminus V(M)$ with $g(u) \ge 4$, and for every subset $T \subseteq U$,*
$$\sum_{y \in Y} \min\bigl(2, \, d_T(y)\bigr) \ge 2|T|,$$
*where $d_T(y) = e_G(T, y)$ counts edges with multiplicity. Equivalently, any violating subset $T \subseteq U$ forces a $\Phi$-decreasing alternating-path exchange in $G'$ starting at a vertex $u \in T$ with $g(u) \ge 4$.*

*Proof of Claim 1.2.* Suppose for contradiction that some nonempty $T \subseteq U$ satisfies $\sum_{y \in Y} \min(2, d_T(y)) < 2|T|$. Since every $x \in T \subseteq X$ has degree $3$ in $G$, we have $\sum_{y \in Y} d_T(y) = 3|T|$, and therefore
$$\sum_{y \in Y} \max\bigl(0, \, d_T(y) - 2\bigr) = 3|T| - \sum_{y \in Y} \min\bigl(2, \, d_T(y)\bigr) > |T| \ge 1.$$
Because every $y \in Y_{\mathrm{fix}}$ satisfies $d_T(y) \le d_U(y) \le 2$, the sum on the left-hand side is supported entirely on $Y'$ (in particular, $Y' \neq \emptyset$). Summing the removal gain $g(u)$ over all $u \in T$ and applying Local Lemma 1.1(1) at each $y \in Y'$ (with $W = N_G(y) \cap U$ and $D = N_G(y) \cap T$):
$$\sum_{u \in T} g(u) = \sum_{y \in Y'} \sum_{u \in N_G(y) \cap T} \bigl(f_y(d_U(y)) - f_y(d_U(y) - \mu(u, y))\bigr) \ge 3 \sum_{y \in Y'} \max\bigl(0, \, d_T(y) - 2\bigr) > 3|T|.$$
Since $g(u)$ is an integer, there exists $u \in T \subseteq U$ with $g(u) \ge 4$. In particular, $g(u) > 0$, so $u$ has at least one neighbor $y^* \in Y'$.

Orient the edges of $G' = G[X' \cup Y']$ by directing every edge of $E(G') \setminus M$ from $X'$ to $Y'$ and every edge of $M \cap E(G')$ from $Y'$ to $X'$. Let $R \subseteq Y'$ be the set of vertices in $Y'$ reachable from $u$ by a directed path in this orientation, and let $Z = \{m(y) : y \in R\} \subseteq X' \cap V(M)$. Then:
- $|Z| = |R| \ge 1$ (since $u \in U \subseteq X'$ has all incident edges non-matching, so $u \to y^*$ puts $y^* \in R$);
- for every $z \in Z$, every neighbor $y \in N_G(z) \cap Y'$ belongs to $R$ (either $z = m(y)$, in which case $y \in R$ by definition of $Z$, or the edge(s) between $z$ and $y$ lie in $E(G') \setminus M$ and are directed from $z$ to $y$);
- for every $z \in Z$, there is a simple directed alternating path $P_z$ from $u$ to $z$ in $G'$; toggling the edges of $P_z$ in $M$ yields a new admissible matching edge set $M_z$ (untouched on $X_{\mathrm{fix}} \cup Y_{\mathrm{fix}}$) whose uncovered $X$-set is $U_z = (U \setminus \{u\}) \cup \{z\}$. In particular, $d_{U_z}(y) = d_{U \setminus \{u\}}(y) + \mu(z, y) \le 4$ for every $y \in Y'$, since $y$ remains matched in $M_z$.

For each $z \in Z$, define
$$c(z) = \sum_{y \in N_G(z) \cap Y'} \bigl(f_y(d_{U \setminus \{u\}}(y) + \mu(z, y)) - f_y(d_{U \setminus \{u\}}(y))\bigr).$$
Because $U_z = (U \setminus \{u\}) \cup \{z\}$ with $z \neq u$, we have $\Phi(M_z) - \Phi(M) = c(z) - g(u)$. Summing $c(z)$ over all $z \in Z$, every contributing pair $(z, y)$ has $y \in R$, $z \in N_G(y) \setminus U$, and $d_{U \setminus \{u\}}(y) + \mu(z, y) \le 4$. Applying Local Lemma 1.1(2) at every $y \in R$ (with $y^* \in R$ having $u \in N_G(y^*) \cap U$, so its contribution is at most $3$):
$$\sum_{z \in Z} c(z) \le 3 + 4(|R| - 1) = 4|R| - 1 < 4|R| = 4|Z|.$$
Hence there exists $z \in Z$ with $c(z) \le 3 < 4 \le g(u)$, giving $\Phi(M_z) \le \Phi(M) - 1$. Thus $P_z$ is a $\Phi$-decreasing alternating-path exchange in $G'$ starting from $u \in U$ with $g(u) \ge 4$, contradicting the stopping condition on $M$. $\square$

### Step 3: Extracting the spanning subgraph $B \subseteq G - M$ via Hoffman's Circulation Theorem

Let $G_0 = G - M$. Every $y \in Y$ has $d_{G_0}(y) = 4$, every $x \in U = X \setminus V(M)$ has $d_{G_0}(x) = 3$, and every $x \in X \cap V(M)$ has $d_{G_0}(x) = 2$. Form a directed multigraph $D$ on $V(G) \cup \{s, t\}$ with lower/upper arc bounds $[\ell, u]$:
- for each $x \in U$, arc $s \to x$ with bounds $[2, 2]$;
- for each $x \in X \cap V(M)$, arc $s \to x$ with bounds $[0, 1]$;
- for each edge $e \in E(G_0)$ between $x \in X$ and $y \in Y$ (keeping parallel edges as distinct parallel arcs), arc $x \to y$ with bounds $[0, 1]$;
- for each $y \in Y$, arc $y \to t$ with bounds $[2, 2]$;
- return arc $t \to s$ with bounds $[0, \infty)$.

We verify Hoffman's cut condition $\sum_{a \in \delta^-(K)} \ell(a) \le \sum_{a \in \delta^+(K)} u(a)$ for every $K \subseteq V(D)$:
1. **$s \notin K, t \in K$:** the return arc $t \to s$ leaves $K$, so the right-hand side is $\infty$.
2. **$s \in K, t \notin K$:** every arc with positive lower bound either leaves $s \in K$ or enters $t \notin K$, so no such arc belongs to $\delta^-(K)$; hence $\sum_{a \in \delta^-(K)} \ell(a) = 0 \le \sum_{a \in \delta^+(K)} u(a)$.
3. **$s \notin K, t \notin K$:** write $A_X = K \cap X$ and $A_Y = K \cap Y$. The incoming lower bound is $2|A_X \cap U|$, and the outgoing upper bound is $2|A_Y| + e_{G_0}(A_X, Y \setminus A_Y)$. Minimizing over $A_Y \subseteq Y$ gives $\sum_{y \in Y} \min(2, e_{G_0}(A_X, y))$. Letting $T = A_X \cap U$, no edge of $M$ is incident with $T$, so $e_{G_0}(A_X, y) \ge e_{G_0}(T, y) = d_T(y)$, and Claim 1.2 gives
   $$\sum_{y \in Y} \min\bigl(2, \, e_{G_0}(A_X, y)\bigr) \ge \sum_{y \in Y} \min\bigl(2, \, d_T(y)\bigr) \ge 2|T| = 2|A_X \cap U|.$$
4. **$s \in K, t \in K$:** write $S = Y \setminus K$ and $B_X = X \setminus K$. The incoming lower bound is $2|S|$ (from $S \to t$), and the outgoing upper bound is $2|B_X \cap U| + |B_X \cap V(M)| + e_{G_0}(X \setminus B_X, S)$. Minimizing over $B_X \subseteq X$ gives
   $$\sum_{x \in U} \min\bigl(2, \, e_{G_0}(x, S)\bigr) + \sum_{x \in X \cap V(M)} \min\bigl(1, \, e_{G_0}(x, S)\bigr).$$
   For every $x \in U$ ($d_{G_0}(x) = 3$), $\min(2, e_{G_0}(x, S)) = e_{G_0}(x, S) - \mathbf{1}[e_{G_0}(x, S) = 3]$. For every $x \in X \cap V(M)$ ($d_{G_0}(x) = 2$), $\min(1, e_{G_0}(x, S)) = e_{G_0}(x, S) - \mathbf{1}[e_{G_0}(x, S) = 2]$. Thus each vertex $x \in X$ incurs a deficit of $1$ if and only if all $d_{G_0}(x) \ge 2$ of its edges in $G_0$ go to $S$. Letting $L_S$ be the number of such vertices, $2L_S \le \sum_{x \in X} e_{G_0}(x, S) = 4|S|$, so $L_S \le 2|S|$ and the outgoing upper bound is $4|S| - L_S \ge 2|S|$.

By Hoffman's Circulation Theorem, $D$ admits an integral circulation. The arcs $x \to y$ carrying flow $1$ define a spanning subgraph $B$ of $G_0 = G - M$ such that $d_B(y) = 2$ for every $y \in Y$, $d_B(x) = 2$ for every $x \in U = X \setminus V(M)$, and $d_B(x) \in \{0, 1\}$ for every $x \in X \cap V(M)$. Hence $(M, B)$ is an MF-subgraph of $G$.

### Step 4: Coordinating $A$ and $B$ into a cyclic interval $5$-coloring

Let $A = G_0 - E(B)$ (viewed as a spanning subgraph of $G$). Then $E(G) = M \sqcup E(A) \sqcup E(B)$, every $y \in Y$ has $(d_A(y), d_M(y), d_B(y)) = (2, 1, 2)$, and every $x \in X$ has $(d_A(x), d_M(x), d_B(x)) \in \{(1, 0, 2), (1, 1, 1), (2, 1, 0)\}$, where $d_M(v) := \mathbf{1}[v \in V(M)]$. Let $W_1 = \{x \in X : d_A(x) = d_M(x) = d_B(x) = 1\}$.

Both $A$ and $B$ are bipartite loopless multigraphs of maximum degree $2$, and every vertex of degree $1$ in $A$ (resp. $B$) lies in $U \cup W_1 \subseteq X$ (resp. $W_1 \subseteq X$). Consequently, every connected component of $A$ or $B$ is an isolated vertex, an even cycle (including parallel-edge $2$-cycles), or a path of even length whose two distinct endpoints both lie in $X$.

Form an auxiliary loopless multigraph $\Gamma$ on vertex set $U \cup W_1$ by adding one $A$-edge between the two endpoints of each path component of $A$ and one $B$-edge between the two endpoints of each path component of $B$. The $A$-edges form a matching covering $U \cup W_1$, and the $B$-edges form a matching covering $W_1$. Every component of $\Gamma$ is therefore an even cycle (including $2$-cycles, alternating $A$- and $B$-edges) or a path, so $\Gamma$ is bipartite and admits a proper $2$-vertex-coloring $\beta : U \cup W_1 \to \{0, 1\}$ such that $\beta(u) \neq \beta(v)$ for every path endpoint pair $\{u, v\}$ of $A$ or $B$.

Label the five colors of $\mathbb{Z}/5\mathbb{Z}$ in cyclic order as $(m, A_0, B_0, B_1, A_1) = (0, 1, 2, 3, 4)$:
- Give every edge of $M$ color $m = 0$.
- Properly $2$-edge-color every even cycle of $A$ with $\{A_0, A_1\} = \{1, 4\}$ and every even cycle of $B$ with $\{B_0, B_1\} = \{2, 3\}$.
- For each path $P$ of $A$ with endpoints $u, v \in U \cup W_1$, color the edges of $P$ alternately with $\{A_0, A_1\}$ starting with $A_{1 - \beta(u)}$ at $u$. Because $P$ has even length, the edge incident with $v$ receives $A_{\beta(u)} = A_{1 - \beta(v)}$, so $u$ misses $A_{\beta(u)}$ and $v$ misses $A_{\beta(v)}$.
- Similarly, for each path $Q$ of $B$ with endpoints $u, v \in W_1$, color the edges of $Q$ alternately with $\{B_0, B_1\}$ starting with $B_{1 - \beta(u)}$ at $u$, so $u$ misses $B_{\beta(u)}$ and $v$ misses $B_{\beta(v)}$.

This defines a proper $5$-edge-coloring $\varphi$ of $G$ whose palettes are:
- every $y \in Y$: $\{0, 1, 2, 3, 4\}$ (full cyclic interval);
- every $x \in U$: misses $\{m, A_{\beta(x)}\} \in \{\{0, 1\}, \{0, 4\}\}$ (cyclically adjacent in $\mathbb{Z}/5\mathbb{Z}$);
- every $x \in W_1$: misses $\{A_{\beta(x)}, B_{\beta(x)}\} \in \{\{1, 2\}, \{4, 3\}\}$ (cyclically adjacent in $\mathbb{Z}/5\mathbb{Z}$);
- every $x \in (X \cap V(M)) \setminus W_1$: misses $\{B_0, B_1\} = \{2, 3\}$ (cyclically adjacent in $\mathbb{Z}/5\mathbb{Z}$).

Hence $\varphi$ is a cyclic interval $5$-coloring of $G$ producing at most $1 + 5 = 6$ distinct palettes, so $\check{s}(G) \le 6$. The unrestricted lower bound $\check{s}(G) \ge 5$ (for any finite number of colors) is proved independently in Theorem 4(2) below (since $5/3 \notin \frac{1}{2}\mathbb{Z}$ and $\lceil 5/3 \rceil = 2$, giving $\check{s}(G) \ge 2 + 3 = 5$). $\square$

---

## Proof of Theorem 2

Let $G = (X, Y)$ be any finite nonempty $(3, 5)$-biregular bipartite loopless multigraph (connectivity not assumed). By Theorem 1 and the independent unrestricted lower bound $\check{s}(G) \ge 5$ (Theorem 4(2)), we have $\check{s}(G) \in \{5, 6\}$, and whenever $\check{s}(G) = 6$, the cyclic interval $5$-coloring of Theorem 1 attains $6$ palettes using $5$ colors. Thus Parts (1) and (2) follow once we establish the equivalence of (i), (ii), (iii), and (iv) in Part (2).

### Equivalence of (i)–(iv) (Unrestricted in Color Budget)

First verify the three formulations inside (iii):
- Suppose $E$ is a spanning even subgraph of $G$ with $d_E(y) = 2$ for every $y \in Y$ and $d_E(x) \in \{0, 2\}$ for every $x \in X$. Deleting isolated vertices (all lying in $X$) leaves a finite $2$-regular loopless bipartite multigraph whose vertex set contains $Y$. Each connected component is an even cycle (allowing parallel-edge $2$-cycles), so the non-isolated components form a collection of pairwise vertex-disjoint cycles covering $Y$. Conversely, the edge union of any collection of pairwise vertex-disjoint cycles (allowing parallel-edge $2$-cycles) covering $Y$ gives such a spanning subgraph $E$.
- Adding one loop at each $x \in X$ (counting each loop as $2$ toward degree) yields the $5$-regular looped multigraph $G^+$. A spanning $2$-regular subgraph of $G^+$ uses the loop at $x \in X$ if and only if it uses $0$ non-loop edges at $x$, and otherwise uses $2$ non-loop edges at $x$ (and always uses $2$ non-loop edges at every $y \in Y$). Deleting all loops therefore gives a bijection between spanning $2$-factors of $G^+$ and spanning subgraphs $E$ of $G$ with $d_E(y) = 2$ ($\forall y \in Y$) and $d_E(x) \in \{0, 2\}$ ($\forall x \in X$).

**(iii) $\Longrightarrow$ (ii) $\Longrightarrow$ (i):** Given $E$ as in (iii), $E$ is a vertex-disjoint union of even cycles (allowing parallel-edge $2$-cycles) and isolated vertices in $X$, so $E$ admits a proper $2$-edge-coloring with colors $\{1, 2\}$. In the remaining bipartite loopless multigraph $G - E$, every $y \in Y$ has degree $3$, every $x \in X$ with $d_E(x) = 0$ has degree $3$, and every $x \in X$ with $d_E(x) = 2$ has degree $1$. By König's Edge-Coloring Theorem, $G - E$ admits a proper $3$-edge-coloring with colors $\{3, 4, 5\}$. Combining the two colorings yields a proper $5$-edge-coloring of $G$ in which:
- every $y \in Y$ has palette $\{1, 2, 3, 4, 5\}$ ($1$ palette);
- every $x \in X$ with $d_E(x) = 0$ has palette $\{3, 4, 5\}$ ($1$ palette);
- every $x \in X$ with $d_E(x) = 2$ has palette $\{1, 2, c\}$ for some $c \in \{3, 4, 5\}$ (at most $3$ palettes).

Hence at most $5$ palettes occur. Since $\check{s}(G) \ge 5$ unconditionally (Theorem 4(2)), exactly $5$ palettes occur, proving (ii), and (ii) trivially implies (i).

**(i) $\Longrightarrow$ (iii) (without restricting the number of colors):** Suppose $\varphi : E(G) \to \{1, \dots, C\}$ is any proper edge coloring of $G$ (with every color in $\{1, \dots, C\}$ used at least once, and no bound on $C$) producing $p_X$ distinct palettes $\mathcal{P}_X = \{P_1, \dots, P_{p_X}\}$ on $X$ (size $3$) and $p_Y$ distinct palettes $\mathcal{P}_Y = \{R_1, \dots, R_{p_Y}\}$ on $Y$ (size $5$) with $p_X + p_Y = 5$. Since each color appears on at most $|Y|$ edges, at most $|Y|$ vertices of $X$ can share any palette, so $p_X \ge \lceil |X|/|Y| \rceil = \lceil 5/3 \rceil = 2$. Because $p_Y \ge 1$, we have $(p_X, p_Y) \in \{(4, 1), (3, 2), (2, 3)\}$.

- **Case $(p_X, p_Y) = (4, 1)$:** All vertices of $Y$ have the same $5$-element palette, so $C = 5$. Every color appears at all $|Y|$ vertices of $Y$, hence at $|Y|$ vertices of $X$, and is missing from $|X| - |Y| = \frac{2}{3}|Y| > 0$ vertices of $X$. Form the simple graph $L$ on $\{1, 2, 3, 4, 5\}$ whose $4$ edges are the distinct $2$-element complements $\{1, \dots, 5\} \setminus P_i$ ($i = 1, 2, 3, 4$), weighted by the positive multiplicities $w(e) > 0$ of each $X$-palette. Every vertex $c \in V(L)$ has weighted degree $\sum_{e \ni c} w(e) = |X| - |Y| > 0$, so $d_L(c) \ge 1$. Since $\sum_{c=1}^5 d_L(c) = 2|E(L)| = 8 < 10$, some vertex $u \in V(L)$ has $d_L(u) = 1$ with unique incident edge $e_0 = \{u, v\}$. Then $w(e_0) = |X| - |Y|$; because $\sum_{e \ni v} w(e) = |X| - |Y|$ and all edge weights are positive, $v$ has no other incident edge in $L$. Thus $\{u, v\}$ is an isolated edge of $L$: every $x \in X$ either misses both $u$ and $v$ or contains both $u$ and $v$. Letting $E$ be the spanning subgraph formed by color classes $u$ and $v$ gives $d_E(y) = 2$ for all $y \in Y$ and $d_E(x) \in \{0, 2\}$ for all $x \in X$, proving (iii).

- **Case $(p_X, p_Y) = (3, 2)$:** Let $\mathcal{P}_Y = \{R_1, R_2\}$ ($R_1 \neq R_2$, $|R_1| = |R_2| = 5$) and $\mathcal{P}_X = \{P_1, P_2, P_3\}$. Every color used appears on both sides, so $6 \le C = |R_1 \cup R_2| = |P_1 \cup P_2 \cup P_3| \le 9$, and $|R_1 \cap R_2| = 10 - C$. Let $r(c) \in \{1, 2, 3\}$ be the number of $X$-palettes containing color $c$. No color can have $r(c) = 3$, as otherwise it would appear on all $|X| = \frac{5}{3}|Y| > |Y|$ vertices of $X$. Hence $r(c) \in \{1, 2\}$ for all $c \in \{1, \dots, C\}$. Since $\sum_{c=1}^C r(c) = 9$, the number of colors with $r(c) = 2$ is $9 - C < 10 - C = |R_1 \cap R_2|$. Therefore some color $c^* \in R_1 \cap R_2$ has $r(c^*) = 1$, belonging to a unique $X$-palette $P_i$. Because $c^* \in R_1 \cap R_2$, color $c^*$ appears at all $|Y|$ vertices of $Y$, so the set $S \subseteq X$ of vertices with palette $P_i$ has cardinality $|S| = |Y|$. Consequently, every color $c \in P_i$ already appears on $|S| = |Y|$ edges incident with $S$, so every $c \in P_i$ appears at all $|Y|$ vertices of $Y$ and at no vertex of $X \setminus S$. Choosing any two distinct colors $u, v \in P_i$ and letting $E$ be the spanning subgraph formed by color classes $u$ and $v$ yields $d_E(y) = 2$ for all $y \in Y$, $d_E(x) = 2$ for all $x \in S$, and $d_E(x) = 0$ for all $x \in X \setminus S$, proving (iii).

- **Case $(p_X, p_Y) = (2, 3)$:** Let $\mathcal{P}_X = \{P_1, P_2\}$ with multiplicities $m_1, m_2 > 0$ ($m_1 + m_2 = |X| = \frac{5}{3}|Y|$ and $m_1, m_2 \le |Y|$). If $P_1 \cap P_2 \neq \emptyset$, any shared color would appear on $m_1 + m_2 = \frac{5}{3}|Y| > |Y|$ edges, impossible. Hence $P_1 \cap P_2 = \emptyset$ and $C = 6$. Each $Y$-palette has size $5$ out of $6$ colors, so each $Y$-palette misses exactly one color. If both $m_1 < |Y|$ and $m_2 < |Y|$, then every one of the $6$ colors appears on fewer than $|Y|$ vertices of $Y$ and is therefore missing from at least one $Y$-palette, forcing $p_Y = 6 \neq 3$, a contradiction. Thus $m_i = |Y|$ for some $i \in \{1, 2\}$. Letting $S \subseteq X$ be the $|Y|$ vertices with palette $P_i$ and taking $E$ to be the union of any two of the three color classes in $P_i$ again yields $d_E(y) = 2$ for all $y \in Y$, $d_E(x) = 2$ for all $x \in S$, and $d_E(x) = 0$ for all $x \in X \setminus S$, proving (iii).

**(iii) $\Longleftrightarrow$ (iv):** Define $g, f : V(G) \to 2\mathbb{Z}_{\ge 0}$ by $g(y) = f(y) = 2$ for all $y \in Y$ and $g(x) = 0$, $f(x) = 2$ for all $x \in X$. Then $0 \le g(v) \le f(v) \le d_G(v)$ and $g(v) \equiv f(v) \equiv 0 \pmod 2$ for all $v \in V(G)$. Moreover, for every $v \in V(G)$, $f(v) = 2$ and $d_G(v) - g(v) = 3$ (both $5 - 2 = 3$ on $Y$ and $3 - 0 = 3$ on $X$), and since $f(v)$ is even everywhere, a component $C$ of $G - (S \cup T)$ satisfies $\sum_{v \in V(C)} f(v) + e_G(C, T) \equiv 1 \pmod 2$ if and only if $e_G(C, T)$ is odd. Thus Lovász's Parity $(g, f)$-Factor Theorem asserts directly that (iii) holds if and only if $2|S| + 3|T| \ge e_G(S, T) + q_{\mathrm{odd}}(S, T)$ for all disjoint $S, T \subseteq V(G)$.

### Proof of Part (3): Infinite $1$-bridge-per-vertex family with $\check{s}(G) = 6$

Construct two $2$-edge-connected simple bipartite gadgets:
1. $C_0 = (X_0, Y_0)$ with $X_0 = \{0, \dots, 6\}$, $Y_0 = \{0, \dots, 3\}$, and $E(C_0) = (X_0 \times Y_0) \setminus \{(6,0), (6,1), (0,0), (1,1), (2,2), (3,2), (4,3), (5,3)\}$. Then $d_{C_0}(x) = 3$ for $x \in \{0, \dots, 5\}$, $d_{C_0}(6) = 2$, and $d_{C_0}(y) = 5$ for all $y \in Y_0$. Any two vertices of $Y_0$ share at least $5 + 5 - 7 = 3$ common neighbors in $X_0$, so deleting any edge leaves $Y_0$ connected and every $x \in X_0$ still adjacent to $Y_0$; hence $C_0$ is $2$-edge-connected.
2. $D_0 = (X_D, Y_D)$ with $X_D = \{0, \dots, 8\}$, $Y_D = \{0, \dots, 4\}$, obtained from $K_{9, 5}$ by deleting for $x = 0, \dots, 8$ the neighborhoods $\{0,1\}$, $\{2,3\}$, $\{4,0\}$, $\{1,2\}$, $\{3,4\}$, $\{0,1\}$, $\{2,3\}$, $\{4,0,1\}$, $\{2,3,4\}$, respectively. Then $d_{D_0}(x) = 3$ for $x \in \{0, \dots, 6\}$, $d_{D_0}(7) = d_{D_0}(8) = 2$, and $d_{D_0}(y) = 5$ for all $y \in Y_D$. Along the $5$-cycle $0 - 1 - 2 - 3 - 4 - 0$ in $Y_D$, consecutive pairs share at least two common neighbors in $X_D$: specifically $\{1, 4, 6, 8\}$ for $(0, 1)$, $\{2, 4\}$ for $(1, 2)$, $\{0, 2, 5, 7\}$ for $(2, 3)$, $\{0, 3, 5\}$ for $(3, 4)$, and $\{1, 3, 6\}$ for $(4, 0)$. Hence deleting any edge leaves $Y_D$ connected and every $x \in X_D$ (of degree $\ge 2$) adjacent to $Y_D$, so $D_0$ is $2$-edge-connected.

Assemble $G^{(0)}$ on $344$ vertices ($|X| = 215, |Y| = 129$) from hub sets $S_Y = \{u_1, \dots, u_4\} \subseteq Y$ and $T_Y = \{w_1, \dots, w_5\} \subseteq Y$:
- For each $(i, j) \in \{1, \dots, 4\} \times \{1, \dots, 5\}$, attach a disjoint copy $D_{i, j}$ of $D_0$ by joining its degree-$2$ vertex $7$ to $u_i$ and its degree-$2$ vertex $8$ to $w_j$.
- For each $j \in \{1, \dots, 5\}$, attach a disjoint copy $C_j$ of $C_0$ by adding a bridge $b_j$ from its degree-$2$ vertex $6$ to $w_j$.

Because each $D_{i, j}$ is internally $2$-edge-connected and links $u_i$ to $w_j$ along the $4$-edge-connected skeleton $K_{4, 5}$ on $S_Y \cup T_Y$, and each $C_j$ is internally $2$-edge-connected, the bridges of $G^{(0)}$ are precisely the $5$ pairwise vertex-disjoint edges $b_1, \dots, b_5$, so every vertex is incident with at most one bridge.

To obtain $G^{(t)}$ on $344 + 8t$ vertices for every integer $t \ge 1$, inductively take an internal edge $u v$ inside the block $C_1^{(t-1)}$ (starting with $C_1^{(0)} = C_1$) and a fresh disjoint copy of $K_{3, 5}$ with an edge $a_0 b_0$ ($a_0 \in X, b_0 \in Y$), delete $u v$ and $a_0 b_0$, and add $u b_0$ and $a_0 v$. Because both $C_1^{(t-1)}$ and $K_{3, 5}$ are $2$-edge-connected, $u v$ and $a_0 b_0$ lie on cycles in their respective blocks, so $C_1^{(t)}$ remains simple and $2$-edge-connected with the same single outgoing bridge $b_1$. Thus $G^{(t)}$ is connected, simple, $(3, 5)$-biregular, on $344 + 8t$ vertices, with the exact same $5$ pairwise vertex-disjoint bridges $b_1, \dots, b_5$.

In $G^{(t)}$, take $S = S_Y$ ($|S| = 4$) and $T = T_Y$ ($|T| = 5$). Then $e_{G^{(t)}}(S, T) = 0$, and $G^{(t)} - (S \cup T)$ has $25$ connected components (the $20$ blocks $D_{i, j}$ and the $5$ blocks $C_1^{(t)}, C_2, \dots, C_5$), each sending exactly $1$ edge (odd) to $T$. Thus $q_{\mathrm{odd}}(S, T) = 25$, giving
$$2|S| + 3|T| - e_{G^{(t)}}(S, T) - q_{\mathrm{odd}}(S, T) = 8 + 15 - 0 - 25 = -2 < 0.$$
By Part (2), $\check{s}(G^{(t)}) \neq 5$, and hence $\check{s}(G^{(t)}) = 6$ for all $t \ge 0$.

### Proof of Part (4): Separate polynomial-time algorithms for cyclic $5$-colorings and palette-optimal $5$-colorings

Let $G = (X, Y)$ be a finite nonempty $(3, 5)$-biregular bipartite loopless multigraph with $|V(G)| = n$ and $|E(G)| = \frac{15}{8} n = O(n)$.

1. **Polynomial-time cyclic interval $5$-coloring construction (Theorem 1):**
   - Identify $Y_{\mathrm{fix}}, X_{\mathrm{fix}}$ in $O(n)$ time and compute $M'$ in $G'$ via Hopcroft–Karp in $O(n^{3/2})$ time, extending to $M_0$ in $O(n)$ time.
   - Perform $\Phi$-decreasing alternating-path exchanges in $G'$ starting from unmatched vertices $u \in U$ with $g(u) \ge 4$ until no such exchange exists: as proved in Theorem 1 Step 2, $0 \le \Phi(M_0) \le 4|Y'| \le 4|Y| = O(n)$, and each improving exchange decreases $\Phi$ by at least $1$, so at most $4|Y|$ exchanges occur. Searching for an improving exchange via BFS from each $u \in U$ with $g(u) \ge 4$ takes $O(n^2)$ time per exchange, hence $O(n^3)$ time total. At termination, Claim 1.2 guarantees that Hoffman's circulation condition holds in $D$.
   - Compute the integral circulation for $B$ in $D$ ($O(n)$ vertices, $O(n)$ arcs, total demand $O(n)$) in $O(n^2)$ time, then decompose $A, B$ into paths/even cycles and $2$-color $\Gamma$ in $O(n)$ time. This constructs a cyclic interval $5$-coloring (always attaining $6$ palettes, as shown in Corollary 2.1 below) in polynomial time.

2. **Polynomial-time test for $\check{s}(G) = 5$ vs. $6$ and palette-optimal $5$-edge-coloring construction (Theorem 2):**
   - By Part (2), $\check{s}(G) = 5$ if and only if the $5$-regular looped multigraph $G^+$ has a $2$-factor. Form Tutte's standard $2$-factor gadget graph $T(G^+)$: for each $v \in V(G^+)$, create $3$ labeled internal vertices and $5$ port vertices joined by $K_{3, 5}$; each non-loop edge of $G$ joins one port of its $X$-endpoint to one port of its $Y$-endpoint, and each loop at $x \in X$ joins the remaining $2$ ports of $x$ directly. Then $T(G^+)$ is a simple graph on $8n = O(n)$ vertices and $O(n)$ edges. Restricting a perfect matching of $T(G^+)$ to the port-to-port edges (real edges and loop edges) defines a **surjection** onto the set of $2$-factors of $G^+$ in which every $2$-factor $F$ of $G^+$ has exactly $(3!)^n = 6^n$ preimages: indeed, at each of the $n$ vertices $v \in V(G^+)$, $F$ fixes the $2$ external ports matched via edges of $F$, and the remaining $3$ ports can be matched to the $3$ labeled internal vertices of $v$ in $3! = 6$ ways independently across all $n$ vertices (for example, in $K_{5, 3}^+$ with $n = 8$, a single $2$-factor consisting of a $6$-cycle and $2$ loops has $6^8 = 1{,}679{,}616$ extensions to a perfect matching of $T(K_{5, 3}^+)$). Existence and extraction suffice: $G^+$ has a $2$-factor (and hence, upon deleting matched loop edges, $G$ has a spanning even subgraph $E$ with $d_E(y) = 2$ and $d_E(x) \in \{0, 2\}$) if and only if $T(G^+)$ has a perfect matching, and any perfect matching of $T(G^+)$ yields such a subgraph $E$ in $O(n)$ time. Finding a maximum matching in $T(G^+)$ takes polynomial time ($O(n^3)$ via Edmonds' blossom algorithm, or $O(n^{3/2})$ via Micali–Vazirani).
   - **If $T(G^+)$ has a perfect matching ($\check{s}(G) = 5$):** extract $E$ in $O(n)$ time, properly $2$-edge-color the even cycles of $E$ in $O(n)$ time, and properly $3$-edge-color the bipartite multigraph $G - E$ in $O(n^2)$ time (via alternating Kempe paths) or $O(n \log n)$ time. This constructs a palette-optimal proper $5$-edge-coloring with $5$ distinct palettes (and missing-pair support $K_2 \sqcup K_3$, distinct from any cyclic interval coloring).
   - **If $T(G^+)$ has no perfect matching ($\check{s}(G) = 6$):** invoke the separate cyclic interval $5$-coloring algorithm above (Theorem 1), which constructs a palette-optimal proper $5$-edge-coloring with $6$ distinct palettes. $\square$

---

## Proof of Corollary 2.1 (Fixed $5$-Color Support Classification vs. Unrestricted Optimality)

Let $G = (X, Y)$ be any finite nonempty $(3, 5)$-biregular bipartite loopless multigraph (connectivity not assumed), so $3|X| = 5|Y|$, $3 \mid |Y|$, and $|X| - |Y| = \frac{2}{3}|Y| > 0$. Let $\varphi : E(G) \to C$ ($|C| = 5$) be any proper $5$-edge-coloring of $G$ producing $p \le 6$ distinct palettes.

Every $y \in Y$ has degree $5$ and therefore receives the full palette $C$ ($p_Y = 1$), so $p_X = p - 1 \le 5$. Every color $c \in C$ appears on exactly $|Y|$ edges of $G$, hence at $|Y|$ vertices of $X$, and is therefore missing from exactly $|X| - |Y| = \frac{2}{3}|Y| > 0$ vertices of $X$. Every $x \in X$ has degree $3$ and thus misses a $2$-element subset $e(x) = C \setminus S_G(x, \varphi) \in \binom{C}{2}$.

Let $L = (C, E_L)$ be the simple missing-pair support graph with $|V(L)| = 5$ and $|E_L| = p_X \le 5$, weighted by the positive integer multiplicities $w(e) = |\{x \in X : e(x) = e\}| \ge 1$. For every $c \in C$,
$$\sum_{e \in E_L : c \in e} w(e) = |X| - |Y| = \frac{2}{3}|Y| > 0.$$
Consequently:
- Every vertex $c \in C$ has $d_L(c) \ge 1$.
- If $d_L(c) = 1$ with unique incident edge $e_0 = \{c, c'\}$, then $w(e_0) = |X| - |Y|$; since the weighted degree at $c'$ is also $|X| - |Y|$ and all edge weights are strictly positive, $d_L(c') = 1$ as well, so $\{c, c'\}$ is an isolated $K_2$ component of $L$ with weight $w(e_0) = \frac{2}{3}|Y|$.

Let $c_2$ be the number of isolated $K_2$ components of $L$. Every remaining connected component of $L$ has minimum degree at least $2$, hence at least $3$ vertices and at least as many edges as vertices. Because $|V(L)| = 5$ is odd, we must have $c_2 \in \{0, 1\}$:
- **If $c_2 = 1$:** deleting the isolated $K_2$ component leaves $3$ vertices with minimum degree $\ge 2$; the unique simple graph on $3$ vertices with minimum degree $\ge 2$ is $K_3$. Thus $L \cong K_2 \sqcup K_3$, $|E_L| = 1 + 3 = 4$, and $p = p_X + 1 = 5$. On the $K_2$ edge $e_0$, $w(e_0) = |X| - |Y| = \frac{2}{3}|Y|$. On the three $K_3$ edges $e_1, e_2, e_3$, the three vertex equations $w(e_1) + w(e_2) = w(e_2) + w(e_3) = w(e_3) + w(e_1) = \frac{2}{3}|Y|$ have the unique solution $w(e_1) = w(e_2) = w(e_3) = \frac{1}{3}|Y|$.
- **If $c_2 = 0$:** every vertex of $L$ has $d_L(c) \ge 2$, so $2|E_L| = \sum_{c \in C} d_L(c) \ge 10$, giving $|E_L| \ge 5$. Since $|E_L| = p_X \le 5$, we must have $|E_L| = 5$, $p = p_X + 1 = 6$, and $d_L(c) = 2$ for every $c \in C$. The unique $2$-regular simple graph on $5$ vertices is $C_5$, so $L \cong C_5$. Labeling the five edges of $L$ in cyclic order as $e_0, e_1, e_2, e_3, e_4$, the five vertex equations $w(e_i) + w(e_{i+1 \bmod 5}) = \frac{2}{3}|Y|$ imply $w(e_0) = w(e_2) = w(e_4) = w(e_1) = w(e_3)$, uniquely forcing $w(e_i) = \frac{1}{3}|Y|$ for all $i \in \{0, 1, 2, 3, 4\}$. Renaming the colors of $C$ in the cyclic order of $L \cong C_5$ turns every missing pair into a cyclically consecutive pair in $\mathbb{Z}/5\mathbb{Z}$ and every palette into a cyclic interval, so $\varphi$ is (after a single global permutation of $C$) a cyclic interval $5$-coloring of $G$.

This proves Part (1) (a purely fixed-budget $5$-color support classification).

For Part (2), let $\varphi : E(G) \to \mathbb{Z}/5\mathbb{Z}$ be any cyclic interval $5$-coloring of $G$. Every $x \in X$ has a cyclic-arc palette of size $3$, so its missing pair is an edge of the $5$-cycle on $\mathbb{Z}/5\mathbb{Z}$. Thus its support graph $L$ is a subgraph of $C_5$ with $|E_L| \le 5$, so $p \le 6$. By Part (1), $L$ must be isomorphic to either $K_2 \sqcup K_3$ or $C_5$. Because $C_5$ is triangle-free, $K_2 \sqcup K_3$ is not a subgraph of $C_5$, so $L = C_5$ with every edge multiplicity equal to $\frac{1}{3}|Y| > 0$. Hence $\varphi$ produces exact palette count $6$ (and never $5$).

For Part (3), combine Part (2) with Theorem 2 (whose unrestricted lower bound $\check{s}(G) \ge 5$ and equivalence (i) $\Longleftrightarrow$ (iii) were proved independently over all finite color budgets): every cyclic interval $5$-coloring produces exact palette count $6$, so it attains the unrestricted palette index $\check{s}(G)$ if and only if $\check{s}(G) = 6$, which by Theorem 2(2) holds if and only if $G$ admits no collection of pairwise vertex-disjoint cycles (allowing parallel-edge $2$-cycles) covering $Y$. $\square$

---

## Proof of Corollary 2.2 (Bridge-Deletion Localization vs. Cyclic Interval Assembly)

First observe a basic structural property of bridges in any finite nonempty loopless multigraph $G$ with bridge set $B(G)$ and connected components $H_1, \dots, H_m$ of $G - B(G)$:
- No cycle $C$ of $G$ (including a parallel-edge $2$-cycle) contains any edge of $B(G)$, because deleting an edge $e$ of $C$ leaves the remainder of $C$ as a path connecting the endpoints of $e$. In particular, every bridge $e \in B(G)$ has multiplicity $1$ in $G$, and its two endpoints lie in **distinct** components $H_i \neq H_j$ of $G - B(G)$.
- Define the **bridge-block graph** $\mathcal{F}$ on vertex set $\{H_1, \dots, H_m\}$ with one edge $e_{\mathcal{F}}$ for each bridge $e = uv \in B(G)$ joining the unique component $H_i \ni u$ to the unique component $H_j \ni v$. Then $\mathcal{F}$ is a **simple acyclic graph (a forest)**: if $\mathcal{F}$ contained a cycle $H_{i_0} - e_1 - H_{i_1} - \dots - e_k - H_{i_0}$ ($k \ge 2$, distinct bridges $e_1, \dots, e_k$ and distinct components $H_{i_0}, \dots, H_{i_{k-1}}$), then lifting each component step through a path inside $H_{i_r}$ would yield a walk in $G - \{e_1\}$ between the two endpoints of $e_1$, contradicting $e_1 \in B(G)$.

### Proof of Part (1): Local Test A (Bridge-deleted cycle-cover localization)

Let $G = (X, Y)$ be a finite nonempty $(3, 5)$-biregular bipartite loopless multigraph. Because no cycle of $G$ (allowing parallel-edge $2$-cycles) contains a bridge and every cycle is connected, every cycle of $G$ lies entirely inside a single component $H_i$ of $G - B(G)$. Since $H_1, \dots, H_m$ are pairwise vertex-disjoint and $Y = \bigsqcup_{i=1}^m (V(H_i) \cap Y)$:
- if $\mathcal{C}$ is a collection of pairwise vertex-disjoint cycles of $G$ covering $Y$, then for every $i \in \{1, \dots, m\}$, $\mathcal{C}_i := \{C \in \mathcal{C} : C \subseteq H_i\}$ is a collection of pairwise vertex-disjoint cycles of $H_i$ covering $V(H_i) \cap Y$;
- conversely, if each $H_i$ admits a collection $\mathcal{C}_i$ of pairwise vertex-disjoint cycles covering $V(H_i) \cap Y$ (taking $\mathcal{C}_i = \emptyset$ whenever $V(H_i) \cap Y = \emptyset$), then $\mathcal{C} := \bigsqcup_{i=1}^m \mathcal{C}_i$ is a collection of pairwise vertex-disjoint cycles of $G$ covering $Y$.

By Theorem 2(2), $\check{s}(G) = 5$ if and only if every component $H_i$ passes Local Test A, and otherwise $\check{s}(G) = 6$. In particular:
- **Isolated highs:** If $H_i = \{y\}$ ($y \in Y$ incident with $5$ bridges), then $E(H_i) = \emptyset$, so $H_i$ contains no cycles and cannot cover $V(H_i) \cap Y = \{y\}$; hence $\check{s}(G) = 6$.
- **No isolated highs yet $\check{s}(G) = 6$:** In $G^{(t)}$ ($t \ge 0$) from Theorem 2(3), every vertex is incident with at most one bridge, so there are no isolated highs. Deleting its $5$ bridges $b_1, \dots, b_5$ yields $6$ nontrivial $2$-edge-connected components: $C_1^{(t)}, C_2, \dots, C_5$ and the central core $H_{\mathrm{core}}$ containing $S_Y \cup T_Y$ and all $20$ blocks $D_{i, j}$. In $H_{\mathrm{core}}$, every $w_j \in T_Y$ has $d_{H_{\mathrm{core}}}(w_j) = 4$, while $e_{H_{\mathrm{core}}}(S_Y, T_Y) = 0$ and the $20$ components $D_{i, j}$ of $H_{\mathrm{core}} - (S_Y \cup T_Y)$ each send $1$ edge (odd) to $T_Y$. For the parity-factor bounds $g(y) = f(y) = 2$ ($y \in V(H_{\mathrm{core}}) \cap Y$) and $g(x) = 0, f(x) = 2$ ($x \in V(H_{\mathrm{core}}) \cap X$), Lovász's parity condition on $H_{\mathrm{core}}$ at $(S_Y, T_Y)$ gives
  $$\sum_{v \in S_Y} f(v) + \sum_{v \in T_Y} \bigl(d_{H_{\mathrm{core}}}(v) - g(v)\bigr) = 2(4) + (4 - 2)(5) = 18 < 20 = q_{\mathrm{odd}}^{H_{\mathrm{core}}}(S_Y, T_Y),$$
  so $H_{\mathrm{core}}$ alone fails Local Test A (certifying $\check{s}(G^{(t)}) = 6$).
- **Bridged simple $(3, 5)$-biregular graph on $24$ vertices attaining $\check{s}(G) = 5$:** Take the $2$-edge-connected block $C_0 = (X_1, Y_1)$ from Theorem 2(3) ($|X_1| = 7$, $|Y_1| = 4$, with $d_{C_0}(x_6) = 2$, $d_{C_0}(x_i) = 3$ for $0 \le i \le 5$, $d_{C_0}(y) = 5$ for $y \in Y_1$) and construct a disjoint simple block $B_Y = (X_2, Y_2)$ on $X_2 = \{a_0, \dots, a_7\}$, $Y_2 = \{b_0, \dots, b_4\}$ by specifying the $3$-element neighborhoods of $a_0, \dots, a_7$ in $Y_2$ as
  $$\{b_0, b_1, b_2\},\; \{b_0, b_1, b_3\},\; \{b_0, b_2, b_3\},\; \{b_1, b_3, b_4\},\; \{b_0, b_2, b_4\},\; \{b_0, b_1, b_4\},\; \{b_1, b_2, b_3\},\; \{b_2, b_3, b_4\}.$$
  Then $d_{B_Y}(a_i) = 3$ for all $i \in \{0, \dots, 7\}$, $d_{B_Y}(b_j) = 5$ for $j \in \{0, 1, 2, 3\}$, and $d_{B_Y}(b_4) = 4$. Along the $5$-cycle $b_0 - b_1 - b_2 - b_3 - b_4 - b_0$ in $Y_2$, consecutive pairs share at least two common neighbors ($\{a_0, a_1, a_5\}$, $\{a_0, a_6\}$, $\{a_2, a_6, a_7\}$, $\{a_3, a_7\}$, $\{a_4, a_5\}$), so $B_Y$ is $2$-edge-connected. Join $x_6 \in C_0$ to $b_4 \in B_Y$ by a single edge $e^*$ to form the $24$-vertex connected simple $(3, 5)$-biregular graph $G_{24}$ with unique bridge $B(G_{24}) = \{e^*\}$. Both components of $G_{24} - \{e^*\}$ pass Local Test A: $C_0$ contains the two vertex-disjoint $4$-cycles $(y_0, x_1, y_2, x_4, y_0)$ and $(y_1, x_0, y_3, x_2, y_1)$ covering $Y_1$, and $B_Y$ contains the vertex-disjoint $4$-cycle $(b_0, a_0, b_1, a_1, b_0)$ and $6$-cycle $(b_2, a_2, b_3, a_3, b_4, a_4, b_2)$ covering $Y_2$. Hence $\check{s}(G_{24}) = 5$.

### Proof of Part (2): Local Test B (Bridge-forest cyclic interval assembly)

Let $G$ be any finite nonempty loopless multigraph and $t \ge \max(1, \Delta(G))$.
- **($\Longrightarrow$):** Given a cyclic interval $t$-coloring $\varphi : E(G) \to \mathbb{Z}/t\mathbb{Z}$, for each $i \in \{1, \dots, m\}$ define $\varphi_i : E(\widehat{H}_i) \to \mathbb{Z}/t\mathbb{Z}$ by $\varphi_i(e) = \varphi(e)$ for $e \in E(H_i)$ and $\varphi_i(p_{e, i} v) = \varphi(e)$ for each pendant stub arising from a bridge $e \in B(G)$ incident with $v \in V(H_i)$. Because every bridge has at most one endpoint in $V(H_i)$, each original vertex $v \in V(H_i)$ receives the exact same multiset of incident colors under $\varphi_i$ as under $\varphi$ (so $\varphi_i$ is proper at $v$ with cyclic-interval palette $S_G(v, \varphi)$), while each pendant vertex $p_{e, i}$ has degree $1$ (singleton cyclic-interval palette $\{\varphi(e)\}$). Thus every $\widehat{H}_i$ admits a cyclic interval $t$-coloring.
- **($\Longleftarrow$):** Conversely, suppose each $\widehat{H}_i$ admits a cyclic interval $t$-coloring $\varphi_i : E(\widehat{H}_i) \to \mathbb{Z}/t\mathbb{Z}$. For any $\delta \in \mathbb{Z}/t\mathbb{Z}$, the cyclic rotation $\sigma_\delta(c) = c + \delta \pmod t$ is a bijection on $\mathbb{Z}/t\mathbb{Z}$ mapping cyclic intervals to cyclic intervals, so $\sigma_\delta \circ \varphi_i$ is again a cyclic interval $t$-coloring of $\widehat{H}_i$. Root each connected component (tree) of the bridge-block forest $\mathcal{F}$ at an arbitrary vertex $H_r$ and traverse each tree in breadth-first order from its root:
  - at a root $H_r$, set $\psi_r := \varphi_r$;
  - at each non-root component $H_j$ attached to its already-colored parent component $H_i$ by the unique parent bridge $e = uv \in B(G)$ ($u \in V(H_i)$, $v \in V(H_j)$), set $\delta_j := \psi_i(p_{e, i} u) - \varphi_j(p_{e, j} v) \pmod t$ and define $\psi_j := \sigma_{\delta_j} \circ \varphi_j$.
  Because $\mathcal{F}$ is a forest, each non-root $H_j$ is visited once with a unique parent bridge $e$, and after traversal every bridge $e = uv \in B(G)$ satisfies $\psi_i(p_{e, i} u) = \psi_j(p_{e, j} v)$. Defining $\psi : E(G) \to \mathbb{Z}/t\mathbb{Z}$ by $\psi(e) = \psi_i(e)$ on $E(H_i)$ and $\psi(e) = \psi_i(p_{e, i} u) = \psi_j(p_{e, j} v)$ on each bridge $e \in B(G)$ reproduces the incident color multiset of $\psi_i$ at every vertex $v \in V(H_i)$, yielding a cyclic interval $t$-coloring of $G$.

When $G$ is a $(3, 5)$-biregular multigraph and $t = 5$, Theorem 1 provides a cyclic interval $5$-coloring of $G$, so by ($\Longrightarrow$) every $\widehat{H}_i$ passes Local Test B unconditionally; for isolated highs ($\widehat{H}_i \cong K_{1, 5}$) and isolated lows ($\widehat{H}_i \cong K_{1, 3}$), coloring the pendant stubs with $0, 1, 2, 3, 4$ or $0, 1, 2$ directly witnesses Local Test B.

### Proof of Part (3): Separation of the two local tests

By Parts (1)–(2), an isolated high $H_i = \{y\}$ ($y \in Y$ incident with $5$ bridges) fails Local Test A (forcing $\check{s}(G) = 6$) while its stub-augmented star $\widehat{H}_i \cong K_{1, 5}$ passes Local Test B trivially with independent cyclic rotations available across all $5$ bridge arms. On the other hand, let $\varphi : E(G) \to C$ ($|C| = 5$) be any proper $5$-edge-coloring of a $(3, 5)$-biregular multigraph $G$ producing $5$ palettes. By Corollary 2.1(1), its missing-pair support graph is $L \cong K_2 \sqcup K_3$. Let $\{c_1, c_2\}$ be the unique edge of the $K_2$ component. Every $y \in Y$ sees both $c_1$ and $c_2$, and because $\{c_1, c_2\}$ is an isolated edge of $L$, every $x \in X$ either misses both $c_1, c_2$ or sees both $c_1, c_2$. Hence the spanning subgraph $E = \varphi^{-1}(\{c_1, c_2\})$ satisfies $d_E(y) = 2$ for every $y \in Y$ and $d_E(x) \in \{0, 2\}$ for every $x \in X$. Every edge of $E$ therefore lies on an even cycle (allowing parallel-edge $2$-cycles) of $E \subseteq G$, and since no bridge lies on any cycle of $G$, no bridge $e \in B(G)$ can receive color $c_1$ or $c_2$. Thus the color-transitive rotation assembly of Local Test B (which uses the transitivity of $\mathbb{Z}/5\mathbb{Z}$ on $L \cong C_5$) cannot transfer to $5$-palette systems (whose support $K_2 \sqcup K_3$ partitions the $5$ colors into two orbits, one forbidden on every bridge). $\square$

---

## Proof of Theorem 3

### Proof of Part (1): Exact multi-layer characterization for all $(2r - 1, 2r + 1)$-biregular multigraphs

Let $r \ge 2$ and let $G = (X, Y)$ be a finite nonempty $(2r - 1, 2r + 1)$-biregular bipartite loopless multigraph.

**Necessity:** Suppose $\varphi : E(G) \to \mathbb{Z}/(2r + 1)\mathbb{Z}$ is a cyclic interval $(2r + 1)$-coloring of $G$. Relabel the colors in cyclic order as
$$0, \; c_{1, 0}, \; c_{2, 0}, \; \dots, \; c_{r, 0}, \; c_{r, 1}, \; c_{r-1, 1}, \; \dots, \; c_{2, 1}, \; c_{1, 1}.$$
Let $M \subseteq E(G)$ be the color class of color $0$, and for each $j \in \{1, \dots, r\}$ let $H_j$ be the spanning subgraph of $G$ consisting of all edges of colors $c_{j, 0}$ and $c_{j, 1}$. Because every $y \in Y$ has degree $2r + 1$, it receives all $2r + 1$ colors, so $M$ is a matching edge set saturating $Y$ and $d_{H_j}(y) = 2$ for all $y \in Y$ and all $j \in \{1, \dots, r\}$. Every $x \in X$ misses a cyclically consecutive pair of colors in the cyclic ordering above:
- $x \in W_0 := X \setminus V(M)$ misses $\{0, c_{1, 0}\}$ or $\{0, c_{1, 1}\}$, giving $d_{H_1}(x) = 1$ and $d_{H_i}(x) = 2$ for $i \ge 2$;
- for $1 \le j \le r - 1$, let $W_j$ be the set of $x \in X$ missing $\{c_{j, 0}, c_{j+1, 0}\}$ or $\{c_{j, 1}, c_{j+1, 1}\}$; then $W_j \subseteq X \cap V(M)$, $d_{H_j}(x) = d_{H_{j+1}}(x) = 1$, and $d_{H_i}(x) = 2$ for $i \notin \{j, j + 1\}$;
- let $W_r$ be the set of $x \in X$ missing $\{c_{r, 0}, c_{r, 1}\}$; then $W_r \subseteq X \cap V(M)$, $d_{H_r}(x) = 0$, and $d_{H_i}(x) = 2$ for $i < r$.

These sets partition $X \cap V(M) = W_1 \sqcup \dots \sqcup W_r$ and satisfy every condition of Part (1).

**Sufficiency:** Conversely, suppose $E(G) = M \sqcup E(H_1) \sqcup \dots \sqcup E(H_r)$ satisfies the hypotheses of Part (1). For each $j \in \{1, \dots, r\}$, $H_j$ is a bipartite loopless multigraph of maximum degree $2$ whose vertices of degree $1$ are precisely $W_{j-1} \cup W_j$ (for $1 \le j \le r - 1$) and $W_{r-1}$ (for $j = r$), all lying in $X$. Hence every connected component of $H_j$ is an isolated vertex, an even cycle (allowing parallel-edge $2$-cycles), or a path of even length whose two distinct endpoints lie in $X$. Let $M_j$ be the matching on $X$ pairing the two endpoints of each path component of $H_j$. Then:
- $M_1$ is a matching covering $W_0 \cup W_1$;
- for $2 \le j \le r - 1$, $M_j$ is a matching covering $W_{j-1} \cup W_j$;
- $M_r$ is a matching covering $W_{r-1}$.

Form the constraint loopless multigraph $\Gamma$ on vertex set $W_0 \cup W_1 \cup \dots \cup W_{r-1}$ with edge multiset $M_1 \sqcup M_2 \sqcup \dots \sqcup M_r$. Every $v \in W_0$ has degree $1$ in $\Gamma$ (its unique incident edge lies in $M_1$), and every $v \in W_j$ ($1 \le j \le r - 1$) has degree $2$ in $\Gamma$ (one incident edge in $M_j$ and one in $M_{j+1}$). Thus $\Gamma$ is a disjoint union of paths and cycles (with every cycle contained in $W_1 \cup \dots \cup W_{r-1}$).

We prove that every cycle $C$ of $\Gamma$ has even length. For $j = 1, \dots, r - 1$, let $n_j = |V(C) \cap W_j|$, and for $j = 1, \dots, r$, let $e_j = |E(C) \cap M_j|$. Because $C$ is a $2$-regular connected component of $\Gamma$ disjoint from $W_0$:
- Every edge of $E(C) \cap M_1$ has both endpoints in $V(C) \cap W_1$, and every vertex of $V(C) \cap W_1$ is incident with exactly one edge of $E(C) \cap M_1$; hence $n_1 = 2e_1 \equiv 0 \pmod 2$.
- For each $j \in \{2, \dots, r - 1\}$, every edge of $E(C) \cap M_j$ has both endpoints in $V(C) \cap (W_{j-1} \cup W_j)$, and every vertex of $V(C) \cap (W_{j-1} \cup W_j)$ is incident with exactly one edge of $E(C) \cap M_j$; hence $n_{j-1} + n_j = 2e_j \equiv 0 \pmod 2$.

By induction on $j = 1, 2, \dots, r - 1$, every $n_j$ is even, and therefore $|V(C)| = \sum_{j=1}^{r-1} n_j$ is even.

Hence $\Gamma$ is bipartite and admits a proper $2$-vertex-coloring $\beta : W_0 \cup \dots \cup W_{r-1} \to \{0, 1\}$. Using the cyclic color order $(0, c_{1,0}, \dots, c_{r,0}, c_{r,1}, \dots, c_{1,1})$:
- assign color $0$ to every edge of $M$;
- for each $j \in \{1, \dots, r\}$, properly $2$-edge-color every even cycle of $H_j$ with $\{c_{j,0}, c_{j,1}\}$, and along every path $P$ of $H_j$ between endpoints $u, v$, color the edges alternately with $\{c_{j,0}, c_{j,1}\}$ starting with $c_{j, 1 - \beta(u)}$ at $u$. Because $P$ has even length and $\beta(u) \neq \beta(v)$, $u$ misses $c_{j, \beta(u)}$ and $v$ misses $c_{j, \beta(v)}$.

Every $y \in Y$ receives all $2r + 1$ colors. Every $x \in W_0$ misses $\{0, c_{1, \beta(x)}\}$; every $x \in W_j$ ($1 \le j \le r - 1$) misses $\{c_{j, \beta(x)}, c_{j+1, \beta(x)}\}$; and every $x \in W_r$ misses $\{c_{r, 0}, c_{r, 1}\}$. Every missing pair is cyclically adjacent in $\mathbb{Z}/(2r + 1)\mathbb{Z}$, so this coloring is a cyclic interval $(2r + 1)$-coloring of $G$. $\square$

### Proof of Part (2): Unconditional first-layer existence and $\check{s}(G) \le 3r$ for simple $(5, 7)$- and $(7, 9)$-biregular graphs

Let $r \in \{3, 4\}$ and let $G = (X, Y)$ be any finite nonempty simple $(2r - 1, 2r + 1)$-biregular graph (connectivity not assumed). By Hall's Marriage Theorem (since $(2r + 1)|S| \le (2r - 1)|N_G(S)|$ for all $S \subseteq Y$), $G$ admits a matching edge set $M \subseteq E(G)$ saturating $Y$. For any such $M$, set $U = X \setminus V(M)$ and $d_U(y) = |N_G(y) \cap U| \in \{0, 1, \dots, 2r\}$.

Define convex potentials $f : \{0, 1, \dots, 2r\} \to \mathbb{Z}_{\ge 0}$ via $f(0) = 0$, $\Delta_0 := 0$, first differences $\Delta_k = f(k) - f(k - 1)$ for $1 \le k \le 2r$, and a formal top difference $\Delta_{2r + 1} := \Delta_{2r}$:
- For $r = 3$ ($(5, 7)$), set $C = 6$ and $(\Delta_0, \Delta_1, \dots, \Delta_7) = (0, 0, 0, 2, 3, 4, 4, 4)$, so $f = (0, 0, 0, 2, 5, 9, 13)$.
- For $r = 4$ ($(7, 9)$), set $C = 10$ and $(\Delta_0, \Delta_1, \dots, \Delta_9) = (0, 0, 0, 4, 5, 6, 7, 8, 8, 8)$, so $f = (0, 0, 0, 4, 9, 15, 22, 30, 38)$.

In both cases, $0 = \Delta_0 = \Delta_1 = \Delta_2 \le \Delta_3 \le \dots \le \Delta_{2r + 1}$, and direct arithmetic verifies two inequalities:
1. $d \cdot \Delta_d \ge C \max(0, d - 2)$ for all $0 \le d \le 2r$ (trivially $0 \ge 0$ for $d \in \{0, 1, 2\}$, and for $3 \le d \le 2r$):
   - $r = 3$ ($C = 6$): $3 \cdot 2 = 6$, $4 \cdot 3 = 12$, $5 \cdot 4 = 20 \ge 18$, $6 \cdot 4 = 24$;
   - $r = 4$ ($C = 10$): $3 \cdot 4 = 12 \ge 10$, $4 \cdot 5 = 20$, $5 \cdot 6 = 30$, $6 \cdot 7 = 42 \ge 40$, $7 \cdot 8 = 56 \ge 50$, $8 \cdot 8 = 64 \ge 60$.
2. $(2r + 1 - d)\Delta_{d + 1} \le (r - 1)C$ for all $0 \le d \le 2r$:
   - $r = 3$ ($(r - 1)C = 12$): values for $d = 0, \dots, 6$ are $0, 0, 10, 12, 12, 8, 4 \le 12$;
   - $r = 4$ ($(r - 1)C = 30$): values for $d = 0, \dots, 8$ are $0, 0, 28, 30, 30, 28, 24, 16, 8 \le 30$.

(Conceptually, for positive denominators $k$ and $2r + 2 - k$ on the index range $3 \le k \le 2r$, these integer weights round the rational choice $\Delta_k = C(1 - 2/k)$, which satisfies $\frac{k - 2}{k} \le \frac{r - 1}{2r + 2 - k} \iff (k - 4)(k - (r + 1)) \ge 0$ for all integers $3 \le k \le 2r$ precisely when $r \in \{2, 3, 4\}$.)

Choose a $Y$-saturating matching edge set $M \subseteq E(G)$ minimizing (or locally minimizing with respect to single alternating-path exchanges, reached in at most $f(2r)|Y|$ exchanges) the nonnegative integer potential $\Phi(M) = \sum_{y \in Y} f(d_U(y))$.

#### Claim 3.1
*For every subset $T \subseteq U = X \setminus V(M)$,*
$$\sum_{y \in Y} \max\bigl(0, \, d_T(y) - 2\bigr) \le (r - 1)|T|.$$

*Proof of Claim 3.1.* Suppose for contradiction that some nonempty $T \subseteq U$ has $\sum_{y \in Y} (d_T(y) - 2)_+ > (r - 1)|T|$. By simplicity of $G$ and monotonicity of $\Delta_k$, removing $u \in T$ from $U$ reduces $\Phi$ by $g(u) = \sum_{y \in N_G(u)} \Delta_{d_U(y)} \ge \sum_{y \in N_G(u)} \Delta_{d_T(y)}$. Summing over $u \in T$ (with $\Delta_0 = 0$, so vertices with $d_T(y) = 0$ contribute $0$ and are omitted) and applying Inequality (1):
$$\sum_{u \in T} g(u) \ge \sum_{\substack{y \in Y \\ d_T(y) \ge 1}} d_T(y)\Delta_{d_T(y)} = \sum_{y \in Y} d_T(y)\Delta_{d_T(y)} \ge C \sum_{y \in Y} \bigl(d_T(y) - 2\bigr)_+ > (r - 1)C|T|.$$
Since $g(u) \in \mathbb{Z}$, there exists $u \in T$ with $g(u) \ge (r - 1)C + 1$.

Orient edges of $E(G) \setminus M$ from $X$ to $Y$ and edges of $M$ from $Y$ to $X$. Let $R \subseteq Y$ be the vertices reachable from $u$, and $Z = \{m(y) : y \in R\} \subseteq X \cap V(M)$. Then $|Z| = |R| \ge 1$ and every neighbor of every $z \in Z$ lies in $R$. For each $z \in Z$, flipping a simple alternating path from $u$ to $z$ replaces $U$ by $U_z = (U \setminus \{u\}) \cup \{z\}$ (so $d_{U_z}(y) \le 2r$ for all $y \in Y$). Setting $\mathrm{cost}(z) = \sum_{y \in N_G(z)} \Delta_{d_{U \setminus \{u\}}(y) + 1}$, we have $\Phi(M_z) - \Phi(M) = \mathrm{cost}(z) - g(u)$ and $\Delta_{d_{U \setminus \{u\}}(y) + 1} \le \Delta_{d_U(y) + 1}$ (including when $d_U(y) = 2r$ and $y \in N_G(u) \cap N_G(z)$, where the actual term is $\Delta_{2r} = \Delta_{2r + 1}$). Summing over $z \in Z$ and applying Inequality (2) (noting each $y \in R$ has $2r + 1 - d_U(y)$ neighbors in $X \setminus U \supseteq Z$):
$$\sum_{z \in Z} \mathrm{cost}(z) \le \sum_{y \in R} (2r + 1 - d_U(y))\Delta_{d_U(y) + 1} \le (r - 1)C|R| = (r - 1)C|Z|.$$
Hence some $z \in Z$ has $\mathrm{cost}(z) \le (r - 1)C < (r - 1)C + 1 \le g(u)$, giving $\Phi(M_z) < \Phi(M)$, a contradiction. $\square$

Now extract a spanning subgraph $H_1$ of $G_0 := G - M$ with $d_{H_1}(y) = 2$ ($\forall y \in Y$), $d_{H_1}(x) = 1$ ($\forall x \in U$), and $d_{H_1}(x) \in \{1, 2\}$ ($\forall x \in X \cap V(M)$) via Hoffman's Circulation Theorem on the directed network with bounds $[1, 1]$ on $s \to U$, $[1, 2]$ on $s \to (X \cap V(M))$, $[0, 1]$ on edges of $G_0$ directed $X \to Y$, $[2, 2]$ on $Y \to t$, and $[0, \infty)$ on $t \to s$:
- Cuts with $s \notin K, t \in K$ or $s \in K, t \notin K$ hold trivially as in Theorem 1.
- Cuts with $s, t \notin K$ ($A_X = K \cap X$, minimizing over $A_Y = K \cap Y$) require $\sum_{y \in Y} \min(2, d_{G_0, A_X}(y)) \ge |A_X|$. Since every $y \in Y$ has degree $2r$ in $G_0$ and every $x \in X$ has degree at least $2r - 2$ in $G_0$:
  $$\sum_{y \in Y} \min\bigl(2, \, d_{G_0, A_X}(y)\bigr) \ge \frac{2}{2r} \sum_{y \in Y} d_{G_0, A_X}(y) \ge \frac{2(2r - 2)}{2r}|A_X| = \left(2 - \frac{2}{r}\right)|A_X| \ge |A_X|.$$
- Cuts with $s, t \in K$ ($S = Y \setminus K$, minimizing over $B_X = X \setminus K$) require
  $$\sum_{x \in U} \min\bigl(1, \, d_{G_0, S}(x)\bigr) + \sum_{x \in X \cap V(M)} \min\bigl(2, \, d_{G_0, S}(x)\bigr) \ge 2|S|.$$
  Set $T = N_{G_0}(S) \cap U \subseteq U$. Then the first sum equals $|T|$, and every edge of $G_0$ between $S$ and $U$ enters $T$, so $d_{G_0, X \cap V(M)}(y) = 2r - d_T(y)$ for every $y \in S$. Because every $x \in X \cap V(M)$ has degree $2r - 2$ in $G_0$, we have $\min(2, d_{G_0, S}(x)) \ge \frac{2}{2r - 2} d_{G_0, S}(x) = \frac{1}{r - 1} d_{G_0, S}(x)$. Summing over $X \cap V(M)$ and applying Claim 3.1:
  $$|T| + \frac{1}{r - 1} \sum_{y \in S} \bigl(2r - d_T(y)\bigr) = 2|S| + \frac{1}{r - 1} \left((r - 1)|T| - \sum_{y \in S} \bigl(d_T(y) - 2\bigr)\right) \ge 2|S| + \frac{1}{r - 1}\left((r - 1)|T| - \sum_{y \in Y} \bigl(d_T(y) - 2\bigr)_+\right) \ge 2|S|.$$

By Hoffman's Circulation Theorem, the desired spanning subgraph $H_1$ of $G - M$ exists.

Finally, we color $G$ with $2r + 1$ colors and at most $3r$ palettes. Let $W_1 = \{x \in X \cap V(M) : d_{H_1}(x) = 1\}$, $R_1 = (X \cap V(M)) \setminus W_1$, and $G_1 = G_0 - E(H_1)$. In $G_1$, the vertex degrees are $2r - 2$ on $Y \cup U$, $2r - 3$ on $W_1$, and $2r - 4$ on $R_1$. Form a $(2r - 2)$-regular multigraph $G_1^\star$ by taking two disjoint copies $G_1^{(1)}, G_1^{(2)}$ of $G_1$, joining each $x \in W_1$ in $G_1^{(1)}$ to its twin in $G_1^{(2)}$ by one dummy edge, and adding one loop at each $x \in R_1$ (in both copies). By Petersen's $2$-Factor Theorem, $G_1^\star$ decomposes into $r - 1$ edge-disjoint $2$-factors $F_1, \dots, F_{r-1}$. Restricting each $F_j$ to $G_1^{(1)} \cong G_1$ (deleting all loops and dummy edges) produces edge-disjoint spanning subgraphs $F'_1, \dots, F'_{r-1}$ of $G_1$ such that:
- every $y \in Y$ and $x \in U$ has $d_{F'_j}(v) = 2$ for all $j = 1, \dots, r - 1$;
- every $x \in R_1$ has $d_{F'_j}(x) = 0$ for the unique $j$ whose $2$-factor contained its loop, and $d_{F'_i}(x) = 2$ for all $i \neq j$;
- every $x \in W_1$ has $d_{F'_j}(x) = 1$ for the unique $j = j(x)$ whose $2$-factor contained its dummy edge, and $d_{F'_i}(x) = 2$ for all $i \neq j(x)$.

Partition $W_1 = W_{1, 1} \sqcup \dots \sqcup W_{1, r-1}$ where $W_{1, j} = \{x \in W_1 : j(x) = j\}$. Each $F'_j$ is a bipartite graph of maximum degree $2$ whose degree-$1$ vertices are precisely $W_{1, j} \subseteq X$, so its path components have even length and induce a matching $M_{F, j}$ covering $W_{1, j}$. The union $M_F = M_{F, 1} \sqcup \dots \sqcup M_{F, r-1}$ is a single matching covering $W_1$, while the path components of $H_1$ induce a matching $M_{H_1}$ covering $U \cup W_1$. Thus the multigraph $(U \cup W_1, M_{H_1} \sqcup M_F)$ is the union of two matchings and hence admits a proper $2$-vertex-coloring $\beta : U \cup W_1 \to \{0, 1\}$.

Use the $2r + 1$ colors $\{0\} \cup \{1, 2\} \cup \{c_{j, 0}, c_{j, 1} : 1 \le j \le r - 1\}$:
- color $M$ with $0$;
- $2$-edge-color the even cycles of $H_1$ with $\{1, 2\}$ and orient each $H_1$-path so each endpoint $x \in U \cup W_1$ misses color $1 + \beta(x) \in \{1, 2\}$;
- for each $j \in \{1, \dots, r - 1\}$, $2$-edge-color the even cycles of $F'_j$ with $\{c_{j, 0}, c_{j, 1}\}$ and orient each $F'_j$-path so each endpoint $x \in W_{1, j}$ misses color $c_{j, \beta(x)}$.

Counting the resulting palettes: $Y$ has $1$ palette (all $2r + 1$ colors); $U$ has at most $2$ palettes (missing $\{0, 1\}$ or $\{0, 2\}$); $R_1$ has at most $r - 1$ palettes (missing $\{c_{j, 0}, c_{j, 1}\}$); and $W_1$ has at most $2(r - 1)$ palettes (missing $\{1, c_{j, 0}\}$ or $\{2, c_{j, 1}\}$). In total, at most $1 + 2 + (r - 1) + 2(r - 1) = 3r$ distinct palettes occur, proving $\check{s}(G) \le 3r$. $\square$

### Proof of Part (3): Factor lower bound for $(2r + 1)$-colorings and sharp color-budget threshold at $r = 4$

#### (a) Fixed-budget $(2r + 1)$-color factor lower bound $p_X + p_Y \ge 2r + 2 - h \ge r + 3$

Let $r \ge 2$, let $G = (X, Y)$ be any finite nonempty $(2r - 1, 2r + 1)$-biregular bipartite loopless multigraph, and form the $(2r + 1)$-regular looped multigraph $G^+$ by adding one loop at each $x \in X$. Let $h \in \mathbb{Z}_{\ge 0}$ be the largest integer for which $G^+$ contains a spanning $2h$-regular subgraph (note $h = 0$ is realized by the empty spanning subgraph). First observe $h \le r - 1$: if $G^+$ contained a spanning $2r$-regular subgraph $F$, its complement $G^+ - E(F)$ would be a spanning $1$-regular subgraph of $G^+$; because each loop contributes $2$ to degree, no loop could belong to $G^+ - E(F)$, making $G^+ - E(F)$ a perfect matching of $G$ and contradicting $|X| = \frac{2r + 1}{2r - 1}|Y| > |Y|$.

Now let $\varphi : E(G) \to C$ ($|C| = 2r + 1$) be any proper $(2r + 1)$-edge-coloring of $G$ producing $p_X$ palettes on $X$ and $p_Y$ palettes on $Y$. Every $y \in Y$ sees all $2r + 1$ colors, so $p_Y = 1$. Every color appears on $|Y|$ edges, hence is missing from $|X| - |Y| = \frac{2}{2r - 1}|Y| > 0$ vertices of $X$ (note $(2r - 1) \mid |Y|$ since $(2r - 1)|X| = (2r + 1)|Y|$ and $\gcd(2r - 1, 2r + 1) = 1$). Form the simple missing-pair support graph $L = (C, E_L)$ with $|E_L| = p_X$ edges $C \setminus P$ ($P \in \mathcal{P}_X$), weighted by their positive integer multiplicities $w(e) > 0$. Every vertex of $L$ has weighted degree $|X| - |Y| > 0$, so $\delta(L) \ge 1$, and any vertex of degree $1$ saturates its neighbor's weighted degree and hence forms an isolated $K_2$ component of $L$ with weight $|X| - |Y| = \frac{2}{2r - 1}|Y|$.

For any union $S \subseteq C$ of connected components of $L$ having even cardinality $|S| = 2s$, form the spanning subgraph $F_S$ of $G^+$ consisting of all edges of $G$ whose color lies in $S$ together with the loop at every $x \in X$ whose missing pair lies in $S$. Because $S$ is a union of connected components of $L$, every $x \in X$ has missing pair either contained in $S$ (contributing $2s - 2$ real edges plus $1$ loop, total degree $2s$ in $F_S$) or disjoint from $S$ (contributing $2s$ real edges and $0$ loops, total degree $2s$ in $F_S$), while every $y \in Y$ sees all $2s$ colors of $S$ (degree $2s$ in $F_S$). Hence $F_S$ is a spanning $2s$-regular subgraph of $G^+$, forcing $s \le h$.

Let $t$ be the number of isolated $K_2$ components of $L$. Taking $S$ to be their union gives $t \le h$. Every remaining component $K$ of $L$ has $\delta(K) \ge 2$, hence $|E(K)| \ge |V(K)|$ (with equality if and only if $K$ is a cycle). Therefore
$$p_X = |E(L)| = t + \sum_{K} |E(K)| \ge t + \sum_{K} |V(K)| = t + (2r + 1 - 2t) = 2r + 1 - t \ge 2r + 1 - h \ge r + 2,$$
so $p_X + p_Y \ge 2r + 2 - h \ge r + 3$.

If equality $p_X + p_Y = 2r + 2 - h$ holds, then $t = h$ and every non-$K_2$ component $K$ of $L$ is a cycle. If some non-$K_2$ component were an even cycle of length $2m \ge 4$, adjoining it to the $h$ isolated $K_2$ components would produce an even-order union of components of size $2(h + m) > 2h$, contradicting $s \le h$. Likewise, if there were two odd cycles of lengths $2m_1 + 1, 2m_2 + 1 \ge 3$, adjoining both to the $h$ isolated $K_2$ components would yield an even-order union of size $2(h + m_1 + m_2 + 1) > 2h$, contradicting $s \le h$. Since $2r + 1 - 2h$ is odd, there is at least one odd cycle, hence **exactly one** odd cycle $C_{2r + 1 - 2h}$, so $L \cong h K_2 \sqcup C_{2r + 1 - 2h}$. Each $K_2$ edge has weight $|X| - |Y| = \frac{2}{2r - 1}|Y|$; along the odd cycle $C_{2r + 1 - 2h}$, consecutive edge weights sum to $|X| - |Y|$, uniquely forcing every cycle edge to have weight $\frac{|X| - |Y|}{2} = \frac{|Y|}{2r - 1}$. In particular, when $h = 0$ (no disjoint cycle cover of $Y$), $p_X + p_Y \ge 2r + 2$ with equality forcing $L \cong C_{2r + 1}$, i.e., a cyclic interval $(2r + 1)$-coloring up to a single global permutation of colors.

#### (b) Independent unrestricted lower bound $\check{s}(G) \ge 6$ for $r \in \{3, 4\}$ (i.e., $(5, 7)$ and $(7, 9)$)

For $r = 2$ ($(3, 5)$), $\check{s}(G) \ge 5$ holds without any color-budget restriction by Theorem 4(2). Now let $a \in \{5, 7\}$ and $b = a + 2 \in \{7, 9\}$ ($r \in \{3, 4\}$), and suppose for contradiction that a finite nonempty $(a, b)$-biregular bipartite loopless multigraph $G = (X, Y)$ admits a proper edge coloring (with any finite set of used colors $\{1, \dots, C\}$) having $p_X + p_Y \le 5$ distinct palettes. By Theorem 4(2) (since $b/a \notin \frac{1}{2}\mathbb{Z}$ and $\lceil b/a \rceil = 2$), $\check{s}(G) \ge 5$, so $p_X + p_Y = 5$ and $(p_X, p_Y) \in \{(4, 1), (3, 2), (2, 3)\}$. Normalize palette multiplicities by dividing by $|Y|/a > 0$ to obtain positive rationals $w_1, \dots, w_{p_X} \le a$ with $\sum_{i=1}^{p_X} w_i = b = a + 2$ and positive rationals $y_1, \dots, y_{p_Y}$ with $\sum_{j=1}^{p_Y} y_j = a$ such that every used color $c \in \{1, \dots, C\}$ has equal total weight on $X$ and on $Y$.

- **Case $(p_X, p_Y) = (4, 1)$:** All $Y$-vertices share one palette of size $b = 2r + 1$, so $C = 2r + 1$. This contradicts Part (a), which gives $p_X + p_Y \ge r + 3 \ge 6 > 5$.

- **Case $(p_X, p_Y) = (2, 3)$:** Since $w_1 + w_2 = a + 2 > a$, the two $X$-palettes $P_1, P_2$ are disjoint, so $C = 2a$ ($a$ colors of weight $w_1 \le a$ and $a$ colors of weight $w_2 \le a$).
  - *Subcase $\max(w_1, w_2) = a$:* Without loss of generality $w_1 = a$ and $w_2 = 2$. Because $y_1, y_2, y_3 > 0$ sum to $a$, every color of $P_1$ (weight $a$) must appear in all three $Y$-palettes $R_1, R_2, R_3$. Thus each $R_j$ picks $b - a = 2$ colors from the $a$-element set $P_2$, giving $\sum_{j=1}^3 |R_j \cap P_2| = 6$. For $a = 7$, $6 < 7 = |P_2|$ contradicts that every color of $P_2$ appears on $Y$. For $a = 5$, covering the $5$-element set $P_2$ with three $2$-element sets leaves total multiplicity excess $6 - 5 = 1$, so at most one element of $P_2$ is covered twice and all other elements are covered once; hence each $2$-element set $R_j \cap P_2$ contains at least one element covered only by $R_j$, forcing $y_j = w_2 = 2$ for all $j = 1, 2, 3$ and contradicting $y_1 + y_2 + y_3 = 5 \neq 6$.
  - *Subcase $w_1 < a$ and $w_2 < a$:* No color has weight $a = y_1 + y_2 + y_3$, so no color appears in all three $Y$-palettes, giving $\sum_{j=1}^3 |R_j| \le 2C = 4a$. For $a = 5$, $3(7) = 21 > 20 = 4(5)$, contradiction. For $a = 7$, $3(9) = 27 \le 28 = 4(7)$, so at least $27 - 14 = 13$ of the $14$ colors appear in two of $\{R_1, R_2, R_3\}$. Letting $k_{ij} = |(R_i \cap R_j) \setminus R_\ell|$ for $\{i, j, \ell\} = \{1, 2, 3\}$, we have $k_{12} + k_{13} + k_{23} \ge 13$ and $k_{i\ell} + k_{j\ell} \le |R_\ell| = 9$, so $k_{ij} \ge 13 - 9 = 4$ for all three pairs. Thus all three pairwise sums $y_1 + y_2, y_1 + y_3, y_2 + y_3$ occur as color weights and hence lie in $\{w_1, w_2\}$. First note that $w_1 \neq w_2$: if $w_1 = w_2$, then $w_1 + w_2 = 9$ would force $w_1 = w_2 = \frac{9}{2}$, making all three realized pairwise sums equal to $\frac{9}{2}$ and giving $2(y_1 + y_2 + y_3) = \frac{27}{2} \neq 14$, a contradiction. Because $w_1 \neq w_2$, by pigeonhole at least two of the three realized pairwise sums share the same value $w^* \in \{w_1, w_2\}$, forcing at least $4 + 4 = 8$ distinct colors of weight $w^*$, whereas only one of $P_1, P_2$ has weight $w^*$ (capacity $7$), a contradiction.

- **Case $(p_X, p_Y) = (3, 2)$:** Here $R_1 \neq R_2$ and $|R_1| = |R_2| = b = a + 2$ give $b + 1 \le C \le 2b$ and $|R_1 \cap R_2| = 2b - C = 2a + 4 - C$ common colors (each of weight $y_1 + y_2 = a$). Since $w_1 + w_2 + w_3 = a + 2 > a$, no color lies in all three $X$-palettes.
  - *Subcase $\max(w_1, w_2, w_3) = a$:* Without loss of generality $w_1 = a$. Then every color in $P_1$ has weight $a$, so it is disjoint from $P_2 \cup P_3$ and lies in $R_1 \cap R_2$. Hence $2a + 4 - C = |R_1 \cap R_2| \ge a$, giving $C \le a + 4$. Then $P_2 \subseteq \{1, \dots, C\} \setminus P_1$ gives $a = |P_2| \le C - a \le 4$, contradicting $a \in \{5, 7\}$.
  - *Subcase $w_1, w_2, w_3 < a$:* Every common color in $R_1 \cap R_2$ must lie in a pairwise intersection $P_i \cap P_j$ with $w_i + w_j = a$ (which forces the third weight to equal $2$). Since $2(w_1 + w_2 + w_3) = 2a + 4 \neq 3a$ for $a \in \{5, 7\}$, at most two unordered pairs from $\{w_1, w_2, w_3\}$ sum to $a$. We treat zero, two, and one such pair separately:
    1. **Zero pairs sum to $a$:** Then no color has weight $a$, so $R_1 \cap R_2 = \emptyset$ and $C = 2b = 2a + 4$. Let $r(c) \in \{1, 2\}$ be the number of $X$-palettes containing color $c$. Since $\sum_{c=1}^C r(c) = 3a$, the number of colors shared by two $X$-palettes ($r(c) = 2$) is exactly $3a - C = 3a - (2a + 4) = a - 4 \in \{1, 3\}$. Thus every $P_i$ contains at most $a - 4$ shared colors and therefore at least $a - (a - 4) = 4 > 0$ exclusive colors ($r(c) = 1$). Because every color lies in either $R_1$ alone (weight $y_1$) or $R_2$ alone (weight $y_2$), every $w_i$ ($i = 1, 2, 3$) must lie in $\{y_1, y_2\}$. Moreover, since $a - 4 \ge 1$, there exists a shared color in some $P_i \cap P_j$ ($i \neq j$), whose weight $w_i + w_j$ also lies in $\{y_1, y_2\}$. Because $w_i, w_j \in \{y_1, y_2\}$ are positive, we cannot have $y_1 = y_2$ (else $w_i + w_j = 2y_1 = a \notin \{y_1\}$); relabeling so $y_1 < y_2$ forces $w_i = w_j = y_1$ and $y_2 = 2y_1$. From $y_1 + y_2 = a$ we get $y_1 = a/3$ and $y_2 = 2a/3$. Thus each $w_i \in \{a/3, 2a/3\}$ is a positive integer multiple of $a/3$, forcing $a + 2 = w_1 + w_2 + w_3$ to be a multiple of $a/3$; hence $3(a + 2)/a = 3 + 6/a \in \mathbb{Z}$, impossible for $a \in \{5, 7\}$.
    2. **Two pairs sum to $a$:** Up to relabeling, $(w_1, w_2, w_3) = (a - 2, 2, 2)$. The possible weights strictly below $a$ of nonempty subsets of $\{w_1, w_2, w_3\}$ are $\{a - 2, 2, 4\}$. Because $R_1 \neq R_2$, both $y_1$ and $y_2$ ($y_1 + y_2 = a$) must occur in $\{a - 2, 2, 4\}$. For $a \in \{5, 7\}$, we have $a - 4 \in \{1, 3\} \notin \{a - 2, 2, 4\}$ (specifically, for $a = 5$ we have $a - 4 = 1 \notin \{3, 2, 4\}$, and for $a = 7$ we have $a - 4 = 3 \notin \{5, 2, 4\}$), so $4 \notin \{y_1, y_2\}$, forcing $\{y_1, y_2\} = \{a - 2, 2\}$. Relabel $R_1, R_2$ so that $y_1 = a - 2$ and $y_2 = 2$. Since $a - 2 \in \{3, 5\} \notin \{2, 4\}$, every color of weight $a$ or $a - 2$ must belong to $P_1$. Therefore every color of $R_1$ (whether in $R_1 \cap R_2$ of weight $a$ or in $R_1 \setminus R_2$ of weight $y_1 = a - 2$) belongs to $P_1$, giving $R_1 \subseteq P_1$ and contradicting $|R_1| = a + 2 > a = |P_1|$.
    3. **Exactly one pair sums to $a$:** Up to relabeling, $w_1 + w_2 = a$ with $w_1 \ge w_2 > 0$, $w_2 \neq 2$ (hence $w_1 \neq a - 2$), and $w_3 = 2$. Note $w_1 \ge a/2 \ge 5/2 > 2$. The five possible weights of nonempty proper subsets of $\{w_1, w_2, w_3\}$ other than $w_1 + w_2 = a$ are the expressions $M = \{w_1, \, w_2, \, 2, \, w_1 + 2, \, w_2 + 2\}$. Both $y_1$ and $y_2$ must occur in $M$ (with values strictly less than $a$) and satisfy $y_1 + y_2 = a$. We check all $\binom{5 + 1}{2} = 15$ unordered pairs (including equal pairs, over all positive rationals — without assuming integrality):
       - *Pairs impossible by inequalities or $a \in \{5, 7\}$:*
         - $2 \cdot 2 = 4 \neq a$;
         - $2(w_1 + 2) \ge a + 4 > a$;
         - $w_1 + 2 = a \implies w_2 = 2$, excluded;
         - $w_2 + 2 = a \implies w_2 = a - 2 > a/2$, contradicting $w_2 \le a/2$ for $a \in \{5, 7\}$;
         - $w_1 + (w_1 + 2) \ge a + 2 > a$;
         - $w_1 + (w_2 + 2) = a + 2 > a$ and $w_2 + (w_1 + 2) = a + 2 > a$;
         - $2 + (w_1 + 2) = a \implies w_1 = a - 4 < a/2$ for $a \in \{5, 7\}$, contradicting $w_1 \ge a/2$;
         - $(w_1 + 2) + (w_2 + 2) = a + 4 > a$.
       - *Remaining six pairs (grouping duplicates):*
         - **$2w_1 = a$ or $2w_2 = a$** (so $w_1 = w_2 = a/2$ and $y_1 = y_2 = a/2$): the possible color weights in $P_3$ are $w_3 = 2$ and $w_i + w_3 = a/2 + 2$, neither of which lies in $\{a/2, a\}$ for $a \in \{5, 7\}$; hence $P_3 = \emptyset$, contradiction.
         - **$2(w_2 + 2) = a$** (so $w_2 = a/2 - 2 > 0$, $w_1 = a/2 + 2$, $w_3 = 2$, and $y_1 = y_2 = a/2$): the possible weights of colors in $P_1$ are $w_1 = a/2 + 2$, $w_1 + w_2 = a$, and $w_1 + w_3 = a/2 + 4$. Because $a \in \{5, 7\}$, we have $a/2 < w_1 < a$ and $w_1 + w_3 > a$, so neither $w_1$ nor $w_1 + w_3$ lies in $\{y_1, y_2, a\} = \{a/2, a\}$. Hence every color of $P_1$ must be a common color of weight $w_1 + w_2 = a$, forcing $P_1 \subseteq P_2$ and thus $P_1 = P_2$, contradicting distinctness.
         - **$w_1 + w_2 = a$ or $w_2 + (w_2 + 2) = a$** (the latter gives $w_2 + 2 = a - w_2 = w_1$, so both yield $\{y_1, y_2\} = \{w_1, w_2\}$): if $w_1 = w_2 = a/2$, this is already ruled out above. If $w_1 > w_2$, then $w_1 > a/2 > 2$, $w_2 \neq 2$, and $w_1 + 2 > w_1$ with $w_1 + 2 \neq a$ (since $w_2 \neq 2$). Thus neither $w_3 = 2$ nor $w_1 + w_3 = w_1 + 2$ belongs to $\{w_1, w_2, a\}$. Consequently every color of $P_3$ must have weight $w_2 + w_3 = w_2 + 2$ (possible only if $w_2 + 2 = w_1$), forcing $P_3 \subseteq P_2$ and hence $P_3 = P_2$, contradicting distinctness.
         - **$2 + (w_2 + 2) = a$** (so $w_2 = a - 4$, $w_1 = 4$, $w_3 = 2$, and $\{y_1, y_2\} = \{2, a - 2\}$): for both $a = 5$ (where $\{2, a - 2, a\} = \{2, 3, 5\}$) and $a = 7$ (where $\{2, a - 2, a\} = \{2, 5, 7\}$), neither $w_1 = 4$ nor $w_1 + w_3 = 6$ lies in $\{2, a - 2, a\}$. Hence every color of $P_1$ must have weight $w_1 + w_2 = a$, forcing $P_1 \subseteq P_2$ and thus $P_1 = P_2$, contradicting distinctness.

This completes the proof that $\check{s}(G) \ge 6$ for every $(5, 7)$- and $(7, 9)$-biregular multigraph without any color-budget restriction.

#### (c) Explicit $32$-vertex connected simple $(7, 9)$-biregular graph with $\check{s}(G) = 6$

Take $X = A_0 \sqcup A_1 \sqcup A_2 \sqcup A_3$ ($|X| = 18$) and $Y = B_0 \sqcup B_1$ ($|Y| = 14$), with
$$A_0 = \{0, \dots, 5\}, \quad A_1 = \{6, 7\}, \quad A_2 = \{8, 9\}, \quad A_3 = \{10, \dots, 17\}, \quad B_0 = \{0, \dots, 9\}, \quad B_1 = \{10, \dots, 13\}.$$
Define $13$ pairwise edge-disjoint matchings $M_0, M_1, \dots, M_{12}$ (forming the $13$ color classes of a simple graph $G$ on $X \sqcup Y$):
- **Colors $0, 1, 2, 3$** (matchings of size $4$ between $A_1 \cup A_2 = \{6, 7, 8, 9\}$ and $B_1 = \{10, 11, 12, 13\}$):
  $$M_c = \bigl\{(6 + i, \; 10 + ((i + c) \bmod 4)) : 0 \le i \le 3\bigr\} \qquad (c = 0, 1, 2, 3).$$
- **Colors $4, 5$** (matchings of size $10$ between $A_0 \cup A_1 \cup A_2 = \{0, \dots, 9\}$ and $B_0 = \{0, \dots, 9\}$):
  $$M_4 = \bigl\{(i, i) : 0 \le i \le 9\bigr\}, \qquad M_5 = \bigl\{(i, (i + 1) \bmod 10) : 0 \le i \le 9\bigr\}.$$
- **Colors $6, 7, 8, 9, 10$** (matchings of size $14$ between $A_0 \cup A_3$ and $B_0 \cup B_1$): index $A_0 \cup A_3$ in order as $u_0, \dots, u_{13} = (0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17)$ and set
  $$M_{6 + s} = \bigl\{(u_i, (i + s + 2) \bmod 14) : 0 \le i \le 13\bigr\} \qquad (s = 0, 1, 2, 3, 4).$$
- **Color $11$** (matching of size $10$ between $A_1 \cup A_3$ and $B_0$):
  $$M_{11} = \bigl\{(6, 8), \, (7, 9)\bigr\} \cup \bigl\{(10 + t, \, t) : 0 \le t \le 7\bigr\}.$$
- **Color $12$** (matching of size $10$ between $A_2 \cup A_3$ and $B_0$):
  $$M_{12} = \bigl\{(8, 7), \, (9, 8), \, (10, 1), \, (11, 2), \, (12, 3), \, (13, 4), \, (14, 5), \, (15, 6), \, (16, 9), \, (17, 0)\bigr\}.$$

Direct inspection verifies that each $M_c$ is a matching and that $M_0, \dots, M_{12}$ are pairwise edge-disjoint:
- The $B_0$-endpoints of $M_{11}$ are $\{8, 9, 0, 1, 2, 3, 4, 5, 6, 7\} = B_0$, and the $B_0$-endpoints of $M_{12}$ are $\{7, 8, 1, 2, 3, 4, 5, 6, 9, 0\} = B_0$, so both are bijective matchings of size $10$.
- Between $A_1 \cup A_2$ and $B_1$, only $M_0, \dots, M_3$ appear, partitioning $K_{4, 4}$ by cyclic shift $c \in \{0, 1, 2, 3\}$.
- Between $A_0$ ($u_i = i \in \{0, \dots, 5\}$) and $B_0 \cup B_1$: $M_4$ uses $y = i$, $M_5$ uses $y = i + 1$, and $M_{6+s}$ ($0 \le s \le 4$) uses $y = i + s + 2 \in \{i + 2, \dots, i + 6\} \subseteq \{2, \dots, 11\}$, all $7$ distinct.
- Between $A_1 = \{6, 7\}$ and $B_0$: $x = 6$ meets $6, 7, 8$ ($M_4, M_5, M_{11}$) and $x = 7$ meets $7, 8, 9$ ($M_4, M_5, M_{11}$), pairwise distinct.
- Between $A_2 = \{8, 9\}$ and $B_0$: $x = 8$ meets $8, 9, 7$ ($M_4, M_5, M_{12}$) and $x = 9$ meets $9, 0, 8$ ($M_4, M_5, M_{12}$), pairwise distinct.
- Between $A_3 = \{10 + t : 0 \le t \le 7\}$ and $B_0 \cup B_1$, $M_{6..10}(10 + t) = \{(t + 8) \bmod 14, \dots, (t + 12) \bmod 14\}$, compared against $M_{11}(10 + t)$ and $M_{12}(10 + t)$:
  - $t = 0$: $\{8, 9, 10, 11, 12\}$ vs $M_{11}: 0$, $M_{12}: 1$;
  - $t = 1$: $\{9, 10, 11, 12, 13\}$ vs $M_{11}: 1$, $M_{12}: 2$;
  - $t = 2$: $\{10, 11, 12, 13, 0\}$ vs $M_{11}: 2$, $M_{12}: 3$;
  - $t = 3$: $\{11, 12, 13, 0, 1\}$ vs $M_{11}: 3$, $M_{12}: 4$;
  - $t = 4$: $\{12, 13, 0, 1, 2\}$ vs $M_{11}: 4$, $M_{12}: 5$;
  - $t = 5$: $\{13, 0, 1, 2, 3\}$ vs $M_{11}: 5$, $M_{12}: 6$;
  - $t = 6$: $\{0, 1, 2, 3, 4\}$ vs $M_{11}: 6$, $M_{12}: 9$;
  - $t = 7$: $\{1, 2, 3, 4, 5\}$ vs $M_{11}: 7$, $M_{12}: 0$.

Every $x \in X$ has $7$ distinct neighbors in $Y$ and every $y \in Y$ has $9$ distinct neighbors in $X$, so $G$ is simple and $(7, 9)$-biregular. Furthermore, $G$ is connected: $M_4 \cup M_5$ forms a $20$-cycle spanning $(A_0 \cup A_1 \cup A_2) \cup B_0$; $M_0$ connects $A_1 \cup A_2$ to all of $B_1$; and $M_{11}$ connects all of $A_3$ to $B_0$.

The palettes of all $32$ vertices under this proper $13$-edge-coloring are:
- $x \in A_0$: $\{4, 5, 6, 7, 8, 9, 10\}$;
- $x \in A_1$: $\{0, 1, 2, 3, 4, 5, 11\}$;
- $x \in A_2$: $\{0, 1, 2, 3, 4, 5, 12\}$;
- $x \in A_3$: $\{6, 7, 8, 9, 10, 11, 12\}$;
- $y \in B_0$: $\{4, 5, 6, 7, 8, 9, 10, 11, 12\}$;
- $y \in B_1$: $\{0, 1, 2, 3, 6, 7, 8, 9, 10\}$.

Thus exactly $6$ distinct palettes occur, giving $\check{s}(G) \le 6$. Together with Part (b), $\check{s}(G) = 6 < 7$. $\square$

---

## Proof of Theorem 4

Let $1 \le a < b$ be integers, $k = \lceil b/a \rceil \ge 2$, and let $G = (X, Y)$ be any finite nonempty $(a, b)$-biregular bipartite loopless multigraph (connectivity not assumed). Set $n = |Y| > 0$, so $|X| = \frac{b}{a} n$. Let $\varphi$ be any proper edge coloring of $G$ (using any finite set of colors, each appearing at least once) with $p_X$ distinct palettes $\mathcal{P}_X = \{P_1, \dots, P_{p_X}\}$ on $X$ (size $a$) and $p_Y$ distinct palettes $\mathcal{P}_Y = \{R_1, \dots, R_{p_Y}\}$ on $Y$ (size $b$). Since $a < b$, $\mathcal{P}_X \cap \mathcal{P}_Y = \emptyset$ and the total number of palettes is $p_X + p_Y$.

Let $m_i > 0$ be the number of vertices in $X$ with palette $P_i$ ($i = 1, \dots, p_X$). Because each color in $P_i$ appears on at most $n = |Y|$ edges, we have $m_i \le n$ for every $i$, and hence $p_X \ge \lceil |X|/n \rceil = \lceil b/a \rceil = k$. Define the **deficit** $\delta_i := n - m_i \ge 0$ for each $i = 1, \dots, p_X$; call class $i$ **full** if $\delta_i = 0$ ($m_i = n$) and **deficient** if $\delta_i > 0$ ($m_i < n$). Then
$$\sum_{i=1}^{p_X} \delta_i = p_X n - \sum_{i=1}^{p_X} m_i = \left(p_X - \frac{b}{a}\right) n.$$
We use one key inequality repeatedly (**Deficit Sharing Principle**): if a color $c$ belongs to $r \ge 1$ distinct $X$-palettes $P_{i_1}, \dots, P_{i_r}$, then its total number of edges is $\sum_{t=1}^r m_{i_t} \le n$, which rearranges to
$$\sum_{t=1}^r \delta_{i_t} \ge (r - 1)n.$$
In particular:
- a full class ($\delta_i = 0$) shares no color with any other $X$-palette class, and each of its $a$ colors appears at all $n$ vertices of $Y$ (so the set $X_i \subseteq X$ of $n$ vertices with palette $P_i$ induces an $a$-regular bipartite multigraph $G[X_i \cup Y]$);
- any two classes sharing a color satisfy $\delta_i + \delta_j \ge n$;
- any three classes sharing a color satisfy $\delta_i + \delta_j + \delta_\ell \ge 2n$.

### Proof of Part (1): Integral ratio $b = ka$ ($k \ge 2$)

Here $b/a = k$, so $p_X \ge k$.

- **Case $p_X + p_Y = k + 1$:** Forces $(p_X, p_Y) = (k, 1)$. Then $\sum_{i=1}^k \delta_i = (k - k)n = 0$, so all $k$ classes are full, and the corresponding partition $X = X_1 \sqcup \dots \sqcup X_k$ makes each $G[X_i \cup Y]$ an $a$-regular bipartite multigraph. Conversely, given such a partition $X = X_1 \sqcup \dots \sqcup X_k$, König's Edge-Coloring Theorem $a$-edge-colors each $G[X_i \cup Y]$ with pairwise disjoint $a$-element color sets ($ka = b$ colors total), yielding $k$ palettes on $X$ and $1$ palette on $Y$, so $\check{s}(G) = k + 1$.
- **Case $p_X + p_Y = k + 2$:** Either $(p_X, p_Y) = (k, 2)$ or $(p_X, p_Y) = (k + 1, 1)$.
  - If $(p_X, p_Y) = (k, 2)$, then $\sum_{i=1}^k \delta_i = 0$, so all $k$ classes are full and pairwise disjoint. Thus only $ka = b$ colors appear in total, forcing every $y \in Y$ to have the same full palette and contradicting $p_Y = 2$.
  - If $(p_X, p_Y) = (k + 1, 1)$, then $\sum_{i=1}^{k+1} \delta_i = n$, and $p_Y = 1$ forces every used color to appear at all $n$ vertices of $Y$ (exact frequency $n$ on $X$). Thus no deficient class can contain an exclusive color. Since $\sum \delta_i = n < 2n$, no color belongs to $3$ or more classes, so every color in any deficient class is shared by exactly two deficient classes $P_i, P_j$ with $\delta_i + \delta_j = n$. Because $\sum \delta_\ell = n$ and every deficient class has $\delta_\ell > 0$, there can be only two deficient classes, say $P_1, P_2$; then every color of $P_1$ also belongs to $P_2$, forcing $P_1 = P_2$ (since $|P_1| = |P_2| = a$), a contradiction.

Hence $\check{s}(G) \neq k + 2$, and whenever no $a$-regular $k$-partition of $X$ exists, $\check{s}(G) \ge k + 3$.

- **Sharpness for $(3t, 6t)$ ($t \ge 1$ odd, $k = 2$):** First construct the $18$-vertex connected simple $(3, 6)$-biregular graph $G_1 = (X^{(1)}, Y^{(1)})$ with $Y^{(1)} = \{0, 1, 2, 3, 4, 5\}$ and $12$ vertices $x_0, \dots, x_{11} \in X^{(1)}$ having neighborhoods:
  $$\{0,1,3\},\; \{0,1,4\},\; \{0,1,5\},\; \{0,2,3\},\; \{0,2,4\},\; \{0,2,5\},\; \{1,2,3\},\; \{1,2,4\},\; \{1,2,5\},\; \{3,4,5\},\; \{3,4,5\},\; \{3,4,5\}.$$
  Every $x_i$ has degree $3$ and every $y \in Y^{(1)}$ has degree $6$. Assign colors in $\{0, 1, 2, 3, 4, 5\}$ to the three edges of each $x_i$ (in increasing order of neighbor in $Y^{(1)}$):
  - $x_0$: $(0, 5, 2)$ on $(0, 1, 3)$ [palette $\{0, 2, 5\}$];
  - $x_1$: $(1, 4, 5)$ on $(0, 1, 4)$ [palette $\{1, 4, 5\}$];
  - $x_2$: $(2, 3, 4)$ on $(0, 1, 5)$ [palette $\{2, 3, 4\}$];
  - $x_3$: $(3, 1, 0)$ on $(0, 2, 3)$ [palette $\{0, 1, 3\}$];
  - $x_4$: $(4, 2, 3)$ on $(0, 2, 4)$ [palette $\{2, 3, 4\}$];
  - $x_5$: $(5, 4, 1)$ on $(0, 2, 5)$ [palette $\{1, 4, 5\}$];
  - $x_6$: $(1, 0, 3)$ on $(1, 2, 3)$ [palette $\{0, 1, 3\}$];
  - $x_7$: $(2, 3, 4)$ on $(1, 2, 4)$ [palette $\{2, 3, 4\}$];
  - $x_8$: $(0, 5, 2)$ on $(1, 2, 5)$ [palette $\{0, 2, 5\}$];
  - $x_9$: $(4, 1, 5)$ on $(3, 4, 5)$ [palette $\{1, 4, 5\}$];
  - $x_{10}$: $(1, 0, 3)$ on $(3, 4, 5)$ [palette $\{0, 1, 3\}$];
  - $x_{11}$: $(5, 2, 0)$ on $(3, 4, 5)$ [palette $\{0, 2, 5\}$].

  Direct inspection confirms properness at every $y \in Y^{(1)}$ (each sees all six colors $\{0, 1, 2, 3, 4, 5\}$: $y = 0$ sees $0, 1, 2, 3, 4, 5$; $y = 1$ sees $5, 4, 3, 1, 2, 0$; $y = 2$ sees $1, 2, 4, 0, 3, 5$; $y = 3$ sees $2, 0, 3, 4, 1, 5$; $y = 4$ sees $5, 3, 4, 1, 0, 2$; $y = 5$ sees $4, 1, 2, 5, 3, 0$), with $4$ palettes on $X^{(1)}$ ($\{0,1,3\}, \{0,2,5\}, \{1,4,5\}, \{2,3,4\}$) and $1$ palette on $Y^{(1)}$ ($5$ palettes total).

  For any odd integer $t \ge 1$, blow up $G_1$ into a connected simple $(3t, 6t)$-biregular graph $G_t$ on $18t$ vertices by replacing each vertex $v$ with $t$ twins $v^{(0)}, \dots, v^{(t-1)}$ and each edge $uv$ of color $c$ by a complete bipartite block $K_{t, t}$ whose edge $u^{(p)} v^{(q)}$ receives color $ct + ((p + q) \bmod t)$. Every $y^{(q)}$ receives all $6t$ colors ($1$ palette) and every $x^{(p)}$ receives the $t$-block expansion of $x$'s palette in $G_1$ ($4$ palettes), so $\check{s}(G_t) \le 5$. On the other hand, let $Y_1 = \{0, 1, 2\} \times \{0, \dots, t - 1\}$ ($|Y_1| = 3t$). Every vertex $x^{(p)}$ sends either $0$ or $2t$ edges into $Y_1$, always an even number. Hence for any subset $X_1 \subseteq X(G_t)$, $e_{G_t}(X_1, Y_1)$ is even, whereas a $3t$-regular subgraph $G_t[X_1 \cup Y(G_t)]$ requires $e_{G_t}(X_1, Y_1) = 3t|Y_1| = 9t^2$, which is odd since $t$ is odd. Thus $G_t$ admits no $3t$-regular $2$-partition of $X$, and by Part (1), $\check{s}(G_t) \ge 5$, so $\check{s}(G_t) = 5 = k + 3$.

### Proof of Part (2): Non-integral ratio $a \nmid b$ ($k = \lceil b/a \rceil \ge 2$)

Write $b/a = k - \theta$ with $\theta \in (0, 1)$.

- **Ruling out $p_X + p_Y = k + 1$:** This forces $(p_X, p_Y) = (k, 1)$ and $\sum_{i=1}^k \delta_i = \theta n < n$. By the Deficit Sharing Principle, no two $X$-classes can share a color, so every color belongs to a unique $X$-palette. Since $p_Y = 1$, every color has frequency $n$, forcing $m_i = n$ ($\delta_i = 0$) for all $i$, contradicting $\sum \delta_i = \theta n > 0$. Hence $\check{s}(G) \ge k + 2$.

- **Analyzing equality $p_X + p_Y = k + 2$:** Either $(p_X, p_Y) = (k, 2)$ or $(p_X, p_Y) = (k + 1, 1)$.
  - **Subcase $(p_X, p_Y) = (k, 2)$:** Again $\sum_{i=1}^k \delta_i = \theta n < n$, so no two $X$-palettes share a color; every color belongs to a unique $P_i$ and has frequency $m_i$. Let $\mathcal{P}_Y = \{R_1, R_2\}$ with multiplicities $y_1, y_2 > 0$ ($y_1 + y_2 = n$). Since $R_1 \neq R_2$ and $|R_1| = |R_2| = b$, there exist colors $c_1 \in R_1 \setminus R_2$ (frequency $y_1$) and $c_2 \in R_2 \setminus R_1$ (frequency $y_2$), belonging to unique $X$-palettes $P_{i_1}$ and $P_{i_2}$ (so $m_{i_1} = y_1$ and $m_{i_2} = y_2$). If $i_1 \neq i_2$, then $\delta_{i_1} + \delta_{i_2} = (n - y_1) + (n - y_2) = n > \theta n$, impossible. Hence $i_1 = i_2$ (say $i_1 = i_2 = k$), giving $y_1 = y_2 = m_k = n/2$ and $\delta_k = n/2$. Any other deficient class $P_i$ ($i \neq k$) would have its colors of frequency $m_i \in \{y_1, y_2, n\}$ with $m_i < n$, hence $m_i = n/2$ and $\delta_i = n/2$, giving $\delta_i + \delta_k = n > \theta n$, impossible. Thus $P_1, \dots, P_{k-1}$ are full ($\delta_i = 0$) and only $P_k$ is deficient ($\delta_k = n/2$). Therefore $\theta n = n/2$, so $\theta = \frac{1}{2}$ (hence $b/a = k - \frac{1}{2}$, so $a = 2s$ is even and $b = (2k - 1)s$). The $k - 1$ full classes give edge-disjoint $a$-regular subgraphs $G[X_i \cup Y]$ ($i = 1, \dots, k - 1$) sharing $Y$, with pairwise disjoint $X_1, \dots, X_{k-1} \subseteq X$; every color in $P_k$ has frequency $n/2 < n$, so $P_k$ is disjoint from $R_1 \cap R_2 = \bigcup_{i=1}^{k-1} P_i$ (size $(k - 1)a$), leaving $|P_k \cap (R_1 \setminus R_2)| = |P_k \cap (R_2 \setminus R_1)| = b - (k - 1)a = s$. Letting $Y_1, Y_2$ be the $Y$-palette classes of $R_1, R_2$ gives precisely structure (H1).
  - **Subcase $(p_X, p_Y) = (k + 1, 1)$:** Here $\sum_{i=1}^{k+1} \delta_i = (1 + \theta)n < 2n$, and $p_Y = 1$ forces every color to have exact frequency $n$. By the Deficit Sharing Principle, no color appears in $3$ or more $X$-classes; full classes have exclusive colors, and every color in any deficient class is shared by exactly two deficient classes $P_i, P_j$ with $\delta_i + \delta_j = n$. Let $D = \{i : \delta_i > 0\}$ be the set of deficient classes, and form the simple graph $H_D$ on $D$ with edge $ij$ whenever $P_i \cap P_j \neq \emptyset$. Every vertex of $H_D$ has degree at least $1$. If $H_D$ contained two vertex-disjoint edges $i_1 j_1$ and $i_2 j_2$, then $\delta_{i_1} + \delta_{j_1} + \delta_{i_2} + \delta_{j_2} = 2n > (1 + \theta)n$, a contradiction. Thus $H_D$ has matching number $1$ and minimum degree $\ge 1$, so $H_D$ is either a star $K_{1, |D|-1}$ or a triangle $K_3$. If $H_D$ were a star with center $i_0$ and a leaf $j$, then every color of $P_j$ would belong to $P_{i_0}$, forcing $P_j = P_{i_0}$, contradiction. Therefore $H_D \cong K_3$ ($|D| = 3$, say $D = \{k - 1, k, k + 1\}$). The three equations $\delta_i + \delta_j = n$ on the triangle force $\delta_{k-1} = \delta_k = \delta_{k+1} = n/2$, so $(1 + \theta)n = \frac{3}{2} n$, giving $\theta = \frac{1}{2}$ ($a = 2s, b = (2k - 1)s$). Moreover, letting $c_{ij} = |P_i \cap P_j|$ on the triangle, $c_{ij} + c_{i\ell} = a$ for each vertex forces $c_{ij} = a/2 = s$ for all three pairs. The $k - 2$ full classes give edge-disjoint $a$-regular subgraphs $G[X_i \cup Y]$ ($i = 1, \dots, k - 2$) sharing $Y$, with pairwise disjoint $X_1, \dots, X_{k-2} \subseteq X$, and on the residual graph $G'$ the three deficient vertex classes $A_1, A_2, A_3$ and the three edge sets $E_{ij}$ (edges colored by $P_i \cap P_j$) give precisely structure (H2).

In particular, if $b/a \notin \frac{1}{2}\mathbb{Z}$, neither subcase can occur, so $\check{s}(G) \ge k + 3$.

- **Sufficiency of (H1) and (H2) when $a = 2s, b = (2k - 1)s$:**
  - Given $X_1, \dots, X_{k-2}$ and (H1) (with $X_{k-1}$, $X_k := (V(G') \cap X) \setminus X_{k-1}$, and $Y = Y_1 \sqcup Y_2$), note that every $y \in Y$ receives $(k - 1)a = 2(k - 1)s$ edges from $X_1 \cup \dots \cup X_{k-1}$ and hence $b - 2(k - 1)s = s$ residual edges from $X_k$, while every $x \in X_k$ sends $s$ edges to $Y_1$ and $s$ edges to $Y_2$. Thus $G[X_k \cup Y_1]$ and $G[X_k \cup Y_2]$ are both $s$-regular bipartite multigraphs (with $|X_k| = |Y_1| = |Y_2| = n/2 > 0$). By König's Edge-Coloring Theorem, color each $G[X_i \cup Y]$ ($1 \le i \le k - 1$) with $a$ fresh colors, $G[X_k \cup Y_1]$ with $s$ fresh colors, and $G[X_k \cup Y_2]$ with $s$ fresh colors. This yields $k$ distinct palettes on $X$ and $2$ on $Y$ ($k + 2$ total).
  - Given $X_1, \dots, X_{k-2}$ and (H2), each $E_{ij}$ is an $s$-regular bipartite multigraph on $(A_i \cup A_j, Y)$ (forcing $|A_1| = |A_2| = |A_3| = n/2 > 0$). By König's Edge-Coloring Theorem, color each $G[X_i \cup Y]$ ($1 \le i \le k - 2$) with $a$ fresh colors and each $E_{ij}$ with $s$ fresh colors (total $(k - 2)a + 3s = b$ colors). This yields $k + 1$ distinct palettes on $X$ and $1$ on $Y$ ($k + 2$ total).

- **Realization of both (H1) and (H2) on $K_{2s, (2k-1)s}$ ($s \ge 1, k \ge 2$):** Write $|X| = (2k - 1)s$ and $|Y| = 2s$. Partition $Y = Y_1 \sqcup Y_2$ with $|Y_1| = |Y_2| = s$.
  - For (H1): partition $X = X_1 \sqcup \dots \sqcup X_{k-1} \sqcup X_k$ with $|X_1| = \dots = |X_{k-1}| = 2s$ and $|X_k| = s$. Each $K[X_i \cup Y] \cong K_{2s, 2s}$ for $i = 1, \dots, k - 1$ is $2s$-regular, while the final block $X_k$ has size $s$ and every $x \in X_k$ sends $s$ edges to $Y_1$ and $s$ edges to $Y_2$.
  - For (H2): partition $X = X_1 \sqcup \dots \sqcup X_{k-2} \sqcup A_1 \sqcup A_2 \sqcup A_3$ with $|X_i| = 2s$ ($1 \le i \le k - 2$) and $|A_1| = |A_2| = |A_3| = s$. Each $K[X_i \cup Y] \cong K_{2s, 2s}$ for $i = 1, \dots, k - 2$ is $2s$-regular, and on $K[(A_1 \cup A_2 \cup A_3) \cup Y]$ set
    $$E_{12} = (A_1 \times Y_1) \cup (A_2 \times Y_2), \qquad E_{23} = (A_2 \times Y_1) \cup (A_3 \times Y_2), \qquad E_{13} = (A_3 \times Y_1) \cup (A_1 \times Y_2).$$
    These three subgraphs partition $E(K[(A_1 \cup A_2 \cup A_3) \cup Y])$, each $E_{ij}$ is $s$-regular on $(A_i \cup A_j, Y)$, and hence both (H1) and (H2) hold, giving $\check{s}(K_{2s, (2k-1)s}) = k + 2$. $\square$
