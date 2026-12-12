# Two different orders among 2-trees

Fix a finite simple graph $H$. The distribution is an ordered vector of $k$ nonnegative integers. At order $n$ its sum must be $\binom n2$. We require an edge-colouring of the complete graph with exactly those multiplicities. All edges of a rainbow copy have pairwise different colours, including edges with disjoint endpoints. Extra edges are allowed. We take the **least** $N$ for which every distribution at **every** $n\ge N$ has a realization avoiding a rainbow $H$. See [the formal predicate](Rainbow/Graph.lean#L22).

Call a partition $V(H)=L\sqcup R$ admissible if

* both $H[L]$ and $H[R]$ are forests, and
* each vertex of $L$ has at most two neighbours in $R$.

The sides can be empty and have different roles. The [Lean definition](Rainbow/Nine.lean#L15) tests the degree condition by taking three neighbours and requiring two to coincide. A cycle is a simple closed sequence of length at least three.

**Theorem.** If $H$ has no admissible partition, then for all $k\ge1$,

$$
g(H,k)\le\lceil\sqrt{2}\,k\rceil.
$$

For fixed such $H$ this gives $g(H,k)=\Theta_H(k)$. In fact each legal distribution at $n^2\ge 2k^2$ has a single realization in which **every** rainbow subgraph admits the partition. There is no bound on the target size in this simultaneous assertion.

## Filling the host

Write $n=k+b$, choose $k$ vertices for $A$ and leave $b$ for $B$. We have $b>0$. The plan is to spend the two internal cliques first. Each step removes a vertex from the active clique and pays for all its edges to the remaining clique in a single colour. Keep the $kb$ crossing edges until last.

**Internal budget.** Suppose a clique of order $t+1$ is active, with $C$ further edges still to be paid for outside it. For $t>0$, a sufficient condition for a colour to pay the whole $t$-edge star is

$$
\binom{t+1}{2}+C>k(t-1).
$$

The condition $2C+k\ge k^2$ suffices, since twice the difference is $(t-k)^2+t+2C+2k-k^2$. The reserve is unchanged after each removal. This is [half_reserve](Rainbow/Partition.lean#L10).

For $A$ the reserve is $\binom b2+kb$. If $b\le k$, then

$$
2C+k=b^2+2kb+k-b\ \ge\ (k+b)^2-k^2\ \ge\ k^2.
$$

If $b>k$ the term $kb$ alone suffices. Next process $B$. The reserve $kb$ suffices by the earlier [star lemma](Rainbow/UpperCuts.lean), since the order now never exceeds $b$. Each internal clique has no rainbow cycle. A cycle would have two equally coloured edges at its first removed vertex. The formal implementation uses [binary cuts](Rainbow/Realize.lean) with singleton children.

**Crossing budget.** More generally let there be $m$ rows of length $q>0$ and nonnegative integral balances summing to $mq$, with at most $m$ positive. We can fill each row in at most two colours.

If $m>0$ there is a balance at least $q$. Whenever there is a positive balance $d<q$, exhaust it and take $q-d$ from a large balance. This decreases the number of positive entries. Otherwise take a full row from one large balance. If there had been exactly $m$ positive entries, each must have been exactly $q$, so a colour disappears in this case too. We reach zero with all quotas paid. See [debit](Rainbow/Rectangle.lean#L24) and [fill](Rainbow/Rectangle.lean#L108). This is the integer content of classical alias tables, discussed in [prior work](PRIORITY.md).

Apply this to the remaining $k$ rows of length $b$, one per vertex in $A$. Choose the crossing entries of the symmetric colouring using these rows. The [pasting identity](Rainbow/Partition.lean#L49) counts each crossing edge twice in the ordered-pair representation. [realize_shape](Rainbow/Partition.lean#L98) proves exact equality with the original quotas and both internal cycle exclusions.

**Reading a rainbow subgraph.** Pull back $A$ and $B$ along the embedding. A cycle within either side would be an internal rainbow cycle, and three distinct neighbours across from a vertex on the first side would force a repeated edge colour. This proves [the partition criterion](Rainbow/Obstruction.lean#L42). Taking the realization before quantifying over targets gives [simultaneous_linear](Rainbow/Obstruction.lean#L68). Passing to all orders from the integer ceiling onward gives [nonsplit_upper](Rainbow/Obstruction.lean#L92).

## A nine-vertex obstruction

<img src="nine.svg" width="350" alt="Central triangle 012 and six triangles attached in pairs on its edges">

Take the triangle on $0,1,2$. For each of the cyclic directions $i\to j$ on it, add $p_i=3+i$ adjacent to $i,j$, then $r_i=6+i$ adjacent to $i,p_i$. These are all the edges. Fill colours in the drawing indicate construction steps. The graph has a 2-tree order, starting with an edge and adding each later vertex on an earlier edge. In any nonempty induced subgraph the greatest label has at most two earlier neighbours, and the central triangle certifies degeneracy at least two. [Connectivity and degeneracy](Rainbow/Nine.lean#L40) and [the construction order](Rainbow/Separation.lean#L33) are checked independently.

The central triangle must meet both parts. If only $i$ is on the left, the other two central vertices occupy both right-neighbour slots of $i$. Thus $p_i,r_i$ are both on the left, creating a left triangle.

If exactly two are on the left, let $i\to j$ be their cyclic direction. Then $p_i$ must be on the right. Now **the head $j$** already has two right neighbours, $p_i$ and the third central vertex. Both differ from $p_j,r_j$. Hence $j,p_j,r_j$ give a left triangle. This proves [nine_obstruction](Rainbow/Nine.lean#L93). For a target containing this graph, composition of embeddings proves the [subgraph extension](Rainbow/Separation.lean#L112).

## The lower bound and separation

The linear lower order is due to Wu and Yan. The version here uses a direct count of maps. On a nonempty host of order $n$ with local monochromatic degrees at most $s$, write $h=|V(H)|$. Among all maps $f$ of the target vertices, consider each ordered quadruple $(x,y,u,v)$ with $x$ different from $y,u,v$. An equality of the colours on $f(x)f(y)$ and $f(u)f(v)$ rules out at most a fraction $(s+1)/n$ of the maps. Holding all images except $f(x)$ fixed leaves at most $s$ matching neighbours and one diagonal possibility. [The double count](Rainbow/LinearLower.lean#L16) uses an involution exchanging a coordinate with an extra variable.

When $h^4(s+1)<n$ there is a map avoiding all those equalities. Taking $u=v=y$ forces injectivity. Orient either edge from a vertex absent from the other edge to see that two different undirected edges cannot share a colour. This proves [copy_of_degrees](Rainbow/LinearLower.lean#L93). No diagonal colour counts toward a quota.

Set $D=4(h^4+1)$, $k\ge D^2$ and $n=\lfloor k/D\rfloor$. Distribute $\binom n2$ as evenly as possible among $k$ classes. Their sizes bound the local degrees by $s=\lfloor\binom n2/k\rfloor+1$. Since $D\le n$ and $D(s-1)\le n$, we have $h^4(s+1)<n$. This order obstructs any proposed eventual threshold at most $n$. [linear_lower](Rainbow/LinearLower.lean#L136) packages the result with an existential divisor. Taking the least threshold using the proved upper bound gives [nonsplit_threshold](Rainbow/Obstruction.lean#L105) and [nine_threshold](Rainbow/Obstruction.lean#L116).

The triangle already has threshold of order $F(k)=\sqrt{k^3/\ln k}$. This is recovered from the earlier verified library. Since $k/\ln k$ tends to infinity, $F(k)$ eventually dominates every fixed multiple of $k$. The ceiling above is at most $2k$. Consequently for every real $M\ge0$, eventually

$$
g(K_3,k)>M\,g(\mathrm{Nine},k),\qquad g(\mathrm{Nine},k)>0.
$$

[separation](Rainbow/Separation.lean#L90) quantifies over the two **least** thresholds. This rules out one common growth order even for connected 2-trees. The argument leaves open which orders occur for all remaining graphs of degeneracy two.
