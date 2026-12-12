# Two 2-trees with different rainbow avoidance thresholds

[中文说明](README.zh-CN.md) · [Proof](PROOF.md) · [Claim audit](CLAIMS.md) · [Prior work](PRIORITY.md) · [Lean verification](verification/check.txt)

**Degeneracy two does not determine a single order of growth for prescribed colour counts.** We prove a linear bound for a class containing the nine-vertex 2-tree below. The triangle, also a 2-tree, has the larger order known from [Wu and Yan](https://arxiv.org/pdf/2309.05606v1#page=2).

$$
g(\mathrm{Nine},k)=\Theta(k), \qquad
g(K_3,k)=\Theta\left(\sqrt{\frac{k^3}{\ln k}}\right).
$$

[The comparison in Lean](Rainbow/Separation.lean#L90) proves that for **each** fixed $M\ge0$, the least triangle threshold eventually exceeds $M$ times the least threshold for Nine. Both graphs are connected, of degeneracy exactly two. A 2-tree starts with an edge and adds vertices whose two earlier neighbours are the endpoints of an existing edge.

<img src="nine.svg" width="330" alt="Nine, a 2-tree on the central triangle and two further vertices along each of its edges">

The central triangle is $012$. Attach $3,4,5$ to the edges $01,12,20$, respectively. Attach $6,7,8$ to the edges $03,14,25$, respectively. Each attachment joins the new vertex to both ends of its edge. The drawing uses colour only to indicate these steps.

## The question

Fix a finite simple graph $H$. The threshold $g(H,k)$ is the least integer $N$ such that for every $n\ge N$, every ordered vector of $k$ nonnegative integers summing to $\binom n2$ is realizable as the edge-colour counts of $K_n$ with no rainbow copy of $H$. A rainbow copy has pairwise distinct colours on all its edges. The copy need not be induced. The value is infinite if no such $N$ exists.

[Jun Yan's 19 May 2023 seminar, slide 31](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31) asks for the orders at degeneracy two. The examples answer the uniformity question negatively. **The full classification remains open in this work.** The earlier [rainbow-cycle-budgets project](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749) dealt with cyclic pseudoforests.

## A general sufficient condition

Try to partition $V(H)$ into $L$ and $R$ with both induced graphs forests and every vertex of $L$ having at most two neighbours in $R$. Only the first side has the crossing-degree restriction.

If this is impossible, then for every positive $k$,

$$
g(H,k)\le\left\lceil\sqrt{2}\, k\right\rceil .
$$

For fixed $H$ this gives linear order by the known general lower bound. The proof realizes each vector by one colouring that works simultaneously for **all** targets failing the condition. Only $k$ vertices are needed on the row side of a reserved rectangle. Single-colour stars pay for both internal cliques, then an integer version of the classical alias method pays for the rectangle with at most two colours in each row. Every rainbow subgraph of this colouring inherits the stated partition.

| Checked result | Lean source |
|---|---|
| Realization for every distribution at $n^2\ge 2k^2$ | [realize_shape](Rainbow/Partition.lean#L98) and [simultaneous_linear](Rainbow/Obstruction.lean#L68) |
| Linear threshold criterion | [nonsplit_upper and nonsplit_threshold](Rainbow/Obstruction.lean#L92) |
| Nine fails the condition and has linear order | [nine_obstruction](Rainbow/Nine.lean#L93) and [nine_threshold](Rainbow/Obstruction.lean#L116) |
| Any fixed graph containing Nine as a subgraph | [containing_threshold](Rainbow/Separation.lean#L112) |
| Construction orders, triangle benchmark and unbounded separation | [Separation.lean](Rainbow/Separation.lean) |

The criterion is sufficient. We do not assert necessity, minimality of the example, optimality of the coefficient, worldwide priority or a first formalization. The [priority review](PRIORITY.md) identifies previous mathematics and previously formalized tools, including an earlier integral alias-table theorem.

## Reproduce

Use Git, Python 3.10+ and [elan](https://github.com/leanprover/elan). The toolchain is Lean 4.19.0 at commit `6caaee842e94`. The [manifest](lake-manifest.json) pins mathlib at [c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and eight further packages.

~~~sh
git clone https://github.com/QingCaiA/rainbow-degeneracy-two.git
cd rainbow-degeneracy-two
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Range Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Nat.Find Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
python verify.py
~~~

The recorded run used `python verify.py --packages PATH_TO_PACKAGES --record` with an existing cache holding the matching checkouts and dependency build artifacts. The verifier checks revisions and tracked changes, uses one Lean process at a time, rebuilds the project in an empty temporary directory with warnings treated as errors, runs the declaration audit and performs a separate kernel replay. The following commands also run the individual checks in a standard Lake checkout.

~~~sh
lake build
lake env lean -j1 -DwarningAsError=true Audit.lean
lake env lean -j1 -DwarningAsError=true --run Replay.lean
~~~

### Recorded result, 12 December 2026

* [34 modules, 175 named public theorems and lemmas](verification/check.txt#L1), including six new modules and 25 additional named results.
* [All 653 distinct project declarations replayed](verification/check.txt#L1034), including 522 theorem declarations counting private and generated results. One shared equation lemma had identical entries in two modules.
* [Transitive axiom union](verification/check.txt#L997) limited to `propext`, `Classical.choice` and `Quot.sound`.
* [SHA-256 hashes](verification/check.txt#L1036) for all 40 verification inputs.

AI-assisted research note prepared with OpenAI Codex. The mathematics has been kernel checked in Lean 4. The results have not been peer reviewed.
