# Six exterior vertices inducing a matching

Let the distinct positive triangle counts in the 16-vertex graph have maximum
28 at a degree-nine vertex `v`. Write `J` for its induced neighbourhood,
`C = J + v` for the ten-vertex cone, and `W` for the six remaining vertices.
Suppose `W` consists of `r` disjoint edges and `6 − 2r` isolated vertices.
For all four values of `r`, nine vertices can be deleted simultaneously while
leaving at least two neighbours for each deleted vertex.

## The constraints

For an exterior vertex `x`, put `A(x) = N(x) ∩ J` and let `e(A)` count the
edges of `J[A]`. The triangle count at an isolated exterior vertex `x` is
`e(A(x))`. These counts are distinct integers from 1 through 27.
For an exterior edge `xy`, the triangle count at `x` is
`e(A(x)) + |A(x) ∩ A(y)|`. The common summand cancels when comparing the
two endpoints, so at least one attachment set contains the ends of a base
edge. Choose such an endpoint and one such base edge for each exterior edge.
The choices are allowed to use the same base edge.

Call a subset `K` of the cone admissible if every cone vertex outside `K`
has at least two neighbours in `K`. For an admissible `K` of size `h`,
delete the `10 − h` cone vertices outside it. Each exterior component
satisfying the following condition can supply one more deletion.

* For an isolate `x`, require `|A(x) ∩ K| ≥ 2`.
* For an exterior edge, require that its chosen base edge meets `K`. Delete
  the chosen exterior endpoint, retaining its partner as the second neighbour.

The deletions from different components are compatible. If at least `h − 1`
components qualify, retaining all other exterior vertices gives at least nine
deletions. Thus a counterexample would have at most zero, one and two
qualifying components for *each* admissible set of size two, three and four,
respectively.

## Exhaustive check

The cone contains 28 edges within `J`. The complement of `J` has no isolated
vertex, since a universal vertex of `J` already has 28 triangles in `C` and
would tie or exceed `v`. With the nine base counts in increasing order, their
cone-only values must be at most 19, 20, …, 27, by positivity, distinctness and
monotonicity under adding exterior triangles. Of 124 neighbourhoods, 109
pass this filter. Summing the sizes of their labelled orbits *before* the
filter gives 9,078,165, the inclusion–exclusion count for eight-edge labelled
graphs on nine vertices with no isolated vertices. The checker verifies
distinct canonical representatives and this orbit total.

For each eligible cone, enumerate all admissible retained sets of sizes two,
three and four. List the at most 28 candidate base edges and the 512 possible
isolate attachment masks. Discard any candidate supplying a deletion for an
admissible pair. Enumerate multisets of `r` base edges and search the isolate
attachments in decreasing order of their triangle counts. Reject a choice
as soon as two components supply a deletion for the same triple, or three
for the same quadruple. Every possible counterexample has a choice in this
enumeration, regardless of its remaining cross edges.

| Admissible set sizes | Cones with a surviving choice at `r=0` | `r=1` | `r=2` | `r=3` |
| --- | ---: | ---: | ---: | ---: |
| 2 and 3 | 1 | 1 | 1 | 0 |
| 2, 3 and 4 | 0 | 0 | 0 | 0 |

The unique cone in the first row is the graph6 neighbourhood `H]~vvrx`.
With sizes two and three alone, it admits 1, 4, 1 and 0 multisets of chosen
base edges, respectively. All 436 eligible cone and matching-size pairs pass
the full exclusion check.

Run the independent check from the repository root with
`python research/t17/q9_m28_matching.py`. It uses Python's standard library
and the graph6 keys in the main receipt.
