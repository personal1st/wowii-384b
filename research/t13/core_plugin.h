/* nauty 2.9.3 geng plugin. Compile geng.c with -DPLUGIN='"core_plugin.h"'.
   Generates a superset of the high cores that can fail the target bound. */
#define PRUNE core_prune
#define PREPRUNE core_preprune

typedef struct {
    unsigned rows[12];
    unsigned conflicts[12];
    int ready;
} core_parent;

static core_parent core_levels[13];
static unsigned core_reverse[4096];
static int core_initialized;

static void core_init(void)
{
    if (core_initialized) return;
    for (unsigned i = 1; i < 4096; ++i)
        core_reverse[i] = (core_reverse[i >> 1] >> 1) | ((i & 1u) << 11);
    core_initialized = 1;
}

static unsigned core_row(graph x)
{
    return core_reverse[(unsigned)(x >> (WORDSIZE - 12))];
}

/* Is every vertex outside keep adjacent to at least two vertices in keep? */
static int core_dominates(const unsigned *rows, unsigned keep, unsigned full)
{
    unsigned seen = 0, twice = 0;
    for (unsigned s = keep; s; s &= s - 1) {
        unsigned neighbours = rows[__builtin_ctz(s)];
        twice |= seen & neighbours;
        seen |= neighbours;
    }
    return (twice | keep) == full;
}

/* If a set of k vertices in the parent is removable, a newly appended
   vertex cannot have two neighbours in its complement. This also holds
   for the future additions. Each conflict edge records such a pair. */
int core_preprune(graph *g, int n, int h)
{
    const int k = (h + 1) / 2;
    if (n <= k + 2) return 0;
    core_parent *parent = &core_levels[n-1];
    if (!parent->ready) return 0;
    unsigned old = (1u << (n-1)) - 1;
    /* The check is intentional: a cached certificate is used only on the
       identical labelled parent (including for alternative geng builds). */
    for (int i = 0; i < n-1; ++i)
        if ((core_row(g[i]) & old) != parent->rows[i]) return 0;
    unsigned ends = core_row(g[n-1]);
    for (unsigned s = ends; s; s &= s-1)
        if (ends & parent->conflicts[__builtin_ctz(s)]) return 1;
    return 0;
}

/* Enumerate small fixed-cardinality kept-sets in the integer interval
   [1,full]. The standard arithmetic successor preserves popcount. */
static unsigned core_next(unsigned x)
{
    unsigned low = x & -x, high = x + low;
    return high | (((x ^ high) >> 2) / low);
}

/* A neighbour set of a future vertex is independent in conflicts. Branch
   on its first member; the cardinality bound cuts off short branches. */
static int core_independent(const unsigned *conflicts, unsigned available, int need)
{
    if (need <= 0) return 1;
    while (__builtin_popcount(available) >= need) {
        int i = __builtin_ctz(available);
        available &= available-1;
        if (core_independent(conflicts, available & ~conflicts[i], need-1))
            return 1;
    }
    return 0;
}

int core_prune(graph *g, int n, int h)
{
    const int k = (h + 1) / 2;
    if (n < k+2) return 0;
    core_init();
    core_parent *parent = &core_levels[n];
    parent->ready = 0;
    unsigned full = (1u << n) - 1;
    for (int i = 0; i < n; ++i) {
        parent->rows[i] = core_row(g[i]);
        parent->conflicts[i] = 0;
    }
    unsigned *rows = parent->rows;
    if (n == h) {
        /* Low vertices can supply 0,1. A high vertex at x in the core
           gains at most 1+delta triangles. All values are <= 57. */
        uint64_t values = 3;
        unsigned interval = (1u << (2 + 2*k-h)) - 1;
        for (int i = 0; i < h; ++i) {
            int triangles = 0;
            for (unsigned s = rows[i]; s; s &= s-1)
                triangles += __builtin_popcount(rows[i] & rows[__builtin_ctz(s)]);
            values |= (uint64_t)interval << (triangles/2);
        }
        if (__builtin_popcountll(values) < 2*k+1) return 1;
    }
    if (n >= k+3) {
        unsigned first = (1u << (n-k-1)) - 1;
        for (unsigned keep = first; keep <= full; keep = core_next(keep))
            if (core_dominates(rows, keep, full)) return 1;
    }
    if (n == h) return 0;
    int dmax = 0;
    for (int i = 0; i < n; ++i) {
        int degree = __builtin_popcount(rows[i]);
        if (degree > dmax) dmax = degree;
    }
    unsigned first = (1u << (n-k)) - 1;
    unsigned previous = 0;
    for (unsigned keep = first; keep <= full; keep = core_next(keep)) {
        if (!core_dominates(rows, keep, full)) continue;
        unsigned removed = full ^ keep;
        /* geng adds a vertex of maximum degree in the new graph. With
           two parent witnesses the next vertex can have at most their
           intersection size plus two neighbours in the parent. */
        if (dmax > k+1 || (previous && dmax > 2+__builtin_popcount(previous & removed)))
            return 1;
        if (!previous) previous = removed;
        for (unsigned s = keep; s; s &= s-1) {
            int i = __builtin_ctz(s);
            parent->conflicts[i] |= keep ^ (1u << i);
        }
    }
    parent->ready = previous != 0;
    if (!parent->ready) return 0;
    /* The final vertex is a maximum-degree vertex in H. Its degree is
       at least dmax and at least the smallest d with C(d,2)+1+delta>=2k.
       If it touches another future vertex, all its old neighbours lie in
       the intersection of every k-witness, and it has at most one future
       neighbour. The old intersection is isolated in conflicts and can
       be extended by any vertex outside the intersection. Consequently
       alpha(conflicts) bounds its FINAL degree in either case. */
    int d = dmax;
    while (d*(d-1)/2 + 1 + 2*k-h < 2*k) ++d;
    return !core_independent(parent->conflicts, full, d);
}
