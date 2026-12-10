/* nauty 2.9.3 geng plugin for cones without eight removable vertices.
   Vertex i is represented by low bit i after reversing the nauty word. */
#define PRUNE cone_prune
#define PREPRUNE cone_preprune

static unsigned cone_reverse[1u << 14];
static int cone_initialized;
static struct { unsigned rows[14], allowed; int ready; } cone_parents[15];

static unsigned cone_row(graph word)
{
    return cone_reverse[word >> (WORDSIZE-14)];
}

static unsigned cone_next(unsigned mask)
{
    unsigned low = mask & (0u-mask), carry = mask + low;
    return carry | (((carry ^ mask) >> 2) / low);
}

static int cone_dominates(const unsigned rows[], unsigned keep, unsigned full, int need)
{
    unsigned seen=0, twice=0;
    for (unsigned bits=keep; bits; bits &= bits-1) {
        unsigned row=rows[__builtin_ctz(bits)];
        twice |= seen & row;
        seen |= row;
    }
    return ((need==1 ? seen : twice) | keep) == full;
}

int cone_preprune(graph *g, int n, int target_order)
{
    (void)target_order;
    if (n<9 || !cone_parents[n-1].ready) return 0;
    unsigned full=(1u << (n-1))-1;
    for (int i=0; i<n-1; ++i)
        if ((cone_row(g[i]) & full) != cone_parents[n-1].rows[i]) return 0;
    return (cone_row(g[n-1]) & ~cone_parents[n-1].allowed) != 0;
}

int cone_prune(graph *g, int n, int target_order)
{
    if (n<8) return 0;
    if (!cone_initialized) {
        for (unsigned i=1; i<(1u<<14); ++i)
            cone_reverse[i]=(cone_reverse[i>>1]>>1) | ((i&1u)<<13);
        cone_initialized=1;
    }
    cone_parents[n].ready=0;
    unsigned full=(1u<<n)-1, *rows=cone_parents[n].rows;
    for (int i=0; i<n; ++i) rows[i]=cone_row(g[i]);
    /* If the centre stays, every deleted vertex needs one J neighbour.
       If the centre goes, each needs two J neighbours, including the centre
       which is adjacent to every retained vertex. */
    if (n>=9) {
        for (unsigned s=(1u<<(n-8))-1; s<=full; s=cone_next(s))
            if (cone_dominates(rows,s,full,1)) return 1;
        for (unsigned s=(1u<<(n-7))-1; s<=full; s=cone_next(s))
            if (cone_dominates(rows,s,full,2)) return 1;
    }
    if (n==target_order) return 0;
    int maxdegree=0;
    for (int i=0; i<n; ++i) {
        int d=__builtin_popcount(rows[i]);
        if (d>maxdegree) maxdegree=d;
    }
    /* Each dominating (n-7)-subset proves that seven old vertices can be
       removed with the centre retained. Hence all future vertices are
       independent and miss that dominating set in every admissible child. */
    unsigned allowed=full;
    for (unsigned s=(1u<<(n-7))-1; s<=full; s=cone_next(s)) {
        if (!cone_dominates(rows,s,full,1)) continue;
        allowed &= ~s;
        if (__builtin_popcount(allowed)<maxdegree) return 1;
    }
    if (allowed==full) return 0;
    cone_parents[n].ready=1;
    cone_parents[n].allowed=allowed;
    /* The last vertex in geng's construction has maximum degree. Its
       neighbours are all old members of allowed, bounding every final degree. */
    int limit=__builtin_popcount(allowed), capacity=0;
    for (unsigned s=allowed; s; s &= s-1)
        capacity += limit-__builtin_popcount(rows[__builtin_ctz(s)]);
    return capacity < (target_order-n)*maxdegree;
}
