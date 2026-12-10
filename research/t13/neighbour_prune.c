/* Build alongside geng.c (nauty 2.9.3) with -DPRUNE=prune_cone.
   A graph J and the universal vertex over J form an induced subgraph of
   every later cone. A removable set found here remains removable there. */
#include "nauty.h"

#ifndef CONE_TARGET
#define CONE_TARGET 7
#endif

static int enough_neighbours(const unsigned rows[], int n, int need, int kept)
{
    const unsigned all = (1u << n) - 1;
    if (kept < need || kept > n) return 0;
    unsigned mask = (1u << kept) - 1;
    while (mask <= all) {
        unsigned once = 0, twice = 0;
        for (unsigned left = mask; left; left &= left - 1) {
            const unsigned row = rows[__builtin_ctz(left)];
            twice |= once & row;
            once |= row;
        }
        const unsigned covered = (need == 1 ? once : twice) | mask;
        if (covered == all) return 1;
        const unsigned low = mask & -mask;
        const unsigned carry = mask + low;
        mask = carry | (((carry ^ mask) / low) >> 2);
    }
    return 0;
}

int prune_cone(graph *g, int n, int maxn)
{
    (void)maxn;
    if (n + 1 < CONE_TARGET + 2) return 0;
    /* Geng uses the high bits of a single word for each adjacency row.
       Row n-1-i stores vertex i so that resulting row and bit labels agree. */
    unsigned rows[32];
    for (int i = 0; i < n; ++i) rows[n - 1 - i] = g[i] >> (WORDSIZE - n);
    /* Keep the centre: delete seven in J, and need one retained neighbour in J.
       Delete the centre: delete six in J, and need two retained neighbours in J. */
    return enough_neighbours(rows, n, 1, n - CONE_TARGET)
        || enough_neighbours(rows, n, 2, n + 1 - CONE_TARGET);
}
