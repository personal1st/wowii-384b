/* Output exactly the missing-edge graphs that pass all three necessary
   conditions. Compile as a nauty geng plugin; stdout is a graph6 stream. */
#include <stdint.h>
#include <stdlib.h>

#define OUTPROC q11_graph
#define SUMMARY q11_summary

enum q11_stage {opposite_pair, base_triple, eight_common, unresolved, stages};
static uint64_t q11_counts[56][stages];

static enum q11_stage q11_classify(const unsigned f[11])
{
    const unsigned all = (1u << 11) - 1;
    for (int i = 0; i < 11; ++i)
        for (int j = i + 1; j < 11; ++j)
            if (!(f[i] & f[j]))
                return opposite_pair;  /* keep apex, i, j */

    for (int i = 0; i < 11; ++i)
        for (int j = i + 1; j < 11; ++j)
            for (int k = j + 1; k < 11; ++k) {
                unsigned three = (1u << i) | (1u << j) | (1u << k);
                unsigned deficient = (f[i] & f[j]) | (f[i] & f[k]) | (f[j] & f[k]);
                if (!(deficient & ~three))
                    return base_triple;
            }

    for (int i = 0; i < 11; ++i)
        for (int j = i + 1; j < 11; ++j) {
            unsigned common = all & ~(f[i] | f[j] | (1u << i) | (1u << j));
            if (__builtin_popcount(common) >= 7)  /* plus the apex */
                return eight_common;
        }
    return unresolved;
}

void q11_graph(FILE *out, graph *g, int n)
{
    if (n != 11)
        abort();
    unsigned f[11];
    int degree_sum = 0;
    for (int i = 0; i < n; ++i) {
        /* Reverse both vertex order and column order consistently. */
        f[i] = (unsigned)(g[n-1-i] >> (WORDSIZE-n));
        degree_sum += __builtin_popcount(f[i]);
    }
    enum q11_stage reason = q11_classify(f);
    ++q11_counts[degree_sum/2][reason];
    if (reason == unresolved)
        writeg6(out, g, 1, n);
}

void q11_summary(nauty_counter nout, double cpu)
{
    (void)cpu;
    uint64_t total = 0;
    for (int edges = 0; edges <= 55; ++edges) {
        uint64_t sum = 0;
        for (int reason = 0; reason < stages; ++reason)
            sum += q11_counts[edges][reason];
        if (!sum)
            continue;
        fprintf(stderr, "q11 %d %llu", edges, (unsigned long long)sum);
        for (int reason = 0; reason < stages; ++reason)
            fprintf(stderr, " %llu", (unsigned long long)q11_counts[edges][reason]);
        fputc('\n', stderr);
        total += sum;
    }
    if (total != (uint64_t)nout)
        abort();
}
