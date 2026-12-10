/* Discard an induced subgraph once its own removable number reaches CUT_TARGET.
   Use nauty's native word order.  Keeping at least two neighbours is checked
   by the intersection of the neighbourhood of each retained vertex with the
   union of those already encountered. */
#define PRUNE cut_prune
#ifndef CUT_TARGET
#error Supply the residual deletion target
#endif
int cut_prune(graph *g,int n,int maxn)
{
    (void)maxn;
    if (n<CUT_TARGET+2) return 0;
    unsigned full=(1u<<n)-1, keep=(1u<<(n-CUT_TARGET))-1;
    while (keep<=full) {
        unsigned seen=0, twice=0;
        for (unsigned s=keep; s; s&=s-1) {
            unsigned row = (unsigned)(g[n-1-__builtin_ctz(s)]>>(WORDSIZE-n));
            twice |= seen & row;
            seen |= row;
        }
        if ((twice|keep)==full) return 1;
        unsigned low=keep&-keep, carry=keep+low;
        keep=carry|(((carry^keep)>>2)/low);
    }
    return 0;
}
