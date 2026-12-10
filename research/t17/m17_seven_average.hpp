#pragma once

// Each four-set H in the cone neighbourhood here dominates the five deleted
// cone points twice. A graph without nine deletions can delete at most three
// outside vertices while keeping H, hence at most 3|H| across the catalogue.
static std::pair<int,int> matching_cover_sum(const Graph& cone,const std::array<int,256>& cost,
                                            int pairs,int retained=4) {
    std::vector<unsigned> keep;
    for(unsigned h=full(retained);h<256;h=next_set(h)) if(removable(cone,511^h)) keep.push_back(h);
    const int high=cone.triangles[8];
    std::array<std::bitset<70>,256> one{},twice{};
    for(unsigned a=0;a<256;++a) for(unsigned i=0;i<keep.size();++i) {
        if(a&keep[i]) one[a].set(i);
        if(two(a&keep[i])) twice[a].set(i);
    }
    std::array<int,20> single;
    std::array<std::array<int,20>,20> paired;
    single.fill(inf);
    for(auto& row:paired) row.fill(inf);
    for(unsigned a=0;a<256;++a) {
        int x=cost[a];
        if(x>0 && x<high) single[x]=std::min(single[x],int(twice[a].count()));
        for(unsigned b=0;b<a;++b) {
            int k=count(a&b),p=x+k,q=cost[b]+k;
            if(p==q || std::min(p,q)<1 || std::max(p,q)>=high) continue;
            int total=int((one[a]|one[b]).count()+(twice[a]&twice[b]).count());
            if(p>q) std::swap(p,q);
            paired[p][q]=std::min(paired[p][q],total);
        }
    }
    // Partition a chosen label set into exactly the required number of
    // unordered label pairs and singleton labels. Always remove its first
    // label next. Its only possible roles are a singleton or one endpoint.
    std::array<std::vector<short>,4> memo;
    for(auto& row:memo) row.assign(bit(high-1),-1);
    auto solve=[&](auto& self,unsigned used,int edges)->int {
        if(!used) return edges?inf:0;
        auto& cached=memo[edges][used];
        if(cached>=0) return cached;
        unsigned rest=used&(used-1);
        int label=1+first(used),best=inf;
        if(count(used)>2*edges && single[label]<inf)
            best=std::min(best,single[label]+self(self,rest,edges));
        if(edges) for(unsigned f=rest;f;f&=f-1) {
            int other=1+first(f),weight=paired[label][other];
            if(weight<inf) best=std::min(best,weight+self(self,rest^bit(other-1),edges-1));
        }
        return cached=short(best);
    };
    int minimum=inf;
    for(unsigned s=127;s<bit(high-1);s=next_set(s))
        minimum=std::min(minimum,solve(solve,s,pairs));
    return {minimum,(retained-1)*int(keep.size())};
}
