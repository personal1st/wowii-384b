#pragma once

namespace mask_symmetry {
using Permutation=std::array<unsigned char,8>;
using Maps=std::vector<Permutation>;
using Action=std::array<unsigned char,256>;
using Stabilizer=std::vector<int>;

static void extend(const Graph& g,int i,Mask used,Permutation& p,Maps& out) {
    if(i==g.n) {out.push_back(p);return;}
    for(Mask free=full(g.n)^used;free;free&=free-1) {
        int v=first(free);
        if(std::popcount(g.row[i])!=std::popcount(g.row[v])) continue;
        bool ok=true;
        for(int j=0;j<i;++j)
            if(bool(g.row[i]&bit(j))!=bool(g.row[v]&bit(p[j]))) {ok=false;break;}
        if(ok) {p[i]=v;extend(g,i+1,used|bit(v),p,out);}
    }
}
static Maps automorphisms(const Graph& g) {
    Maps out;
    Permutation p{};
    extend(g,0,0,p,out);
    return out;
}
static std::vector<Action> mask_actions(const Graph& g) {
    std::vector<Action> out;
    for(auto& p:automorphisms(g)) {
        Action action{};
        for(Mask a=1;a<256;++a) action[a]=action[a&(a-1)]|bit(p[first(a)]);
        out.push_back(action);
    }
    return out;
}
static Stabilizer group(int n) {
    Stabilizer result(n);
    std::iota(result.begin(),result.end(),0);
    return result;
}
}
