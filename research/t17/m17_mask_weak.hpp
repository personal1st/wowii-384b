#pragma once

// Use the centre and one cone neighbour as the two permanently retained
// supports in the maximum-cut bound from cut_single.md.
class WeakBudget {
    std::array<int,8> required{};
    std::array<Mask,8> seed_candidates{};
    std::array<std::array<std::array<bool,256>,7>,8> weak{};
public:
    WeakBudget(const Graph& j,const Graph& w) {
        for(int i=0;i<8;++i) {
            Mask free_seed=255&~(j.row[i]|bit(i));
            required[i]=std::popcount(j.row[i])-2;
            for(Mask t=free_seed;t;t&=t-1) {
                int v=first(t);
                if(!(j.row[v]&free_seed)) seed_candidates[i]|=bit(v);
            }
            for(int x=0;x<7;++x) for(Mask a=0;a<256;++a)
                weak[i][x][a]=std::popcount(w.row[x])+std::popcount(a&free_seed)+2*bool(a&bit(i))<=2;
        }
    }
    bool filter(Domains& dom) const {
        Mask guaranteed=0;
        for(auto& options:dom) {
            Mask common=255;
            for(Mask a:options) {common&=a;if(!common) break;}
            guaranteed|=common;
        }
        for(int i=0;i<8;++i) {
            if(required[i]<1) continue;
            Mask seed=seed_candidates[i]&~guaranteed;
            int possible=std::popcount(seed);
            std::array<bool,7> can{};
            for(int x=0;x<7;++x) {
                for(Mask a:dom[x]) if(weak[i][x][a]) {can[x]=true;break;}
                possible+=can[x];
            }
            if(possible<required[i]) return false;
            for(int x=0;x<7;++x) {
                int spare=possible-can[x]-required[i];
                auto& options=dom[x];
                auto impossible=[&](Mask a){return spare+weak[i][x][a]<std::popcount(seed&a);};
                options.erase(std::remove_if(options.begin(),options.end(),impossible),options.end());
                if(options.empty()) return false;
            }
        }
        return true;
    }
};
