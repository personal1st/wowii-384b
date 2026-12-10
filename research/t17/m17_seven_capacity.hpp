#pragma once
#include <map>

// For a trial exterior deletion pool I, hold W-I fixed. Vertex u in I needs
// b=max(0,2-|N_W(u)-I|) contacts with a retained cone set H. Sum the number
// of such qualified vertices over all H in a fixed family.
class SevenCapacity {
    using Type=std::array<int,3>; // outside degree, outside triangle count, deficit
    struct Family {
        int size=0,total=0;
        std::array<std::array<int,256>,3> qualifies{};
        std::map<Type,std::array<int,8>> bound;
    };
    int maximum;
    std::array<int,256> induced;
    Domain usable{};
    std::vector<Family> family;

    int lower(Family& f,const Type& type,int vertices) {
        auto found=f.bound.find(type);
        if(found==f.bound.end()) {
            auto [deg,base,need]=type;
            std::array<int,28> best;
            best.fill(inf);
            for(unsigned a=0;a<256;++a) if(usable[a] && deg+count(a)>=2) {
                int lo=base+induced[a];
                int hi=std::min(maximum-1,lo+deg*count(a));
                for(int t=std::max(lo,1);t<=hi;++t)
                    best[t]=std::min(best[t],f.qualifies[need][a]);
            }
            std::sort(best.begin()+1,best.begin()+maximum);
            std::array<int,8> sum{};
            for(int r=1;r<=7;++r) sum[r]=sum[r-1]+best[r];
            found=f.bound.emplace(type,sum).first;
        }
        return found->second[vertices];
    }
public:
    SevenCapacity(const Graph& cone,const std::array<int,256>& cost)
        :maximum(cone.triangles[8]),induced(cost) {
        for(unsigned a=0;a<256;++a) {
            unsigned free=full(maximum)^1u;
            usable[a]=true;
            for(int i=0;i<8;++i) {
                int lo=cone.triangles[i]+((a&bit(i))?count(cone.row[i]&a):0);
                unsigned choices=lo>=maximum?0:free&~full(lo);
                if(!choices) {usable[a]=false;break;}
                free^=bit(first(choices));
            }
        }
        for(int k:{4,5,3,6,2}) for(unsigned apex=0;apex<2;++apex) {
            Family f;
            f.size=k;
            for(unsigned h=full(k);h<512;h=next_set(h)) {
                if((h>>8)!=apex || !removable(cone,511^h)) continue;
                ++f.total;
                for(unsigned a=0;a<256;++a) {
                    int hits=count(h&a);
                    for(int b=0;b<=std::min(hits,2);++b) ++f.qualifies[b][a];
                }
            }
            if(f.total) family.push_back(std::move(f));
        }
    }
    bool excludes(const Graph& w) {
        for(unsigned i=1;i<128;++i) {
            std::map<Type,int> groups;
            for(unsigned m=i;m;m&=m-1) {
                int u=first(m),need=std::max(0,2-count(w.row[u]&~i));
                ++groups[{count(w.row[u]),w.triangles[u],need}];
            }
            for(auto& f:family) if(count(i)>=f.size) {
                int minimum=0;
                for(auto& [type,vertices]:groups) minimum+=lower(f,type,vertices);
                if(minimum>(f.size-1)*f.total) return true;
            }
        }
        return false;
    }
};
