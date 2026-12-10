#pragma once
#include <memory>

// A companion row is admitted here only after the direct nine-set deficit
// enumeration on the first row has accepted the second. Reuse that necessary
// compatibility test at every later prefix.
struct SevenBinary {
    using Bits=std::array<std::uint64_t,4>;
    std::array<std::array<std::array<Bits,7>,256>,7> compat{};
    void add(int u,unsigned a,int v,unsigned b) {
        compat[u][a][v][b>>6]|=std::uint64_t(1)<<(b&63);
        compat[v][b][u][a>>6]|=std::uint64_t(1)<<(a&63);
    }
    bool filter(Domains& d) const {
        std::array<Bits,7> current{};
        for(int u=0;u<7;++u) for(unsigned a=0;a<256;++a)
            if(d[u][a]) current[u][a>>6]|=std::uint64_t(1)<<(a&63);
        bool changed;
        do {
            changed=false;
            for(int u=0;u<7;++u) {
                bool any=false;
                for(unsigned a=0;a<256;++a) if(d[u][a]) {
                    bool ok=true;
                    for(int v=0;v<7 && ok;++v) if(v!=u) {
                        const auto& c=compat[u][a][v];
                        const auto& pick=current[v];
                        ok=(c[0]&pick[0])|(c[1]&pick[1])|(c[2]&pick[2])|(c[3]&pick[3]);
                    }
                    if(ok) any=true;
                    else {
                        current[u][a>>6]^=std::uint64_t(1)<<(a&63);
                        d[u][a]=false;
                        changed=true;
                    }
                }
                if(!any) return false;
            }
        } while(changed);
        return true;
    }
};
