// Plant the two attained rank profiles from m17_18_examples.json. Tests the
// injective cone slots and the optional whole-graph incidence budget apart
// from nine-set cuts, since these positive examples do have nine-set witnesses.
#define SEVEN_SEARCH_NO_MAIN
#include "m22_seven.cpp"
#include <random>

static bool test_promises() {
    std::mt19937 rng(170018);
    int graphs=0,blocked=0,no_nine=0;
    for(std::string w:{"F????","F??K?","FA_?G","F?Bw?"}) {
        Case c(decode("GBfnVo"),decode(w));
        for(unsigned trial=0;trial<20;++trial) {
            auto partial=c.rows;
            std::array<std::array<unsigned,2>,7> masks;
            Domains d{};
            unsigned fixed=rng()&127;
            for(int u=0;u<7;++u) {
                unsigned pool=trial%3?255:15;
                masks[u][0]=(rng()&rng())&pool;
                masks[u][1]=(rng()&rng())&pool;
                if(fixed&bit(u)) {
                    masks[u][1]=masks[u][0];
                    partial[9+u]|=masks[u][0];
                    for(unsigned m=masks[u][0];m;m&=m-1) partial[first(m)]|=bit(9+u);
                }
                for(auto a:masks[u]) d[u][a]=true;
            }
            auto good=c.allowed(partial,fixed,&d);
            for(unsigned choice=0;choice<128;++choice) if(!(choice&fixed)) {
                Graph g=c.cone;
                bool rejected=false;
                for(int u=0;u<7;++u) {
                    auto a=masks[u][bool(choice&bit(u))];
                    g.append(a|((c.w.row[u]&full(u))<<9));
                    if(!(fixed&bit(u)) && !good[u][a]) rejected=true;
                }
                bool has=has_set(g,9);
                if(rejected && !has) return false;
                ++graphs;
                blocked+=rejected;
                no_nine+=!has;
            }
        }
    }
    std::cout<<graphs<<" completed assignments, "<<blocked<<" rejected with an explicit nine-set, "
             <<no_nine<<" without a nine-set\n";
    return blocked && no_nine;
}

static bool test(const char* cone,const char* exterior,const std::array<unsigned,7>& a) {
    Case c(decode(cone),decode(exterior));
    Graph g=c.cone;
    for(int u=0;u<7;++u) g.append(a[u]|((c.w.row[u]&full(u))<<9));
    unsigned seen=0;
    for(int i=0;i<16;++i) {
        int t=g.triangles[i];
        if(t<1 || t>c.maximum || (seen&bit(t))) return false;
        seen|=bit(t);
    }
    Labels smallest,biggest;
    for(int u=0;u<7;++u) {
        smallest[u].fill(inf);biggest[u].fill(-inf);
        int t=g.triangles[9+u];
        smallest[u][t]=biggest[u][t]=t+3*c.cost[a[u]];
    }
    for(unsigned assigned=0;assigned<128;++assigned) {
        auto partial=c.rows;
        Domains d;
        for(int u=0;u<7;++u) {
            d[u].fill(!(assigned&bit(u)));
            d[u][a[u]]=true;
            if(assigned&bit(u)) {
                partial[9+u]|=a[u];
                for(unsigned m=a[u];m;m&=m-1) partial[first(m)]|=bit(9+u);
            }
        }
        if(!c.prefix_ranks(partial,assigned,d)) return false;
        std::array<std::vector<int>,7> rows;
        for(int u=0;u<7;++u) {
            if(!d[u][a[u]]) return false;
            for(int b=0;b<256;++b) if(d[u][b]) rows[u].push_back(b);
        }
        if(!rank_budget(c.cone,c.w,rows,smallest,biggest,c.triangles_outside)) return false;
    }
    std::cout<<c.maximum<<" 128 assigned subsets, 896 planted rows preserved\n";
    return true;
}

int main() {
    return test("GEuzp[","F?Ghw",{72,50,128,132,4,168,140}) &&
           test("GjxH}s","F?CXw",{80,162,12,4,8,120,140}) && test_promises() ? 0:1;
}
