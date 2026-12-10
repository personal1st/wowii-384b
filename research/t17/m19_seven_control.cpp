// Feed a real, admissible completion through the triangle-support pruning.
#define SEVEN_SEARCH_NO_MAIN
#include "m22_seven.cpp"
#include <random>

// Exercise the matching reductions on actual contact masks. Inner counts may
// repeat here; only the seven exterior labels and edge support are required by
// the matching lemma. Test its precise three-component witness independently.
static bool audit_matching(std::mt19937& random) {
    int eligible=0,excluded=0,no_witness=0;
    for(std::string j:{"GBX||{","G@~vno","GBzvvo","G~{WVk"})
        for(std::string w:{"F??K?","FA_?G"}) {
            Case c(decode(j),decode(w));
            Domains domain;
            for(auto& d:domain) d.fill(true);
            matching_restrictions(c.cone,c.w,c.cost,domain);
            std::vector<unsigned> retained;
            for(unsigned h=7;h<512;h=next_set(h))
                if(removable(c.cone,511^h)) retained.push_back(h);
            for(int trial=0;trial<30000;++trial) {
                unsigned pool=trial%2 ? 255 : random()&255;
                // This five-point set sees every eligible cone triple in at
                // most one vertex, providing negative controls for two edges.
                if(j=="G~{WVk" && trial%3==0) pool=47;
                std::array<unsigned,7> masks;
                Graph g=c.cone;
                bool allowed=true;
                for(int u=0;u<7;++u) {
                    masks[u]=random()&pool;
                    allowed &= domain[u][masks[u]];
                    g.append(masks[u]|((c.w.row[u]&full(u))<<9));
                }
                unsigned used=0;
                bool valid=true;
                for(int u=9;u<16 && valid;++u) {
                    int t=g.triangles[u];
                    if(t<1 || t>=19 || (used&bit(t))) valid=false;
                    else used|=bit(t);
                    for(unsigned m=g.row[u];m && valid;m&=m-1)
                        valid=(g.row[u]&g.row[first(m)])!=0;
                }
                if(!valid) continue;
                ++eligible;
                bool witness=false;
                for(unsigned h:retained) {
                    for(unsigned r=7;r<128;r=next_set(r)) {
                        bool separate=true;
                        for(unsigned m=r;m;m&=m-1)
                            if(c.w.row[first(m)]&r) separate=false;
                        if(separate && removable(g,(511^h)|(r<<9))) {witness=true;break;}
                    }
                    if(witness) break;
                }
                if(!allowed) {if(!witness) return false; ++excluded;}
                if(!witness) ++no_witness;
            }
        }
    std::cout<<eligible<<" eligible matching samples; "<<excluded<<" rejected with explicit witness; "
             <<no_witness<<" without three-component witness\n";
    return eligible>0 && excluded>0 && no_witness>0;
}

int main() {
    // m19_example.json without its zero-count leaf. Cone coordinates are the
    // listed centre_neighbours, exterior order 2,3,10,5,8,4,16 sorts twins.
    Case c(decode("Gs^Nng"),decode("F?Whw"));
    const std::array<unsigned,7> actual={35,144,8,8,154,32,40};
    Graph g=c.cone;
    for(int u=0;u<7;++u) g.append(actual[u]|((c.w.row[u]&full(u))<<9));
    unsigned labels=0;
    for(int v=0;v<16;++v) {
        int t=g.triangles[v];
        if(t<1 || t>19 || (labels&bit(t))) return 1;
        labels|=bit(t);
        for(unsigned m=g.row[v];m;m&=m-1)
            if(!(g.row[v]&g.row[first(m)])) return 1;
    }
    if(g.triangles[8]!=19) return 1;
    std::mt19937 random(38419);
    unsigned prefixes=0,checked=0;
    for(unsigned fixed=0;fixed<128;++fixed) for(int trial=0;trial<8;++trial) {
        Domains d{};
        for(int u=0;u<7;++u) {
            if(!(fixed&bit(u))) for(auto& allowed:d[u])
                allowed=(random()%8)<=unsigned(trial);
            d[u][actual[u]]=true;
        }
        if(!c.supported_domains(d)) return 1;
        for(int u=0;u<7;++u) {
            if(!d[u][actual[u]]) return 1;
            ++checked;
        }
        ++prefixes;
    }
    std::cout<<prefixes<<" domain profiles; "<<checked<<" actual rows preserved\n";
    return audit_matching(random)?0:1;
}
