#include "../graphs/triangle_search.hpp"
#include <numeric>
#include "m17_mask_symmetry.hpp"

// For all possible adaptive row orders, trace an explicitly isomorphic
// completion through the two stabilizers and all ancestor rank constraints.
int main(int argc,char** argv) {
    if(argc!=10) return 2;
    Graph j=decode(argv[1]),w=decode(argv[2]);
    auto maps=mask_symmetry::mask_actions(j);
    auto perms=mask_symmetry::automorphisms(w);
    for(auto& p:perms) for(int x=0;x<7;++x) for(int y=0;y<7;++y)
        if(bool(w.row[x]&bit(y))!=bool(w.row[p[x]]&bit(p[y]))) return 1;
    for(auto& p:maps) for(int x=0;x<8;++x) for(int y=0;y<8;++y)
        if(bool(j.row[x]&bit(y))!=bool(j.row[first(p[bit(x)])]&p[bit(y)])) return 1;
    std::array<int,7> order;
    std::iota(order.begin(),order.end(),0);
    int counted=0;
    do {
        std::array<Mask,7> values{};
        for(int i=0;i<7;++i) values[i]=std::stoi(argv[3+i]);
        std::array<std::array<bool,256>,7> allowed;
        for(auto& row:allowed) row.fill(true);
        auto j_group=mask_symmetry::group(maps.size()),w_group=mask_symmetry::group(perms.size());
        Mask locked=0;
        for(int x:order) {
            Mask orbit=0;
            for(int k:w_group) orbit|=bit(perms[k][x]);
            int minimum=256,jmove=-1,wmove=-1,from=-1;
            for(Mask t=orbit;t;t&=t-1) {
                int y=first(t);
                for(int k:j_group) if(maps[k][values[y]]<minimum) {
                    minimum=maps[k][values[y]];jmove=k;from=y;
                }
            }
            for(int k:w_group) if(perms[k][from]==x) {wmove=k;break;}
            if(wmove==-1) throw std::logic_error("missing inverse in stabilizer");
            auto next=values;
            for(int y=0;y<7;++y) next[perms[wmove][y]]=maps[jmove][values[y]];
            if(int(next[x])!=minimum) throw std::logic_error("chosen row is not minimal");
            for(int y=0;y<7;++y) {
                if((locked&bit(y)) && next[y]!=values[y]) throw std::logic_error("fixed row moved");
                if(!allowed[y][next[y]]) throw std::logic_error("ancestor rank condition lost");
            }
            values=next;locked|=bit(x);
            for(Mask t=orbit&~bit(x);t;t&=t-1) {
                int y=first(t);
                bool twin=!((w.row[x]^w.row[y])&~(bit(x)|bit(y)));
                for(Mask a=0;a<256;++a) if(allowed[y][a]) {
                    if(twin && int(a)==minimum) allowed[y][a]=false;
                    for(int k:j_group) if(maps[k][a]<minimum) {allowed[y][a]=false;break;}
                }
                if(!allowed[y][values[y]]) throw std::logic_error("canonical feasible row lost");
            }
            j_group.erase(std::remove_if(j_group.begin(),j_group.end(),
                          [&](int k){return maps[k][minimum]!=minimum;}),j_group.end());
            w_group.erase(std::remove_if(w_group.begin(),w_group.end(),
                          [&](int k){return perms[k][x]!=x;}),w_group.end());
        }
        ++counted;
    } while(std::next_permutation(order.begin(),order.end()));
    std::cout<<"J_group "<<maps.size()<<" W_group "<<perms.size()<<" row_orders "<<counted<<'\n';
}
