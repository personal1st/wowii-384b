#include "../t15/fast_witness.hpp"
#include "m19_star_masks.hpp"
#include <random>

int main(int argc,char** argv) {
    if(argc!=3) return 2;
    Graph j=decode(argv[1]);
    std::ifstream input(argv[2]);
    if(!input) return 2;
    std::vector<Graph> exteriors;
    std::string line;
    while(input>>line) exteriors.push_back(decode(line));
    std::mt19937 rng(38419);
    fast_witness::Table table(16,9);
    StarMasks stars;
    std::array<int,7> cases{};
    int positive=0,negative=0,direct=0;
    for(int attempt=0;attempt<30000;++attempt) {
        int depth=attempt%7;
        if(cases[depth]==12) continue;
        const auto& w=exteriors[rng()%exteriors.size()];
        Graph g=j;g.append(255);
        Mask todo=127;
        std::array<Mask,7> prior{};
        for(int n=0;n<depth;++n) {
            int x=rng()%7;
            while(!(todo&bit(x))) x=(x+1)%7;
            todo^=bit(x);
            prior[x]=rng()%256 & rng()%256;
        }
        for(int x=0;x<7;++x) g.append(prior[x]|((w.row[x]&full(x))<<9));
        if(table.has(g)) continue;
        ++cases[depth];
        StarMasks::Forbidden blocked{};
        stars.classify(g,todo,table,blocked);
        for(Mask left=todo;left;left&=left-1) {
            int x=first(left);
            for(Mask a=0;a<256;++a) {
                Graph next=g;next.row[9+x]|=a;
                for(Mask s=a;s;s&=s-1) next.row[first(s)]|=bit(9+x);
                bool observed=table.has(next);
                if(observed!=StarMasks::contains(blocked[x],a))
                    throw std::logic_error("star classification mismatch");
                if((negative+positive)%997==0) {
                    if(has_set(next,9)!=observed) throw std::logic_error("direct deletion mismatch");
                    ++direct;
                }
                observed ? ++positive : ++negative;
            }
        }
    }
    std::cout<<"prefixes_by_depth";
    for(int count:cases) {if(!count) return 1;std::cout<<' '<<count;}
    std::cout<<" witness "<<positive<<" absent "<<negative<<" direct "<<direct<<'\n';
}
