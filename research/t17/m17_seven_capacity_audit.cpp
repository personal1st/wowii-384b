// Regenerate the exterior-capacity and matching ranks without running the
// extension search. Cases are grouped by cone to reuse its finite tables.
#define SEVEN_SEARCH_NO_MAIN
#include "m22_seven.cpp"

int main() {
    std::string j,w,cached;
    std::unique_ptr<SevenCapacity> capacity;
    while(std::cin>>j>>w) {
        Case c(decode(j),decode(w));
        if(j!=cached) {
            capacity=std::make_unique<SevenCapacity>(c.cone,c.cost);
            cached=j;
        }
        std::cout<<j<<' '<<w<<' '<<capacity->excludes(c.w);
        int doubled=0;
        bool matching=true;
        for(int u=0;u<7;++u) {
            matching&=!two(c.w.row[u]);
            doubled+=count(c.w.row[u]);
        }
        if(matching && doubled>=4) {
            for(int h:{4,5}) {
                auto [low,threshold]=matching_cover_sum(c.cone,c.cost,doubled/2,h);
                std::cout<<' '<<low<<' '<<threshold;
            }
        }
        std::cout<<'\n';
    }
}
