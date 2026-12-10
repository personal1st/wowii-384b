// Compare every allowed single-row addition in selected M=20 partial graphs
// with a literal nine-subset enumeration that uses only adjacency lists.
#define SEVEN_SEARCH_NO_MAIN
#include "m22_seven.cpp"

int main() {
    std::string j,w;
    unsigned assigned;
    while(std::cin>>j>>w>>assigned) {
        Case c(decode(j),decode(w));
        if(c.maximum!=20 || assigned>127) return 2;
        auto partial=c.rows;
        for(int u=0;u<7;++u) if(assigned&bit(u)) {
            unsigned row;
            if(!(std::cin>>row) || row>255) return 2;
            partial[9+u]|=row;
            for(unsigned m=row;m;m&=m-1) partial[first(m)]|=bit(9+u);
        }
        auto permitted=c.allowed(partial,assigned);
        unsigned tested=0,allowed=0;
        for(int u=0;u<7;++u) if(!(assigned&bit(u))) {
            for(unsigned a=0;a<256;++a) {
                Graph direct;
                for(int v=0;v<16;++v) {
                    unsigned lower=partial[v]&full(v);
                    if(v==9+u) lower|=a;
                    direct.append(lower);
                }
                bool possible=!has_set(direct,9);
                if(possible!=permitted[u][a]) throw std::logic_error("row domain mismatch");
                ++tested;
                allowed+=possible;
            }
        }
        std::cout<<j<<' '<<w<<' '<<assigned<<' '<<tested<<' '<<allowed<<'\n';
    }
    return 0;
}
